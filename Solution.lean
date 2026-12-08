/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Johan S. Pattung.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic

/-!
# Solution: Erdős Problem 886 (Erdős–Rosenfeld variants)

Complete Lean 4 proofs of the two solved Erdős–Rosenfeld variants declared in
`Challenge.lean`:

1. `Erdos886.erdos_886.variants.rosenfeld_infinite`: for every bound `B`, the product
   `n = ∏ j ∈ {16, 17, 18, 19, 21, 22, 23, 24}, (B + j)` satisfies `B < n` and has four
   distinct divisors in `(n^{1/2}, n^{1/2} + 16 n^{1/4})`.
2. `Erdos886.erdos_886.variants.rosenfeld_bound`: for any `C > 0` and any `n ≥ 1`, the map
   `d ↦ d + n / d` is injective on divisors `d ∈ [n^{1/2}, n^{1/2} + C n^{1/4}]` and maps them
   into `[2 n^{1/2}, 2 n^{1/2} + C^2]`, yielding at most `1 + C^2` such divisors.
-/

@[expose] public section

namespace Erdos886

open Nat in
/--
The set of divisors of $n$ in the interval $(n^{1/2}, n^{1/2} + C n^{1/2 - \epsilon})$.
-/
noncomputable def Erdos886Divisors (n : ℕ) (ε : ℝ) (C : ℝ) : Finset ℕ :=
  (divisors n).filter (fun d =>
    (n : ℝ) ^ (1/2 : ℝ) < d ∧ (d : ℝ) < (n : ℝ) ^ (1/2 : ℝ) + C * (n : ℝ) ^ (1/2 - ε))

private lemma rosenfeld_witnesses (B : ℕ) :
    ∃ n a b c d : ℕ, B < n ∧ a < b ∧ b < c ∧ c < d ∧
      ∀ x ∈ ({a, b, c, d} : Finset ℕ), x ∈ Erdos886Divisors n (1/4) 16 := by
  let n := (B+16)*(B+17)*(B+18)*(B+19)*(B+21)*(B+22)*(B+23)*(B+24)
  let a := (B+21)*(B+24)*(B+18)*(B+17)
  let b := (B+18)*(B+22)*(B+17)*(B+23)
  let c := (B+19)*(B+21)*(B+17)*(B+23)
  let d := (B+19)*(B+21)*(B+18)*(B+22)
  let t : ℝ := (B : ℝ) + 20
  let L : ℝ := t^4 - 16*t^2
  let R : ℝ := t^2 - 16
  have hn : B < n := by
    have h : (B : ℝ) < (n : ℝ) := by
      apply sub_pos.mp
      dsimp [n]
      push_cast
      ring_nf
      positivity
    exact_mod_cast h
  have hord : (a : ℝ) < b ∧ (b : ℝ) < c ∧ (c : ℝ) < d := by
    refine ⟨?_, ?_, ?_⟩ <;> apply sub_pos.mp <;> dsimp [a, b, c, d] <;> push_cast <;> ring_nf <;> positivity
  have hab : a < b := by exact_mod_cast hord.1
  have hbc : b < c := by exact_mod_cast hord.2.1
  have hcd : c < d := by exact_mod_cast hord.2.2
  have hN : 0 ≤ (n : ℝ) := by positivity
  have hL : L^2 < (n : ℝ) := by
    apply sub_pos.mp
    dsimp [L, t, n]
    push_cast
    ring_nf
    positivity
  have hR : R^2 < L := by
    apply sub_pos.mp
    dsimp [R, L, t]
    ring_nf
    positivity
  have ha : (n : ℝ) < (a : ℝ)^2 := by
    apply sub_pos.mp
    dsimp [a, n]
    push_cast
    ring_nf
    positivity
  have hd : (d : ℝ) < L + 16*R := by
    apply sub_pos.mp
    dsimp [d, L, R, t]
    push_cast
    ring_nf
    positivity
  have sqrt_gt {z y : ℝ} (hz : 0 ≤ z) (h : y^2 < z) : y < Real.sqrt z := by
    by_contra! hh
    have hp := mul_nonneg (sub_nonneg.mpr hh) (add_nonneg (le_trans (Real.sqrt_nonneg z) hh) (Real.sqrt_nonneg z))
    nlinarith only [hp, h, Real.sq_sqrt hz]
  have hl : L < Real.sqrt (n : ℝ) := sqrt_gt hN hL
  have hr : R < Real.sqrt (Real.sqrt (n : ℝ)) :=
    sqrt_gt (Real.sqrt_nonneg _) (lt_trans hR hl)
  have hsa : Real.sqrt (n : ℝ) < (a : ℝ) := by
    by_contra! hh
    have hp := mul_nonneg (sub_nonneg.mpr hh) (add_nonneg (Real.sqrt_nonneg (n : ℝ)) (show 0 ≤ (a : ℝ) by positivity))
    nlinarith only [hp, ha, Real.sq_sqrt hN]
  have hs : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hq : Real.sqrt (Real.sqrt (n : ℝ)) = (n : ℝ) ^ (1 / 2 - 1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, hs, ← Real.rpow_mul hN]
    norm_num
  refine ⟨n, a, b, c, d, hn, hab, hbc, hcd, ?_⟩
  intro x hx
  have hcases : x = a ∨ x = b ∨ x = c ∨ x = d := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  have hxdiv : x ∣ n := by
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨(B+16)*(B+19)*(B+22)*(B+23), by dsimp [n, a]; ring⟩
    · exact ⟨(B+16)*(B+19)*(B+21)*(B+24), by dsimp [n, b]; ring⟩
    · exact ⟨(B+16)*(B+18)*(B+22)*(B+24), by dsimp [n, c]; ring⟩
    · exact ⟨(B+16)*(B+17)*(B+23)*(B+24), by dsimp [n, d]; ring⟩
  have hax : a ≤ x := by rcases hcases with rfl | rfl | rfl | rfl <;> omega
  have hxd : x ≤ d := by rcases hcases with rfl | rfl | rfl | rfl <;> omega
  have hlow : Real.sqrt (n : ℝ) < (x : ℝ) := lt_of_lt_of_le hsa (by exact_mod_cast hax)
  have hu : (x : ℝ) < Real.sqrt (n : ℝ) + 16 * Real.sqrt (Real.sqrt (n : ℝ)) := by
    have hh : (x : ℝ) ≤ (d : ℝ) := by exact_mod_cast hxd
    linarith only [hh, hd, hr, hl]
  unfold Erdos886Divisors
  simp only [Finset.mem_filter, Nat.mem_divisors]
  rw [hq, hs] at hu
  rw [hs] at hlow
  exact ⟨⟨hxdiv, Nat.ne_of_gt (Nat.zero_lt_of_lt hn)⟩, hlow, hu⟩

private lemma rosenfeld_card_of_witnesses {s : Finset ℕ} {a b c d : ℕ}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hmem : ∀ x ∈ ({a, b, c, d} : Finset ℕ), x ∈ s) :
    4 ≤ s.card := by
  have ha : a ∉ ({b, c, d} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hb : b ∉ ({c, d} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hc : c ∉ ({d} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  have hcard : ({a, b, c, d} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb,
      Finset.card_insert_of_notMem hc, Finset.card_singleton]
  rw [← hcard]
  exact Finset.card_le_card hmem

/--
Erdős and Rosenfeld [ErRo97] proved that there are infinitely many $n$ such that there are
four divisors of $n$ in $(n^{1/2}, n^{1/2} + 16 n^{1/4})$.
-/
theorem erdos_886.variants.rosenfeld_infinite :
    Set.Infinite {n | 4 ≤ (Erdos886Divisors n (1/4) 16).card} := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n, a, b, c, d, hn, hab, hbc, hcd, hmem⟩ := rosenfeld_witnesses B
  exact ⟨n, rosenfeld_card_of_witnesses hab hbc hcd hmem, hn⟩

section

open Filter Nat

private noncomputable def window (n : ℕ) (C : ℝ) : Finset ℕ :=
  (divisors n).filter (fun d =>
    (n : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) ∧
    (d : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) + C * (n : ℝ) ^ (1 / 4 : ℝ))

private def pairSum (n d : ℕ) : ℕ := d + n / d

private lemma pairSum_injective (n : ℕ) (hn : 0 < n) (C : ℝ) :
    Set.InjOn (pairSum n) (↑(window n C) : Set ℕ) := by
  have hnR : 0 ≤ (n : ℝ) := by positivity
  have hp {k : ℕ} (hk : k ∈ window n C) :
      (k : ℝ) * (↑(n / k) : ℝ) = (n : ℝ) ∧ (↑(n / k) : ℝ) ≤ (k : ℝ) := by
    have hmem := Finset.mem_filter.mp hk
    have hdiv : k ∣ n := (Nat.mem_divisors.mp hmem.1).1
    have hprod : (k : ℝ) * (↑(n / k) : ℝ) = (n : ℝ) := by
      exact_mod_cast (show k * (n / k) = n from by
        rw [Nat.mul_comm, Nat.div_mul_cancel hdiv])
    have hlow : Real.sqrt (n : ℝ) ≤ (k : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact hmem.2.1
    have hkpos : 0 < (k : ℝ) := by
      by_contra! h
      have hz : (k : ℝ) = 0 := le_antisymm h (by positivity)
      have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
      rw [hz, zero_mul] at hprod
      linarith
    refine ⟨hprod, ?_⟩
    by_contra! h
    have hlt := mul_lt_mul_of_pos_left h hkpos
    have hsq := mul_nonneg (sub_nonneg.mpr hlow)
      (show 0 ≤ (k : ℝ) + Real.sqrt (n : ℝ) by positivity)
    nlinarith only [hlt, hsq, hprod, Real.sq_sqrt hnR]
  intro d hd e he h
  obtain ⟨hdp, hdo⟩ := hp (show d ∈ window n C from hd)
  obtain ⟨hep, heo⟩ := hp (show e ∈ window n C from he)
  have hsum : (d : ℝ) + (↑(n / d) : ℝ) = (e : ℝ) + (↑(n / e) : ℝ) := by
    change d + n / d = e + n / e at h
    exact_mod_cast h
  have hz : ((d : ℝ) - (e : ℝ)) * ((d : ℝ) - (↑(n / e) : ℝ)) = 0 := by
    calc
      _ = (d : ℝ) * ((d : ℝ) + (↑(n / d) : ℝ) - ((e : ℝ) + (↑(n / e) : ℝ))) +
          ((e : ℝ) * (↑(n / e) : ℝ) - (d : ℝ) * (↑(n / d) : ℝ)) := by ring
      _ = 0 := by rw [hsum, hep, hdp, sub_self, mul_zero, sub_self, add_zero]
  have hde : (d : ℝ) = (e : ℝ) := by
    rcases mul_eq_zero.mp hz with h₁ | h₂
    · exact sub_eq_zero.mp h₁
    · have hdq := sub_eq_zero.mp h₂
      exact le_antisymm (hdq.le.trans heo) (by linarith only [hsum, hdq, hdo])
  exact_mod_cast hde

private lemma pairSum_bounds (n : ℕ) (hn : 0 < n) (C : ℝ) (hC : 0 < C)
    (d : ℕ) (hd : d ∈ window n C) :
    2 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (pairSum n d : ℝ) ∧
    (pairSum n d : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) + C ^ 2 := by
  have hnR : 0 ≤ (n : ℝ) := by positivity
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm := Finset.mem_filter.mp hd
  have hdiv := (Nat.mem_divisors.mp hm.1).1
  have hp : (d : ℝ) * (↑(n / d) : ℝ) = (n : ℝ) := by
    exact_mod_cast (show d * (n / d) = n from by
      rw [Nat.mul_comm, Nat.div_mul_cancel hdiv])
  let s := Real.sqrt (n : ℝ)
  let t := Real.sqrt s
  have hspos : 0 < s := Real.sqrt_pos.2 hnpos
  have hs : s ^ 2 = (n : ℝ) := Real.sq_sqrt hnR
  have ht : t ^ 2 = s := Real.sq_sqrt hspos.le
  have hsPow : s = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have htPow : t = (n : ℝ) ^ (1 / 4 : ℝ) := by
    change Real.sqrt (Real.sqrt (n : ℝ)) = _
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hnR]
    congr 1 <;> norm_num
  have hlo : s ≤ (d : ℝ) := by
    rw [hsPow]
    exact hm.2.1
  have hhi : (d : ℝ) ≤ s + C * t := by
    rw [hsPow, htPow]
    exact hm.2.2
  have hdpos : 0 < (d : ℝ) := hspos.trans_le hlo
  have hgap : (d : ℝ) - s ≤ C * t := by linarith only [hhi]
  have hgap0 : 0 ≤ (d : ℝ) - s := sub_nonneg.mpr hlo
  have hsqLe : ((d : ℝ) - s) ^ 2 ≤ C ^ 2 * s := by
    have hh := mul_nonneg (sub_nonneg.mpr hgap) (show 0 ≤ C * t + ((d : ℝ) - s) from
      add_nonneg (mul_nonneg hC.le (Real.sqrt_nonneg s)) hgap0)
    have he : (C * t) ^ 2 = C ^ 2 * s := by rw [mul_pow, ht]
    nlinarith only [hh, he]
  have hid : (d : ℝ) * ((d : ℝ) + (↑(n / d) : ℝ) - 2 * s) = ((d : ℝ) - s) ^ 2 := by
    nlinarith only [hp, hs]
  rw [← hsPow]
  simp only [pairSum, Nat.cast_add]
  constructor
  · by_contra! h
    have hneg := mul_neg_of_pos_of_neg hdpos (show (d : ℝ) + (↑(n / d) : ℝ) - 2 * s < 0 from sub_neg.mpr h)
    rw [hid] at hneg
    exact (not_lt_of_ge (sq_nonneg _)) hneg
  · by_contra! h
    have hh := mul_lt_mul_of_pos_left (show C ^ 2 < (d : ℝ) + (↑(n / d) : ℝ) - 2 * s by linarith only [h]) hdpos
    rw [hid] at hh
    have hb := mul_le_mul_of_nonneg_left hlo (sq_nonneg C)
    nlinarith only [hh, hb, hsqLe]

private lemma card_of_interval (s : Finset ℕ) (a w : ℝ) (hw : 0 ≤ w)
    (hs : ∀ k ∈ s, a ≤ (k : ℝ) ∧ (k : ℝ) ≤ a + w) :
    (s.card : ℝ) ≤ 1 + w := by
  by_cases h : s.Nonempty
  · have hlo := s.min'_mem h
    have hhi := s.max'_mem h
    have hle : s.min' h ≤ s.max' h := s.min'_le _ hhi
    have hsub : s ⊆ Finset.Icc (s.min' h) (s.max' h) := by
      intro k hk
      exact Finset.mem_Icc.mpr ⟨s.min'_le k hk, s.le_max' k hk⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hn : s.card + s.min' h ≤ s.max' h + 1 := by omega
    have hr : (s.card : ℝ) + (s.min' h : ℝ) ≤ (s.max' h : ℝ) + 1 := by
      exact_mod_cast hn
    linarith only [hr, (hs _ hlo).1, (hs _ hhi).2]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero]
    linarith only [hw]

/--
Erdős and Rosenfeld [ErRo97] proved that, for any constant $C > 0$, all large $n$ have at most
$1 + C^2$ many divisors in $[n^{1/2}, n^{1/2} + C n^{1/4}]$.
-/
theorem erdos_886.variants.rosenfeld_bound :
    ∀ C > 0, ∀ᶠ (n : ℕ) in atTop,
    ((divisors n).filter (fun (d : ℕ) =>
      (n : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) + C * (n : ℝ) ^ (1 / 4 : ℝ))).card
      ≤ 1 + C ^ 2 := by
  intro C hC
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnpos : 0 < n := hn
  change ((window n C).card : ℝ) ≤ 1 + C ^ 2
  have hcard : ((window n C).image (pairSum n)).card = (window n C).card :=
    Finset.card_image_of_injOn (pairSum_injective n hnpos C)
  rw [← hcard]
  apply card_of_interval _ (2 * (n : ℝ) ^ (1 / 2 : ℝ)) (C ^ 2) (sq_nonneg C)
  intro k hk
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
  exact pairSum_bounds n hnpos C hC d hd

end

end Erdos886
