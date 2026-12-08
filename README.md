# Erdős Problem 886: Erdős–Rosenfeld Divisor Concentration Variants

Standalone, sorry-free Lean 4 / Mathlib formalization of the two solved Erdős–Rosenfeld (1997) variants of [Erdős Problem 886](https://www.erdosproblems.com/886), matching [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/339eb89fa3ccad70e71e864ec31b33ec5810345e/FormalConjectures/ErdosProblems/886.lean) verbatim:

1. **`Erdos886.erdos_886.variants.rosenfeld_infinite`**: There exist infinitely many $n \in \mathbb{N}$ having at least four divisors in the open interval $(n^{1/2}, n^{1/2} + 16 n^{1/4})$.
2. **`Erdos886.erdos_886.variants.rosenfeld_bound`**: For every constant $C > 0$, all sufficiently large $n \in \mathbb{N}$ (in fact all $n \ge 1$) have at most $1 + C^2$ divisors in the closed interval $[n^{1/2}, n^{1/2} + C n^{1/4}]$.

The open Ruzsa conjecture `erdos_886` (asking whether the count in $(n^{1/2}, n^{1/2} + n^{1/2-\varepsilon})$ is $O_\varepsilon(1)$ for every $\varepsilon > 0$) is **not** claimed or formalized here.

## Proof Overview

- **Lower bound (`rosenfeld_infinite`)**: Given any $B \in \mathbb{N}$, let $t = B + 20$ and set
  $$n = \prod_{j \in \{16, 17, 18, 19, 21, 22, 23, 24\}} (B + j) = (t^2 - 16)(t^2 - 9)(t^2 - 4)(t^2 - 1) > B.$$
  Four explicit pairwise-distinct divisors $a < b < c < d$ of $n$ (each a product of four factors from $n$) satisfy $\sqrt{n} < a$ and $d < L + 16 R < \sqrt{n} + 16 n^{1/4}$, where $L = t^4 - 16 t^2$ and $R = t^2 - 16$.
- **Upper bound (`rosenfeld_bound`)**: For $n \ge 1$, the map $d \mapsto d + n/d$ is injective on divisors $d \in [n^{1/2}, n^{1/2} + C n^{1/4}]$ (since $d \ge n/d$) and satisfies
  $$0 \le \left(d + \frac{n}{d} - 2\sqrt{n}\right) = \frac{(d - \sqrt{n})^2}{d} \le \frac{C^2 \sqrt{n}}{\sqrt{n}} = C^2.$$
  Since $d + n/d \in \mathbb{N}$, any finite set of integers in an interval of length $C^2$ has cardinality at most $1 + C^2$.

## Repository Layout

- `Challenge.lean`: Minimal Mathlib-only statement surface (`Erdos886Divisors` and the two theorems with `sorry` proofs).
- `Solution.lean`: Complete sorry-free Lean 4.35.0 proofs of both theorems.
- `comparator.json`: Palomar / Comparator specification verifying `Solution` against `Challenge` using only standard axioms.
- `formalization.yaml`: Structured provenance, bibliographic metadata, AI-disclosure, and scope statement.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: Pinned Lean v4.35.0 / Mathlib v4.35.0 build environment.

## Verification

With `elan`, `lake`, and `bwrap` installed (Linux):

```bash
lake exe cache get
lake build
```

To verify axioms directly in Lean:

```lean
import Solution
#print axioms Erdos886.erdos_886.variants.rosenfeld_infinite
#print axioms Erdos886.erdos_886.variants.rosenfeld_bound
-- Both depend only on [propext, Classical.choice, Quot.sound]
```

And to verify against `Challenge.lean` with `lake comparator` (registering `nanoda_bin` / `con-ron` from the Lean v4.35.0 toolchain as in Palomar CI):

```bash
lake comparator --config comparator.json
```

## License

Licensed under the Apache License, Version 2.0 (see `LICENSE`).
