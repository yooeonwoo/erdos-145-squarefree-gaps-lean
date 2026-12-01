# Moments of Gaps Between Squarefree Numbers ($0 \le \alpha \le 2$) in Lean 4

A complete, sorry-free Lean 4 / Mathlib formalization of Paul Erdős's (1951) theorem (Erdős Problem #145):

> For every $\alpha \in [0, 2]$, the moment average
> $$\lim_{x \to \infty} \frac{1}{x} \sum_{s_n \le x} (s_{n+1} - s_n)^\alpha$$
> over consecutive squarefree positive integers $s_0 < s_1 < \cdots$ converges to a finite limit.

The statement matches `Erdos145.erdos_145.variants.le_two` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/145.lean) verbatim.

## Proof Overview

The proof in [`Erdos145Gaps/Proof.lean`](Erdos145Gaps/Proof.lean) follows Erdős (1951) and imports only targeted Mathlib modules (`Mathlib.NumberTheory.Bertrand` and `Mathlib.NumberTheory.Chebyshev`):

1. **Fixed-gap asymptotic densities**: Approximating squarefreeness by avoiding $p^2$ for primes $p \le y$ gives a periodic predicate modulo $\prod_{p \le y} p^2$ with error $O_d(x / y)$, proving $c_d = \lim_{x \to \infty} N_d(x) / x$ exists for every $d \ge 1$.
2. **Dyadic prime-square tail**: From Mathlib's Chebyshev upper bound on $\pi(t)$, proves $\sum_{M < p \le N} 1/p^2 \le 4 C_0 / (M \log M)$.
3. **Uniform quadratic tail bound**: Uses Bertrand's postulate ($s_{n+1} \le 2 s_n$) and a union bound on small prime squares to show every large gap of length in $[L, 2L)$ contains at least $L/6$ integers divisible by $p^2$ for some prime $p > M(L) \asymp L \log L$, giving uniform tail control $\frac{1}{x} \sum_{s_n \le x,\ s_{n+1}-s_n \ge D} (s_{n+1} - s_n)^2 \le \varepsilon$.
4. **Cauchy convergence**: Splits the average at gap threshold $D$ and applies $(s_{n+1} - s_n)^\alpha \le (s_{n+1} - s_n)^2$ for $\alpha \in [0, 2]$.

## Verification

- Toolchain: Lean `v4.35.0-rc2` / Mathlib `v4.35.0-rc2`
- Standard axioms only: `[propext, Classical.choice, Quot.sound]`
- Zero `sorry`, zero `native_decide`, verified with `lake build`, `lake env leanchecker Solution`, and Palomar Comparator.

## Reference

- P. Erdős, *Some problems and results in elementary number theory*, Publicationes Mathematicae Debrecen **2**(2) (1951), 103–109. https://doi.org/10.5486/pmd.1951.2.2.04

## License

Apache-2.0. See [LICENSE](LICENSE).

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`AI-assisted Lean 4 formalization (gemini-4-neon)`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
