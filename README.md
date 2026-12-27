# 3D Wave-Number Increasing Stability: Nonlinear Kerr–Maxwell (`Theorem K_k`) and Fixed-Domain Linear Helmholtz (Lean 4.36.0)

Standalone, axiom-clean, 204-module Lean 4.36.0 + Mathlib formalization establishing **wavenumber-explicit increasing stability** for two 3D inverse wave problems:

1. **`kerr_maxwell_increasing_stability_3d` (`Theorem K_k`):** For 3D nonlinear time-harmonic Kerr–Maxwell `∇ × ∇ × u - k² u + q |u|² u = 0` on `Q = (0, π)³`, proves
   ```text
   ‖q − q′‖_{L²(Q)} ≤ C₁ (1 + k)²⁶ δ^{2/5} + C₂ (k + log(1/δ))⁻⁴
   ```
   with **all constants `C₁, C₂, r₁, c₀` independent of `k`** for every spectral-gap wavenumber `k > 0` (`||n|² - k²| ≥ 1/2` for all `n ∈ ℤ³`) and `δ (1 + k)²⁰ ≤ c₀` — asymptotically improving from `(log 1/δ)⁻⁴` to Hölder `δ^{4/75}` at optimal `k* ≍ δ^{-1/75}`.
2. **`kerr_maxwell_increasing_stability_nonvacuity_3d`:** Strong non-vacuity in the exact quantifier order of `Theorem K_k`, constructing distinct coefficients `q ≠ q'` in `𝒦(a, M)` with `δ`-close tangential-curl data at every spectral-gap `k`.
3. **`helmholtz_fixed_domain_increasing_stability_ku_3d`:** First Lean formalization of Isakov (2011) / Krupchyk–Uhlmann (2019 §4) high-frequency increasing stability for 3D linear Helmholtz `Δ u + (k² + q) u = 0` from weak `H¹(Ω)` Cauchy data on **one fixed domain `Ω`** (zero non-resonance assumption), with explicit `e^{4L|k|} √δ` data term and `(log(1/δ) + 8L|k|)^{-2α/(2α+3)}` error rate.
4. **`helmholtz_fixed_domain_log_stability_3d` & `helmholtz_fixed_domain_hyps_consistent_3d`:** Fixed-domain `k`-explicit logarithmic stability and joint hypothesis consistency witness.

> Zero `sorry`, zero `native_decide`, strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
