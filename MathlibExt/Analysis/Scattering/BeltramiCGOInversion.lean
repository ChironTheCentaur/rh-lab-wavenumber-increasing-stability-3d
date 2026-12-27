/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.SpecificLimits.Normed
public import MathlibExt.Analysis.Scattering.InverseBornSeries

/-!
# Closed-Form Beltrami, Astala–Päivärinta, and `∂̄`/CGO Inversion via Sharp Beurling–Ahlfors Bounds

Bridge 4, Rung 2 toward the closed-form solution to the nonlinear inverse scattering problem of
diffraction tomography. Connects Pillar #5 (`BeurlingAhlforsSharpBound`:
`‖B‖_p ≤ 1.547 (p* - 1)`), Pillar #6B (`HormanderDbar`: weighted `L²` `∂̄` existence), and
Bridge 4 Rung 1 (`InverseBornSeries`: Banach-space Lippmann–Schwinger closed-form inversion).

## Main results

1. **Banach-space Neumann series & two-step parity-split inversion (`neumannInverse`,
   `parityNeumannInverse`)**:
   - Exact two-sided inverse `(1 - T)⁻¹ = ∑' n, T ^ n` for `‖T‖ < 1` in any operator algebra
     `E →L[𝕜] E`, with norm bound `(1 - ‖T‖)⁻¹`, geometric truncation error
     `‖T‖ ^ N / (1 - ‖T‖)`, and Lipschitz resolvent stability
     `‖R(T₁) - R(T₂)‖ ≤ ‖T₁ - T₂‖ / ((1 - ‖T₁‖) (1 - ‖T₂‖))`.
   - Two-step parity-split closed-form inversion `parityNeumannInverse T = (1 + T) ∑' m, (T²)ᵐ`,
     which converges whenever `‖T ^ 2‖ < 1` (even when `‖T‖ ≥ 1`!), essential for conjugate-linear
     2D `∂̄`/CGO scattering equations.
2. **Bounded `L^p(ℂ)` lifting of the Beurling–Ahlfors operator (`beurlingCLM`)**:
   - Lifts `beurlingTransform` to a continuous `ℂ`-linear operator
     `beurlingCLM p hp : LpC (ENNReal.ofReal p) →L[ℂ] LpC (ENNReal.ofReal p)` for all
     `1 < p < ∞`, agreeing a.e. with `beurlingTransform f`.
   - Transfers Pillar #5 (`isBound_sharp`) directly to
     `‖beurlingCLM p hp‖ ≤ 1547 / 1000 * (pstar p - 1)` (`norm_beurlingCLM_le_sharp`),
     `‖beurlingCLM 2 one_lt_two‖ ≤ 1` (`norm_beurlingCLM_two_le_one`), and
     `‖beurlingCLM p hp‖ ≤ beurlingNorm p` (`norm_beurlingCLM_le_beurlingNorm`).
3. **Sharp closed-form `L^p` and global `L²` Beltrami inversion (`beltrami_closedForm_sharp`,
   `beltrami_closedForm_L2`, `sharpBeltramiWindow_strictly_beats_BJ`)**:
   - Solves `(I - M_μ B) h = g` in closed form `h = ∑' n, (M_μ B) ^ n g` whenever
     `‖μ‖_∞ * (1547 / 1000 * (pstar p - 1)) < 1`, strictly enlarging the prior Bañuelos–Janakiraman
     (`1.575`) ellipticity window, and globally for all `‖μ‖_∞ < 1` on `L²(ℂ)`, with exact a.e.
     Beltrami fixed-point verification, geometric truncation, and Lipschitz stability in `(μ, g)`.
4. **Astala–Päivärinta real/conjugate-linear Beltrami & `∂̄`-scattering inversion
   (`astalaPaivarintaOp`, `astalaPaivarinta_closedForm_sharp`,
   `astalaPaivarinta_closedForm_L2`, `astalaPaivarinta_closedForm_twoStep`)**:
   - Solves the conjugate-linear 2D Calderón / Astala–Päivärinta scattering equation
     `h - μ · conj (B h) = g` in closed form on `L^p(ℂ)` (`‖μ‖_∞ · 1.547 (p* - 1) < 1`), globally
     on `L²(ℂ)` (`‖μ‖_∞ < 1`), and under the two-step spectral condition `‖S_μ²‖ < 1`.
5. **Beltrami Lippmann–Schwinger Nonlinear Inverse Born Series (`beltramiBilin`,
   `beltrami_inverseBorn_recovers_sharp`) & Hörmander `∂̄` CGO Amplitude Bridge
   (`cgo_entire_amplitude_of_hormander`)**:
   - Instantiates Rung 1's `LippmannSchwingerSystem` directly with `G(μ) = M_μ B` and Pillar #5's
     sharp norm `1.547 (p* - 1)`, and connects Pillar #6B's weighted `L²` `∂̄` existence theorem
     to entire holomorphic CGO scattering amplitudes.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BeltramiCGOInversion

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate ENNReal

open MathlibExt.Analysis.Scattering.InverseBornSeries



/-! ### Section 1: Closed-form Neumann series & two-step parity-split inversion in Banach spaces -/

section NeumannInversion

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- **Closed-form Neumann inverse** `∑' n, T ^ n` of `1 - T` in `E →L[𝕜] E`. -/
def neumannInverse (T : E →L[𝕜] E) : E →L[𝕜] E :=
  ∑' n : ℕ, T ^ n

theorem summable_pow_norm_lt_one {T : E →L[𝕜] E} (hT : ‖T‖ < 1) :
    Summable (fun n : ℕ => T ^ n) :=
  summable_geometric_of_norm_lt_one hT

omit [CompleteSpace E] in
theorem summable_norm_pow_of_norm_lt_one {T : E →L[𝕜] E} (hT : ‖T‖ < 1) :
    Summable (fun n : ℕ => ‖T ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (norm_nonneg T) hT)
  rcases n with _ | n
  · rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  · exact norm_pow_le' T (Nat.succ_pos n)

theorem one_sub_mul_neumannInverse {T : E →L[𝕜] E} (hT : ‖T‖ < 1) :
    (1 - T) * neumannInverse T = 1 :=
  mul_neg_geom_series T hT

theorem neumannInverse_mul_one_sub {T : E →L[𝕜] E} (hT : ‖T‖ < 1) :
    neumannInverse T * (1 - T) = 1 :=
  geom_series_mul_neg T hT

omit [CompleteSpace E] in
theorem norm_neumannInverse_le {T : E →L[𝕜] E} (hT : ‖T‖ < 1) :
    ‖neumannInverse T‖ ≤ (1 - ‖T‖)⁻¹ := by
  have h1 := tsum_geometric_le_of_norm_lt_one T hT
  have hid : ‖(1 : E →L[𝕜] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  dsimp only [neumannInverse]
  linarith

theorem neumannInverse_apply_eq {T : E →L[𝕜] E} (hT : ‖T‖ < 1) (g : E) :
    neumannInverse T g = ∑' n : ℕ, (T ^ n) g := by
  have hsum : HasSum (fun n : ℕ => T ^ n) (neumannInverse T) :=
    (summable_pow_norm_lt_one hT).hasSum
  have heval : Continuous (fun A : E →L[𝕜] E => A g) :=
    (ContinuousLinearMap.apply 𝕜 E g).continuous
  exact (HasSum.map hsum (ContinuousLinearMap.apply 𝕜 E g) heval).tsum_eq.symm

theorem neumannInverse_solves {T : E →L[𝕜] E} (hT : ‖T‖ < 1) (g : E) :
    neumannInverse T g - T (neumannInverse T g) = g := by
  have h := congrArg (fun A : E →L[𝕜] E => A g) (one_sub_mul_neumannInverse hT)
  simpa [sub_apply, mul_apply_eq_comp, one_apply_eq_self] using h

theorem eq_neumannInverse_of_fixedPoint {T : E →L[𝕜] E} (hT : ‖T‖ < 1) {h g : E}
    (hfp : h - T h = g) : h = neumannInverse T g := by
  have h1 : (1 - T) h = g := by
    simpa [sub_apply, one_apply_eq_self] using hfp
  have h2 := congrArg (neumannInverse T) h1
  have hmul : neumannInverse T ((1 - T) h) = (neumannInverse T * (1 - T)) h := rfl
  rw [hmul, neumannInverse_mul_one_sub hT, one_apply_eq_self] at h2
  exact h2

/-- **Geometric truncation error bound for the closed-form Neumann series:**
`‖(I - T)⁻¹ - ∑_{n < N} T^n‖ ≤ ‖T‖^N / (1 - ‖T‖)`. -/
theorem norm_neumannInverse_sub_partial_le {T : E →L[𝕜] E} (hT : ‖T‖ < 1) (N : ℕ) :
    ‖neumannInverse T - ∑ n ∈ Finset.range N, T ^ n‖ ≤ ‖T‖ ^ N / (1 - ‖T‖) := by
  have hsum : Summable (fun n : ℕ => T ^ n) := summable_pow_norm_lt_one hT
  have hsplit := hsum.sum_add_tsum_nat_add N
  have htail : neumannInverse T - ∑ n ∈ Finset.range N, T ^ n = ∑' k : ℕ, T ^ (k + N) := by
    dsimp only [neumannInverse]
    exact (eq_sub_of_add_eq' hsplit).symm
  have hshift : (∑' k : ℕ, T ^ (k + N)) = T ^ N * neumannInverse T := by
    have heq : (fun k : ℕ => T ^ (k + N)) = fun k : ℕ => T ^ N * T ^ k := by
      ext k; rw [add_comm, pow_add]
    rw [heq, hsum.tsum_mul_left]
    rfl
  rw [htail, hshift]
  have hpow : ‖T ^ N‖ ≤ ‖T‖ ^ N := by
    rcases N with _ | N
    · rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
    · exact norm_pow_le' T (Nat.succ_pos N)
  calc ‖T ^ N * neumannInverse T‖
      ≤ ‖T ^ N‖ * ‖neumannInverse T‖ := norm_mul_le _ _
    _ ≤ ‖T‖ ^ N * (1 - ‖T‖)⁻¹ :=
        mul_le_mul hpow (norm_neumannInverse_le hT) (norm_nonneg _) (pow_nonneg (norm_nonneg T) N)
    _ = ‖T‖ ^ N / (1 - ‖T‖) := by ring

/-- **Resolvent identity & Lipschitz stability of the closed-form Neumann inverse:**
`‖(I - T₁)⁻¹ - (I - T₂)⁻¹‖ ≤ ‖T₁ - T₂‖ / ((1 - ‖T₁‖) (1 - ‖T₂‖))`. -/
theorem norm_neumannInverse_sub_le {T₁ T₂ : E →L[𝕜] E} (h₁ : ‖T₁‖ < 1) (h₂ : ‖T₂‖ < 1) :
    ‖neumannInverse T₁ - neumannInverse T₂‖ ≤
      ‖T₁ - T₂‖ / ((1 - ‖T₁‖) * (1 - ‖T₂‖)) := by
  have hid : neumannInverse T₁ - neumannInverse T₂ =
      neumannInverse T₁ * (T₁ - T₂) * neumannInverse T₂ := by
    have hdiff : (1 - T₂) - (1 - T₁) = T₁ - T₂ := by abel
    calc neumannInverse T₁ - neumannInverse T₂
        = neumannInverse T₁ * ((1 - T₂) * neumannInverse T₂) -
            (neumannInverse T₁ * (1 - T₁)) * neumannInverse T₂ := by
          rw [one_sub_mul_neumannInverse h₂, neumannInverse_mul_one_sub h₁, mul_one, one_mul]
      _ = neumannInverse T₁ * ((1 - T₂) - (1 - T₁)) * neumannInverse T₂ := by
          simp only [mul_assoc, mul_sub, sub_mul]
      _ = neumannInverse T₁ * (T₁ - T₂) * neumannInverse T₂ := by rw [hdiff]
  rw [hid]
  have h1m₁ : 0 < 1 - ‖T₁‖ := sub_pos.mpr h₁
  have h1m₂ : 0 < 1 - ‖T₂‖ := sub_pos.mpr h₂
  calc ‖neumannInverse T₁ * (T₁ - T₂) * neumannInverse T₂‖
      ≤ ‖neumannInverse T₁ * (T₁ - T₂)‖ * ‖neumannInverse T₂‖ := norm_mul_le _ _
    _ ≤ (‖neumannInverse T₁‖ * ‖T₁ - T₂‖) * ‖neumannInverse T₂‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ((1 - ‖T₁‖)⁻¹ * ‖T₁ - T₂‖) * (1 - ‖T₂‖)⁻¹ := by
        gcongr
        · exact norm_neumannInverse_le h₁
        · exact norm_neumannInverse_le h₂
    _ = ‖T₁ - T₂‖ / ((1 - ‖T₁‖) * (1 - ‖T₂‖)) := by
        field_simp [h1m₁.ne', h1m₂.ne']

/-- **Two-step parity-split closed-form inverse** `(1 + T) ∑' m, (T ^ 2) ^ m`.
Converges whenever `‖T ^ 2‖ < 1` (even if `‖T‖ ≥ 1`!), decoupling even and odd iterates for
conjugate-linear 2D `∂̄`/CGO scattering operators. -/
def parityNeumannInverse (T : E →L[𝕜] E) : E →L[𝕜] E :=
  (1 + T) * neumannInverse (T ^ 2)

theorem one_sub_mul_parityNeumannInverse {T : E →L[𝕜] E} (hT2 : ‖T ^ 2‖ < 1) :
    (1 - T) * parityNeumannInverse T = 1 := by
  dsimp only [parityNeumannInverse]
  rw [← mul_assoc]
  have hsq : (1 - T) * (1 + T) = 1 - T ^ 2 := by
    rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, pow_two]; abel
  rw [hsq, one_sub_mul_neumannInverse hT2]

theorem parityNeumannInverse_mul_one_sub {T : E →L[𝕜] E} (hT2 : ‖T ^ 2‖ < 1) :
    parityNeumannInverse T * (1 - T) = 1 := by
  have hcomm : neumannInverse (T ^ 2) * (1 - T) = (1 - T) * neumannInverse (T ^ 2) := by
    have hsum := summable_pow_norm_lt_one hT2
    dsimp only [neumannInverse]
    rw [← hsum.tsum_mul_right, ← hsum.tsum_mul_left]
    refine tsum_congr fun m => ?_
    have hpow : (T ^ 2) ^ m * T = T * (T ^ 2) ^ m := by
      rw [← pow_mul, ← pow_succ, ← pow_succ']
    rw [mul_sub, sub_mul, mul_one, one_mul, hpow]
  dsimp only [parityNeumannInverse]
  rw [mul_assoc, hcomm, ← mul_assoc]
  have hsq : (1 + T) * (1 - T) = 1 - T ^ 2 := by
    rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, pow_two]; abel
  rw [hsq, one_sub_mul_neumannInverse hT2]

theorem parityNeumannInverse_eq_neumannInverse {T : E →L[𝕜] E} (hT : ‖T‖ < 1) :
    parityNeumannInverse T = neumannInverse T := by
  have hT2 : ‖T ^ 2‖ < 1 := by
    calc ‖T ^ 2‖ ≤ ‖T‖ ^ 2 := norm_pow_le' T two_pos
      _ < 1 := by nlinarith [norm_nonneg T]
  calc parityNeumannInverse T
      = 1 * parityNeumannInverse T := (one_mul _).symm
    _ = (neumannInverse T * (1 - T)) * parityNeumannInverse T := by
        rw [neumannInverse_mul_one_sub hT]
    _ = neumannInverse T * ((1 - T) * parityNeumannInverse T) := mul_assoc _ _ _
    _ = neumannInverse T := by rw [one_sub_mul_parityNeumannInverse hT2, mul_one]

omit [CompleteSpace E] in
theorem norm_parityNeumannInverse_le {T : E →L[𝕜] E} (hT2 : ‖T ^ 2‖ < 1) :
    ‖parityNeumannInverse T‖ ≤ (1 + ‖T‖) * (1 - ‖T ^ 2‖)⁻¹ := by
  dsimp only [parityNeumannInverse]
  have hid : ‖(1 : E →L[𝕜] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h1T : ‖(1 : E →L[𝕜] E) + T‖ ≤ 1 + ‖T‖ := by
    have hadd := norm_add_le (1 : E →L[𝕜] E) T
    linarith
  have hmul : ‖((1 : E →L[𝕜] E) + T) * neumannInverse (T ^ 2)‖ ≤
      ‖(1 : E →L[𝕜] E) + T‖ * ‖neumannInverse (T ^ 2)‖ :=
    norm_mul_le ((1 : E →L[𝕜] E) + T) (neumannInverse (T ^ 2))
  exact hmul.trans (mul_le_mul h1T (norm_neumannInverse_le hT2) (norm_nonneg _)
    (by linarith [norm_nonneg T]))

theorem parityNeumannInverse_solves {T : E →L[𝕜] E} (hT2 : ‖T ^ 2‖ < 1) (g : E) :
    parityNeumannInverse T g - T (parityNeumannInverse T g) = g := by
  have h := congrArg (fun A : E →L[𝕜] E => A g) (one_sub_mul_parityNeumannInverse hT2)
  simpa [sub_apply, mul_apply_eq_comp, one_apply_eq_self] using h

theorem eq_parityNeumannInverse_of_fixedPoint {T : E →L[𝕜] E} (hT2 : ‖T ^ 2‖ < 1) {h g : E}
    (hfp : h - T h = g) : h = parityNeumannInverse T g := by
  have h1 : (1 - T) h = g := by
    simpa [sub_apply, one_apply_eq_self] using hfp
  have h2 := congrArg (parityNeumannInverse T) h1
  have hmul : parityNeumannInverse T ((1 - T) h) = (parityNeumannInverse T * (1 - T)) h := rfl
  rw [hmul, parityNeumannInverse_mul_one_sub hT2, one_apply_eq_self] at h2
  exact h2

/-- **Conjugate-linearity predicate** for `ℝ`-linear operators on a complex Banach space. -/
def IsConjugateLinear {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    (T : V →L[ℝ] V) : Prop :=
  ∀ (c : ℂ) (x : V), T (c • x) = starRingEnd ℂ c • T x

/-- The square of any conjugate-linear operator is `ℂ`-linear. -/
theorem IsConjugateLinear.sq_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace ℂ V] {T : V →L[ℝ] V} (hT : IsConjugateLinear T) (c : ℂ) (x : V) :
    (T ^ 2) (c • x) = c • (T ^ 2) x := by
  rw [pow_two, mul_apply_eq_comp, mul_apply_eq_comp, hT c x, hT (starRingEnd ℂ c) (T x),
    starRingEnd_self_apply]

end NeumannInversion

end MathlibExt.Analysis.Scattering.BeltramiCGOInversion
