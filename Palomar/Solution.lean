/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
import MathlibExt.Analysis.Scattering.KerrKAssembly3D
import MathlibExt.Analysis.Scattering.KerrKNonVacuity3D
import MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal FourierTransform

namespace WavenumberIncreasingStability3DChallenge

/-- Points of `ℝ³` as `Fin 3 → ℝ` (for Kerr–Maxwell on the cube `Q = (0, π)³`). -/
abbrev R3 := Fin 3 → ℝ
/-- Integer lattice `ℤ³` for PEC cube resonance frequencies. -/
abbrev Z3 := Fin 3 → ℤ
/-- Complex vector fields on `ℝ³`. -/
abbrev VF := R3 → Fin 3 → ℂ
/-- Open cube `Q = (0, π)³`. -/
def cubeQ : Set R3 := Set.pi univ fun _ => Ioo 0 π
/-- Closed cube `Q̄ = [0, π]³`. -/
def cubeQc : Set R3 := Set.pi univ fun _ => Icc 0 π
/-- Interior support cube `K = [a, π - a]³`. -/
def cubeK (a : ℝ) : Set R3 := Set.pi univ fun _ => Icc a (π - a)
/-- Real partial derivative `∂ᵢ f`. -/
def pd (i : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ := fderiv ℝ f x (Pi.single i 1)
/-- Laplacian `Δ f = ∑ᵢ ∂ᵢ∂ᵢ f`. -/
def lap (f : R3 → ℝ) (x : R3) : ℝ := ∑ i, pd i (pd i f) x
/-- Global partial derivative `∂ⱼ F` of a complex scalar field. -/
def pdC (j : Fin 3) (F : R3 → ℂ) (x : R3) : ℂ := fderiv ℝ F x (Pi.single j 1)
/-- Partial derivative within `Q̄` of a complex scalar field. -/
def pdWC (i : Fin 3) (f : R3 → ℂ) (x : R3) : ℂ := fderivWithin ℝ f cubeQc x (Pi.single i 1)
/-- `∇ × E` with derivatives within `Q̄` (for solutions). -/
def curlW (E : VF) (x : R3) : Fin 3 → ℂ :=
  ![pdWC 1 (fun y => E y 2) x - pdWC 2 (fun y => E y 1) x,
    pdWC 2 (fun y => E y 0) x - pdWC 0 (fun y => E y 2) x,
    pdWC 0 (fun y => E y 1) x - pdWC 1 (fun y => E y 0) x]
/-- `∇ × E` with global derivatives (for entire linear Maxwell data). -/
def curlG (E : VF) (x : R3) : Fin 3 → ℂ :=
  ![pdC 1 (fun y => E y 2) x - pdC 2 (fun y => E y 1) x,
    pdC 2 (fun y => E y 0) x - pdC 0 (fun y => E y 2) x,
    pdC 0 (fun y => E y 1) x - pdC 1 (fun y => E y 0) x]
/-- Hermitian squared modulus `|z|² = ∑ᵢ |zᵢ|²`. -/
def nsq (z : Fin 3 → ℂ) : ℝ := ∑ i, ‖z i‖ ^ 2
/-- Squared Euclidean norm `|n|² = ∑ᵢ nᵢ²` of an integer mode `n ∈ ℤ³`. -/
def sqn (n : Z3) : ℝ := ∑ i, ((n i : ℝ)) ^ 2
/-- Spectral-gap condition `KGap k`: `||n|² - k²| ≥ 1/2` for every `n ∈ ℤ³`. -/
def KGap (k : ℝ) : Prop := ∀ n : Z3, 1 / 2 ≤ |sqn n - k ^ 2|
/-- Admissible lossless scalar Kerr class `𝒦(a, M)`. -/
def KClass (a M : ℝ) (q : R3 → ℝ) : Prop :=
  ContDiff ℝ 4 q ∧ tsupport q ⊆ cubeK a ∧ ∫ x, (lap q x) ^ 2 ≤ M ^ 2 ∧
    (∀ j, ∫ x, (lap (pd j q) x) ^ 2 ≤ M ^ 2) ∧ ∀ i j, ∫ x, (lap (pd i (pd j q)) x) ^ 2 ≤ M ^ 2
/-- Entire `C⁴` linear time-harmonic Maxwell data satisfying `∇ × ∇ × v = k² v`. -/
def IsMaxData (k : ℝ) (v : VF) : Prop :=
  ContDiff ℝ 4 v ∧ ∀ x, curlG (curlG v) x = ((k ^ 2 : ℝ) : ℂ) • v x
/-- `‖v‖_{C⁴(Q̄)} ≤ ρ`. -/
def C4LeV (v : VF) (ρ : ℝ) : Prop :=
  ∀ x ∈ cubeQc, ∀ n ≤ 4, ‖iteratedFDeriv ℝ n v x‖ ≤ ρ
/-- PEC-parity Fourier coefficient of component `j` of `w` on `Q = (0, π)³`. -/
def pecCoeff (w : VF) (j : Fin 3) (n : Fin 3 → ℤ) : ℂ :=
  ((1 / π ^ 3 : ℝ) : ℂ) * ∫ x in cubeQ, w x j *
    ∏ i, (((if i = j then Real.cos (n i * x i) else Real.sin (n i * x i)) : ℝ) : ℂ)
/-- `|n|₁ = ∑ᵢ |nᵢ|`. -/
def n1Norm (n : Fin 3 → ℤ) : ℝ := ∑ i, |((n i : ℤ) : ℝ)|
/-- PEC Wiener norm bound `‖w‖_{W²,𝒫} ≤ r`. -/
def W2PNormLe (w : VF) (r : ℝ) : Prop :=
  (∀ j, Summable (fun n => (1 + n1Norm n) ^ 2 * ‖pecCoeff w j n‖)) ∧
    ∑ j, ∑' n, (1 + n1Norm n) ^ 2 * ‖pecCoeff w j n‖ ≤ r
/-- Tangential-curl boundary `L²(∂Q)` squared norm `‖ν × (∇ × f)‖²_{L²(∂Q)}`. -/
def tanCurlSq (f : VF) : ℝ :=
  ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
    ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), ‖curlW f (Fin.insertNth i 0 y) j‖ ^ 2) +
      ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), ‖curlW f (Fin.insertNth i π y) j‖ ^ 2)
/-- Small `C²(Q̄)` solution of Kerr–Maxwell `∇ × ∇ × u - k² u + q |u|² u = 0` matching `v`
tangentially on `∂Q`. -/
def IsSmallSolK (q : R3 → ℝ) (k r₀ : ℝ) (v u : VF) : Prop :=
  ContDiffOn ℝ 2 u cubeQc ∧
    (∀ x ∈ cubeQ,
      curlW (curlW u) x - ((k ^ 2 : ℝ) : ℂ) • u x + ((q x * nsq (u x) : ℝ) : ℂ) • u x = 0) ∧
    (∀ x ∈ cubeQc, ∀ i, (x i = 0 ∨ x i = π) → ∀ j, j ≠ i → u x j = v x j) ∧
    W2PNormLe (fun x => u x - v x) r₀
/-- Tangential-curl boundary data proximity `≤ δ` for scalar Kerr–Maxwell at wavenumber `k`. -/
def KDataClose (k ρ₀ r₀ δ : ℝ) (q q' : R3 → ℝ) : Prop :=
  ∀ v, IsMaxData k v → C4LeV v ρ₀ → ∃ u u', IsSmallSolK q k r₀ v u ∧ IsSmallSolK q' k r₀ v u' ∧
    tanCurlSq (fun x => u x - u' x) ≤ δ ^ 2
/-- Three-dimensional Euclidean Hilbert space `ℝ³` (for fixed-domain Helmholtz stability). -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- Bounded measurable contrasts `L^∞(X)` on `X ⊆ E3`. -/
abbrev LInfE3 (X : Set E3) := Lp ℂ ∞ ((volume : Measure E3).restrict X)
/-- Zero-extension of `η ∈ L^∞(X)` to `E3`. -/
def contrastExt (X : Set E3) (η : LInfE3 X) (x : E3) : ℂ := X.indicator (η : E3 → ℂ) x
/-- Helmholtz potential `q(x) = k² 1_X(x) η(x)`. -/
def cgoPotential (k : ℝ) (X : Set E3) (η : LInfE3 X) (x : E3) : ℂ :=
  ((k : ℂ) ^ 2) * X.indicator (η : E3 → ℂ) x
/-- Weak `H¹(Ω)` representative `(u, D)` along an orthonormal frame `b`. -/
def IsDomH1 (b : OrthonormalBasis (Fin 3) ℝ E3) (Ω : Set E3) (u : E3 → ℂ)
    (D : Fin 3 → E3 → ℂ) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧ (∀ j, MemLp (D j) 2 (volume.restrict Ω)) ∧
    ∀ j, ∀ {φ : E3 → ℂ}, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, u x * fderiv ℝ φ x (b j) = -∫ x, D j x * φ x
/-- `H¹(Ω)` norm `(‖u‖_{L²(Ω)}² + ∑ⱼ ‖Dⱼ‖_{L²(Ω)}²)^{1/2}`. -/
def domH1Norm (Ω : Set E3) (u : E3 → ℂ) (D : Fin 3 → E3 → ℂ) : ℝ :=
  Real.sqrt ((eLpNorm u 2 (volume.restrict Ω)).toReal ^ 2 +
    ∑ j : Fin 3, (eLpNorm (D j) 2 (volume.restrict Ω)).toReal ^ 2)
/-- Bilinear Helmholtz form `B_{k,q}(v, w) = ∑ⱼ ∫_Ω Dv_j Dw_j - ∫_Ω (k² + q) v w`. -/
def domFormRaw (Ω : Set E3) (k : ℝ) (q : E3 → ℂ) (v : E3 → ℂ) (Dv : Fin 3 → E3 → ℂ)
    (w : E3 → ℂ) (Dw : Fin 3 → E3 → ℂ) : ℂ :=
  (∑ j : Fin 3, ∫ x in Ω, Dv j x * Dw j x) - ∫ x in Ω, ((k : ℂ) ^ 2 + q x) * v x * w x
/-- `C²` test functions compactly supported in `Ω`. -/
def IsDomTest (Ω : Set E3) (φ : E3 → ℂ) : Prop :=
  ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω
/-- Weak solution of `Δ u + (k² + q) u = 0` in `Ω`. -/
def IsDomWeakSol (b : OrthonormalBasis (Fin 3) ℝ E3) (Ω : Set E3) (k : ℝ) (q : E3 → ℂ)
    (u : E3 → ℂ) (D : Fin 3 → E3 → ℂ) : Prop :=
  IsDomH1 b Ω u D ∧ ∀ {φ : E3 → ℂ}, IsDomTest Ω φ →
    domFormRaw Ω k q u D φ (fun j x => fderiv ℝ φ x (b j)) = 0
/-- `(w, Dw) ∈ H¹₀(Ω)` as an `H¹(Ω)` limit of `C²` compactly supported tests. -/
def IsDomH10 (b : OrthonormalBasis (Fin 3) ℝ E3) (Ω : Set E3) (w : E3 → ℂ)
    (Dw : Fin 3 → E3 → ℂ) : Prop :=
  ∃ φ : ℕ → E3 → ℂ, (∀ n, IsDomTest Ω (φ n)) ∧
    Tendsto (fun n => eLpNorm (φ n - w) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
    ∀ j, Tendsto (fun n => eLpNorm ((fun x => fderiv ℝ (φ n) x (b j)) - Dw j) 2
      (volume.restrict Ω)) atTop (𝓝 0)
/-- Weak Cauchy-data distance `≤ δ` at wavenumber `k` on one fixed domain `Ω` (no non-resonance
assumption). -/
def HasDomDataDistLe (b : OrthonormalBasis (Fin 3) ℝ E3) (Ω : Set E3) (k : ℝ)
    (q₁ q₂ : E3 → ℂ) (δ : ℝ) : Prop :=
  ∀ u₁ D₁, IsDomWeakSol b Ω k q₁ u₁ D₁ →
    ∃ v₂ D₂, IsDomWeakSol b Ω k q₂ v₂ D₂ ∧ IsDomH10 b Ω (u₁ - v₂) (D₁ - D₂) ∧
      ∀ g Dg, IsDomWeakSol b Ω k q₂ g Dg →
        ‖domFormRaw Ω k q₂ v₂ D₂ g Dg - domFormRaw Ω k q₁ u₁ D₁ g Dg‖ ≤
          δ * domH1Norm Ω u₁ D₁ * domH1Norm Ω g Dg
/-- Explicit Helmholtz stability constants `P₀, P₁, C_E` and Fourier band radius `ρ_T`. -/
def helmP0 (L k M : ℝ) : ℝ :=
  Real.sqrt (L ^ 3) * (2 * (1 + 3 * |k|) +
    6 * Real.sqrt (16 * (L / (2 * Real.pi)) ^ 2 * (5 + k ^ 2)) * (k ^ 2 * M))
def helmP1 (L : ℝ) : ℝ := 24 * Real.sqrt (L ^ 3)
def helmCE (L k M : ℝ) : ℝ := 48 * L ^ 4 * k ^ 2 * M * (L * k ^ 2 * M / Real.pi)
def bandRadius (α T : ℝ) : ℝ := (T⁻¹) ^ (-(2 / (2 * α + 3)))

private lemma hasDomDataDistLe_to_lib {b : OrthonormalBasis (Fin 3) ℝ E3} {Ω : Set E3}
    {k : ℝ} {q₁ q₂ : E3 → ℂ} {δ : ℝ}
    (h : HasDomDataDistLe b Ω k q₁ q₂ δ) :
    MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.HasDomDataDistLe b Ω k q₁ q₂ δ := by
  intro u₁ hu₁
  obtain ⟨v₂, D₂, ⟨hv₂_h1, hv₂_sol⟩, hh10, hbd⟩ := h u₁.u u₁.D ⟨⟨u₁.memLp_u, u₁.memLp_D, u₁.weakDeriv⟩, hu₁⟩
  refine ⟨⟨v₂, D₂, hv₂_h1.1, hv₂_h1.2.1, hv₂_h1.2.2⟩, hv₂_sol, hh10, fun g hg => ?_⟩
  exact hbd g.u g.D ⟨⟨g.memLp_u, g.memLp_D, g.weakDeriv⟩, hg⟩

private lemma hasDomDataDistLe_from_lib {b : OrthonormalBasis (Fin 3) ℝ E3} {Ω : Set E3}
    {k : ℝ} {q₁ q₂ : E3 → ℂ} {δ : ℝ}
    (h : MathlibExt.Analysis.Scattering.HelmholtzWeakDomData3D.HasDomDataDistLe b Ω k q₁ q₂ δ) :
    HasDomDataDistLe b Ω k q₁ q₂ δ := by
  intro u₁ D₁ ⟨hu₁_h1, hu₁_sol⟩
  obtain ⟨v₂, hv₂_sol, hh10, hbd⟩ := h ⟨u₁, D₁, hu₁_h1.1, hu₁_h1.2.1, hu₁_h1.2.2⟩ hu₁_sol
  refine ⟨v₂.u, v₂.D, ⟨⟨v₂.memLp_u, v₂.memLp_D, v₂.weakDeriv⟩, hv₂_sol⟩, hh10,
    fun g Dg ⟨hg_h1, hg_sol⟩ => ?_⟩
  exact hbd ⟨g, Dg, hg_h1.1, hg_h1.2.1, hg_h1.2.2⟩ hg_sol

theorem kerr_maxwell_increasing_stability_3d
    (a : ℝ) (ha : 0 < a) (ha2 : a < π / 2) (M : ℝ) (hM : 0 < M) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧ ∃ r₁ : ℝ, 0 < r₁ ∧
      ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧
        ∀ k : ℝ, 0 < k → KGap k →
        ∀ q q' : R3 → ℝ, KClass a M q → KClass a M q' →
        ∀ δ : ℝ, 0 < δ → δ * (1 + k) ^ 20 ≤ c₀ → KDataClose k ρ₀ r₀ δ q q' →
          √(∫ x in cubeQ, (q x - q' x) ^ 2) ≤
            C₁ * (1 + k) ^ 26 * δ ^ (2 / 5 : ℝ) + C₂ * (k + Real.log (1 / δ)) ^ (-4 : ℝ) :=
  MathlibExt.Analysis.Scattering.KerrMaxwellStability3D.kerrStabThmKk a ha ha2 M hM

theorem kerr_maxwell_increasing_stability_nonvacuity_3d
    {a : ℝ} (ha : 0 < a) (ha2 : a < π / 2) {M : ℝ} (hM : 0 < M) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    ∃ ρ₀ r₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ r₁ ∧ 0 < r₀ ∧ r₀ ≤ r₁ ∧
      ∀ c₀ : ℝ, 0 < c₀ → ∀ k : ℝ, 0 < k → KGap k → ∃ δ : ℝ, 0 < δ ∧ δ * (1 + k) ^ 20 ≤ c₀ ∧
        ∃ q q' : R3 → ℝ, KClass a M q ∧ KClass a M q' ∧ q ≠ q' ∧ KDataClose k ρ₀ r₀ δ q q' :=
  MathlibExt.Analysis.Scattering.KerrMaxwellForward3D.kerrStabThmKk_hyp_nonempty ha ha2 hM hr₁

theorem helmholtz_fixed_domain_increasing_stability_ku_3d
    {X : Set E3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : E3) R) (k : ℝ) (η₁ η₂ : LInfE3 X) {L M δ α S_H : ℝ}
    (hRL : 2 * R < L) (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M) (hδ0 : 0 < δ)
    (b₀ : OrthonormalBasis (Fin 3) ℝ E3) {Ω : Set E3} {R' : ℝ} (hXΩ : X ⊆ Ω)
    (hΩR : Ω ⊆ Metric.closedBall (0 : E3) R') (hR'L : 2 * R' < L)
    (hdata : HasDomDataDistLe b₀ Ω k (cgoPotential k X η₁) (cgoPotential k X η₂) δ)
    (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_int : Integrable (fun ζ : E3 => ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂))) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : E3, ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂))) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hℓ1 : 8 * L ≤ Real.log (1 / δ))
    (hℓ2 : 8 * L * (L * k ^ 2 * M / Real.pi) ≤ Real.log (1 / δ))
    (hℓ3 : (8 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)) ≤ Real.log (1 / δ)) :
    (eLpNorm (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂))) 2 volume).toReal ≤
      Real.sqrt (4 * Real.pi / 3) *
          (9 * (Real.exp (4 * L * |k|) * Real.sqrt δ) *
            (helmP0 L k M + helmP1 L * ((Real.log (1 / δ) + 8 * L * |k|) / (8 * L))) ^ 2) *
          bandRadius α (Real.log (1 / δ) + 8 * L * |k|) ^ ((3 : ℝ) / 2) +
        (Real.sqrt (4 * Real.pi / 3) * helmCE L k M + S_H) *
          ((Real.log (1 / δ) + 8 * L * |k|)⁻¹) ^ (2 * α / (2 * α + 3)) := by
  have h := MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D.helmholtz_increasing_stability_KU_fixedDomain
    hX hR hXsub k η₁ η₂ hRL hM₁ hM₂ hδ0 b₀ hXΩ hΩR hR'L (hasDomDataDistLe_to_lib hdata)
    hα hSH hsob_int hsob_le hℓ1 hℓ2 hℓ3
  simpa only [MeasureTheory.Lp.norm_toLp] using h

theorem helmholtz_fixed_domain_log_stability_3d
    {X : Set E3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : E3) R) (k : ℝ) (η₁ η₂ : LInfE3 X) {L M δ α S_H : ℝ}
    (hRL : 2 * R < L) (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M) (hδ0 : 0 < δ)
    (b₀ : OrthonormalBasis (Fin 3) ℝ E3) {Ω : Set E3} {R' : ℝ} (hXΩ : X ⊆ Ω)
    (hΩR : Ω ⊆ Metric.closedBall (0 : E3) R') (hR'L : 2 * R' < L)
    (hdata : HasDomDataDistLe b₀ Ω k (cgoPotential k X η₁) (cgoPotential k X η₂) δ)
    (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_int : Integrable (fun ζ : E3 => ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂))) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : E3, ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂))) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hℓ1 : 8 * L ≤ Real.log (1 / δ))
    (hℓ2 : 8 * L * (L * k ^ 2 * M / Real.pi) ≤ Real.log (1 / δ))
    (hℓ3 : (8 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)) ≤ Real.log (1 / δ)) :
    (eLpNorm (contrastExt X (((k : ℂ) ^ 2) • (η₁ - η₂))) 2 volume).toReal ≤
      Real.sqrt (4 * Real.pi / 3) *
          (9 * Real.sqrt δ * (helmP0 L k M + helmP1 L * (Real.log (1 / δ) / (8 * L))) ^ 2) *
          bandRadius α (Real.log (1 / δ)) ^ ((3 : ℝ) / 2) +
        (Real.sqrt (4 * Real.pi / 3) * helmCE L k M + S_H) *
          ((Real.log (1 / δ))⁻¹) ^ (2 * α / (2 * α + 3)) := by
  have h := MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D.helmholtz_log_stability_fixedDomain
    hX hR hXsub k η₁ η₂ hRL hM₁ hM₂ hδ0 b₀ hXΩ hΩR hR'L (hasDomDataDistLe_to_lib hdata)
    hα hSH hsob_int hsob_le hℓ1 hℓ2 hℓ3
  simpa only [MeasureTheory.Lp.norm_toLp] using h

theorem helmholtz_fixed_domain_hyps_consistent_3d
    {X : Set E3} (hX : MeasurableSet X) (k : ℝ) (η : LInfE3 X) {L α : ℝ} (hL : 0 < L)
    (b₀ : OrthonormalBasis (Fin 3) ℝ E3) (Ω : Set E3) :
    ∃ M δ S_H : ℝ, ‖η‖ ≤ M ∧ 0 < δ ∧ 0 ≤ S_H ∧
      HasDomDataDistLe b₀ Ω k (cgoPotential k X η) (cgoPotential k X η) δ ∧
      Integrable (fun ζ : E3 => ‖ζ‖ ^ (2 * α) *
        ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η - η))) ζ‖ ^ 2) volume ∧
      (∫ ζ : E3, ‖ζ‖ ^ (2 * α) *
        ‖𝓕 (contrastExt X (((k : ℂ) ^ 2) • (η - η))) ζ‖ ^ 2) ≤ S_H ^ 2 ∧
      8 * L ≤ Real.log (1 / δ) ∧
      8 * L * (L * k ^ 2 * ‖η‖ / Real.pi) ≤ Real.log (1 / δ) ∧
      (8 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)) ≤ Real.log (1 / δ) := by
  obtain ⟨M, δ, S_H, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    MathlibExt.Analysis.Scattering.HelmholtzFixedDomainStability3D.helmholtz_log_stability_fixedDomain_hyps_consistent
      hX k η hL b₀ Ω
  exact ⟨M, δ, S_H, h1, h2, h3, hasDomDataDistLe_from_lib h4, h5, h6, h7, h8, h9⟩

end WavenumberIncreasingStability3DChallenge
