import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.CentralCharacterTwist
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.Statement
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology Matrix.Norms.Operator Classical GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.BorelJacquet
open GeneralLinearForms.MultOne (IsInvariant CuspRep)
open GeneralLinearForms.Spectrum (IsUnitary Central IsCell Reps)
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

variable (η : (Ad k)ˣ →* ℂ)
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous IsCuspidalFunction₂ Lev AdeleTopologyProperties IsSmoothVector₃ gv lnd)
open GeneralLinearForms.ConverseTheoremPreliminaries (cv)
open GeneralLinearForms.GodementJacquet (HasModerateGrowthOfOrder IsRapidlyDecreasingOnBands)
open GeneralLinearForms.KernelsHeckeCharacters (Ker)
open GeneralLinearForms.Spectrum (m1 sc IsContinuousCompactSupport₄ rightConvolution₆ IsSubrep space)
variable {r : ℕ} (e : Fin r → Lie k n)
def IsCasimirFamily : Prop := Submodule.span ℝ (Set.range e) = ⊤ ∧ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (Φ : Lie k n →ₗ[ℝ] Lie k n →ₗ[ℝ] V),
  ∑ i, Φ (star (e i)) (star (e i)) = ∑ i, Φ (e i) (e i) ∧
  ∀ Y, ∑ i, Φ (Y * e i) (star (e i)) = ∑ i, Φ (e i) (star (e i) * Y) ∧ ∑ i, Φ (e i * Y) (star (e i)) = ∑ i, Φ (e i) (Y * star (e i))
def CasimirOperator₃ (φ : G k n → ℂ) : G k n → ℂ := ∑ i, D (e i) (D (star (e i)) φ)
def LieLaplacian (φ : G k n → ℂ) : G k n → ℂ := ∑ i, D (e i) (D (e i) φ)
def CompactLaplacian (φ : G k n → ℂ) : G k n → ℂ := ∑ i, D (e i - star (e i)) (D (e i - star (e i)) φ)
def pl (T : (G k n → ℂ) → G k n → ℂ) (p : Polynomial ℂ) (φ : G k n → ℂ) : G k n → ℂ := p.sum fun m c => c • T^[m] φ
def IsSmoothWithLevel (φ : G k n → ℂ) : Prop := IsSmooth φ ∧ HasLevel φ
def HasUnitaryGroupType {d : ℕ} (ρ : unitary (Lie k n) →* Matrix (Fin d) (Fin d) ℂ) (φ : G k n → ℂ) : Prop :=
  ∀ c : unitary (Lie k n) →₀ ℂ, (c.sum fun κ a => a • ρ κ) = 0 → (c.sum fun κ a => a • R (maximalCompactInclusion κ) φ) = 0
def InMax (κ : G k n) : Prop := (infPart κ).val ∈ unitary (Lie k n) ∧ ∀ v, gv v κ ∈ KO v n
def IsSub (P : (G k n → ℂ) → Prop) : Prop := ∃ V : Submodule ℂ (G k n → ℂ), ∀ φ, φ ∈ V ↔ P φ
variable [AdeleTopologyProperties k]
def IsSmoothBoundedCuspidalVector (φ : G k n → ℂ) : Prop := HasLevel φ ∧ IsCuspidalFunction₂ φ ∧ Central η φ ∧ ∃ w : AdelicBoundedContinuous k n, ⇑w = φ ∧ IsSmoothVector₃ w
def IsKilledByLaplacianPolynomial (M : (Ad k)ˣ) (p : Polynomial ℂ) (φ : G k n → ℂ) : Prop := IsSmoothBoundedCuspidalVector η φ ∧ Lev Set.univ M φ ∧ pl (LieLaplacian e) p φ = 0
def IsConjugationInvariantSmoothingKernel (α : G k n → ℝ) : Prop := (∃ M, Ker M α) ∧ (∀ κ y, InMax κ → α (κ⁻¹ * y * κ) = α y) ∧ ∀ w : AdelicBoundedContinuous k n, ∃ w' : AdelicBoundedContinuous k n, ⇑w' = cv α w ∧ IsSmoothVector₃ w'
def twistedNormalizedKernel (u : ℝ) (α : G k n → ℝ) (y : G k n) : ℂ := α y * Complex.exp (u * lnd y * Complex.I) / (∫ x, α x ∂Measure.haar : ℝ)
structure Good (β : G k n → ℂ) : Prop where
  cc : IsContinuousCompactSupport₄ β ∧ ∫ y, ‖β y‖ ∂Measure.haar = 1
  convolutionCommMaximalCompact : ∀ κ f, InMax κ → rightConvolution₆ β (R κ f) = R κ (rightConvolution₆ β f)
  smooth : ∀ f, Continuous f → IsSmoothWithLevel (rightConvolution₆ β f) ∧ (IsCuspidalFunction₂ f → IsCuspidalFunction₂ (rightConvolution₆ β f)) ∧ (Central η f → Central η (rightConvolution₆ β f))
  bc : ∀ w : AdelicBoundedContinuous k n, ∃ w' : AdelicBoundedContinuous k n, ⇑w' = rightConvolution₆ β w ∧ IsSmoothVector₃ w' ∧ ‖w'‖ ≤ ‖w‖
  mg : ∀ s f, HasModerateGrowthOfOrder s f → IsCuspidalFunction₂ f → Central η f → ∃ w : AdelicBoundedContinuous k n, ⇑w = rightConvolution₆ β f
  godementBound₄ : ∃ C : ℝ, ∀ w : AdelicBoundedContinuous k n, IsCuspidalFunction₂ w → Central η ⇑w → (∀ g, ‖rightConvolution₆ β w g‖ ≤ C * ∫ x, ‖w x‖ ∂m1 k n) ∧
    ∀ w' : AdelicBoundedContinuous k n, IsCuspidalFunction₂ w' → Central η ⇑w' → sc (rightConvolution₆ β w) w' = sc w (rightConvolution₆ β w')
section
variable (k n)
def ExistsCasimirFamily : Prop := ∃ (r : ℕ) (e : Fin r → Lie k n), IsCasimirFamily e
def St_gen : Prop := Submonoid.closure ({y : G k n | (infPart y).val ∈ unitary (Lie k n)} ∪ Set.range ex) = ⊤ ∧
  (∀ X : Lie k n, Continuous (fun t : ℝ => ex (t • X)) ∧ ex ((0 : ℝ) • X) = 1 ∧ (∀ s t : ℝ, ex ((s + t) • X) = ex (s • X) * ex (t • X)) ∧ (star X = -X → ∃ κ, ex X = maximalCompactInclusion κ)) ∧
  ∀ M, ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 (1 : G k n), ∃ X : Lie k n, ‖X‖ < ε ∧ ∀ φ, Lev Set.univ M φ → R y φ = R (ex X) φ
def St_lie : Prop := (∀ N ∈ 𝓝 (1 : G k n), ∃ M, ∀ φ, FixedBy N φ → Lev Set.univ M φ) ∧
  (∀ M (φ : G k n → ℂ), Lev Set.univ M φ → HasLevel φ ∧ (∀ X, Lev Set.univ M (D X φ)) ∧ ∀ x, Lev Set.univ M (R (atInf x) φ)) ∧
  (∀ φ : G k n → ℂ, IsSmoothWithLevel φ → Continuous φ ∧ (∀ X g, HasDerivAt (fun t : ℝ => φ (g * ex (t • X))) (D X φ g) 0) ∧
    ∀ y, IsSmoothWithLevel (R y φ) ∧ ∀ X, D X (R y φ) = R y (D ((infPart y).inv * X * (infPart y).val) φ)) ∧
  ∃ (P : Submodule ℂ (G k n → ℂ)) (d : Lie k n →ₗ[ℝ] Module.End ℂ P), (∀ φ, φ ∈ P ↔ IsSmoothWithLevel φ) ∧ (∀ X φ, (d X φ).1 = D X φ.1) ∧ ∀ X Y, d (X * Y - Y * X) = d X * d Y - d Y * d X
def St_par : Prop := ∀ (w : AdelicBoundedContinuous k n) (a : G k n → ℂ) (b : Lie k n → ℝ), IsContinuousCompactSupport₄ a → ContDiff ℝ (⊤ : ℕ∞) b → HasCompactSupport b →
  ∃ T : Lie k n → AdelicBoundedContinuous k n, ContDiff ℝ (⊤ : ℕ∞) T ∧ ∀ z, ⇑(T z) = rightConvolution₆ (fun y => a y * b (z * (infPart y).val)) w
def InvariantSmoothingKernelsSmallSupport : Prop := ∀ N ∈ 𝓝 (1 : G k n), ∃ α, IsConjugationInvariantSmoothingKernel α ∧ Function.support α ⊆ N
def ConvolutionGrowthAndRapidDecay : Prop := ∀ s M (α : G k n → ℝ) F, Ker M α → HasModerateGrowthOfOrder s F → HasModerateGrowthOfOrder s (cv α F) ∧ (IsCuspidalFunction₂ F → IsRapidlyDecreasingOnBands (cv α F))
end
def St_env : Prop := ∀ φ : G k n → ℂ, IsSmoothWithLevel φ → LieLaplacian e φ = CasimirOperator₃ e φ + (2⁻¹ : ℂ) • CompactLaplacian e φ ∧ (∀ m, ∃ p, InCentre p ∧ (CasimirOperator₃ e)^[m] φ = act p φ) ∧
  (∀ X, CasimirOperator₃ e (D X φ) = D X (CasimirOperator₃ e φ) ∧ ∀ p, InCentre p → act p (D X φ) = D X (act p φ)) ∧
  ∀ y, CasimirOperator₃ e (R y φ) = R y (CasimirOperator₃ e φ) ∧ ((infPart y).val ∈ unitary (Lie k n) → LieLaplacian e (R y φ) = R y (LieLaplacian e φ))
def St_fin : Prop := (∀ d (ρ : unitary (Lie k n) →* Matrix (Fin d) (Fin d) ℂ), ∃ p ≠ 0, ∀ φ, IsSmoothWithLevel φ → HasUnitaryGroupType ρ φ → pl (CompactLaplacian e) p φ = 0) ∧
  ∀ φ : G k n → ℂ, IsKFinite φ → (∃ (d : ℕ) (ρ : unitary (Lie k n) →* Matrix (Fin d) (Fin d) ℂ), HasUnitaryGroupType ρ φ) ∧ (IsSmoothWithLevel φ → IsCentreFinite φ → ∃ p ≠ 0, pl (LieLaplacian e) p φ = 0)
variable (n) in
def St_good : Prop := ∃ u, ∀ α : G k n → ℝ, IsConjugationInvariantSmoothingKernel α → Good η (twistedNormalizedKernel u α)
variable (n) in
def ApproximateIdentityExists : Prop := ∃ β : ℕ → G k n → ℂ, (∀ i, Good η (β i)) ∧ (∀ N ∈ 𝓝 (1 : G k n), ∀ᶠ i in atTop, Function.support (β i) ⊆ N) ∧
  ∀ f, Continuous f → Tendsto (fun i => rightConvolution₆ (β i) f) atTop (𝓝 f) ∧ Tendsto (fun i => rightConvolution₆ (β i) (rightConvolution₆ (β i) f)) atTop (𝓝 f)
def ConvolutionCommutesLaplacian : Prop := ∀ β φ : G k n → ℂ, Good η β → IsSmoothWithLevel φ → LieLaplacian e (rightConvolution₆ β φ) = rightConvolution₆ β (LieLaplacian e φ) ∧ ∀ p, pl (LieLaplacian e) p (rightConvolution₆ β φ) = rightConvolution₆ β (pl (LieLaplacian e) p φ)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : G k n →* H ≃ₗᵢ[ℂ] H) (J : (G k n → ℂ) →ₗ[ℂ] H)
def SmoothVectorSpaceProperties : Prop := IsSub (IsSmoothBoundedCuspidalVector (n := n) η) ∧ ∀ φ, IsSmoothBoundedCuspidalVector η φ → IsSmoothWithLevel φ ∧ Spectrum.LL η φ ∧ (φ ≠ 0 → IsCuspForm φ ∧ J φ ≠ 0) ∧ (∀ y, IsSmoothBoundedCuspidalVector η (R y φ) ∧ J (R y φ) = U y (J φ)) ∧
  ∀ X, IsSmoothBoundedCuspidalVector η (D X φ) ∧ HasDerivAt (fun t : ℝ => U (ex (t • X)) (J φ)) (J (D X φ)) 0 ∧ (∀ ψ, IsSmoothBoundedCuspidalVector η ψ → ⟪J (D X φ), J ψ⟫_ℂ = -⟪J φ, J (D X ψ)⟫_ℂ) ∧
    ∀ W, IsSubrep U W → J φ ∈ W → J (D X φ) ∈ W
def St_rel : Prop := ∀ M, ∀ p ≠ 0, IsSub (IsKilledByLaplacianPolynomial η e M p) ∧ FiniteSpan {φ | IsKilledByLaplacianPolynomial η e M p φ} ∧ ∀ φ, IsKilledByLaplacianPolynomial η e M p φ → IsKilledByLaplacianPolynomial η e M p (LieLaplacian e φ)
def St_hc : Prop := (∀ φ, IsAutomorphicCusp η φ ↔ ∃ M, ∃ p ≠ 0, IsKilledByLaplacianPolynomial η e M p φ) ∧ ∃ A : Submodule ℂ (G k n → ℂ), IsModule η A ∧ ∀ φ, IsAutomorphicCusp η φ → φ ∈ A
def St_den : Prop := ∀ W, IsSubrep U W → ∀ ξ ∈ W, ξ ∈ closure (J '' {φ | IsAutomorphicCusp η φ ∧ J φ ∈ W})
def St_spl : Prop := ∀ N φ, IsModule η N → IsAutomorphicCusp η φ → ∃ ψ ∈ N, J (φ - ψ) ∈ (N.map J)ᗮ
def St_core : Prop := ∀ N, IsModule η N → IsSubrep U (N.map J).topologicalClosure
def St_adm : Prop := ∀ (π : Reps n η) d (ρ : unitary (Lie k n) →* Matrix (Fin d) (Fin d) ℂ), ∃ p ≠ 0, ∀ M, ∀ φ ∈ π.1.1, Lev Set.univ M φ → HasUnitaryGroupType ρ φ → IsKilledByLaplacianPolynomial η e M p φ
end GeneralLinearForms.BorelJacquet
