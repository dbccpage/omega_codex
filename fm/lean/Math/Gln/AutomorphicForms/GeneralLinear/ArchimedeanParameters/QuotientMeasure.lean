import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.IwasawaDecomposition
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.HaarMeasureAtInfinity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker

section
variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}
def gP (A : UniformInfinitePlaces k 𝕜 ι) (x : GL (Fin n) (EE k)) : ι → GL (Fin n) 𝕜 := fun i => A.gI i x
def gQ (A : UniformInfinitePlaces k 𝕜 ι) : (ι → GL (Fin n) 𝕜) → GL (Fin n) (EE k) := Function.invFun (gP A)
def tk (p : GL (Fin n) 𝕜 × (Fin n → 𝕜)) : GL (Fin n) 𝕜 := gm (of.symm (diagonal p.2)) * p.1
def dl (p : GL (Fin n) 𝕜 × (Fin n → 𝕜)) : ℝ≥0∞ := ENNReal.ofReal (∏ j : Fin n, md (p.2 j) ^ (2 * (j.val : ℝ) - n))
end

def ArchimedeanGLProductIdentification : Prop := ∀ (k : Type) [Field k] [NumberField k] (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ),
  Function.Bijective (gP A : GL (Fin n) (EE k) → ι → GL (Fin n) 𝕜) ∧ Continuous (gP A : GL (Fin n) (EE k) → ι → GL (Fin n) 𝕜) ∧ Continuous (gQ A : (ι → GL (Fin n) 𝕜) → GL (Fin n) (EE k)) ∧
  ∀ x : GL (Fin n) (EE k), Uni x ↔ ∀ i, Uni (A.gI i x)
def St_mU : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (M : (Ad k)ˣ), IsModulus₂ Set.univ M → ∃ lam ni : Measure (GL (Fin m) (EE k)), lam.IsHaarMeasure ∧ SFinite ni ∧
  (∀ᵐ u ∂ni, Uni u) ∧ (∀ z, Uni z → ni.map (z * ·) = ni) ∧ ∀ (F : G k m → ℝ≥0∞) (θ : GL (Fin m) (EE k) → ℝ≥0∞) (c : ℝ≥0∞), Measurable F → Measurable θ → IsInvariantUnipotentTrivialColumns 0 F →
  (∀ g, F g ≠ 0 → ∃ (y : G k m) (x : GL (Fin m) (EE k)) (σ : G k m), Uni y ∧ Near Set.univ 0 M σ ∧ g = y * jE x * σ) → (∀ (x : GL (Fin m) (EE k)) (σ : G k m), Near Set.univ 0 M σ → F (jE x * σ) = F (jE x)) →
  (∀ x, ∫⁻ u, θ (u * x) ∂ni = c) → c * ∫⁻ g, F g ∂qm k m 0 = ∫⁻ x, F (jE x) * θ x ∂lam
def UnipotentInvariantMeasureIsProduct : Prop := ∀ (k : Type) [Field k] [NumberField k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜), μ.IsAddHaarMeasure →
  ∀ (m : ℕ) (ni : Measure (GL (Fin m) (EE k))), SFinite ni → (∀ᵐ u ∂ni, Uni u) → (∀ z, Uni z → ni.map (z * ·) = ni) →
  ∃ c₁ : ℝ≥0∞, ni.map (gP A) = c₁ • (Measure.pi fun _ : ι => Measure.pi fun _ : {p : Fin m × Fin m // p.1 < p.2} => μ).map fun u i => nN (u i)
def ArchimedeanGLHaarIsProduct : Prop := ∀ (k : Type) [Field k] [NumberField k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜), μ.IsAddHaarMeasure →
  ∀ (m : ℕ) (lam : Measure (GL (Fin m) (EE k))), lam.IsHaarMeasure → ∃ c₂ : ℝ, 0 < c₂ ∧ lam.map (gP A) = ENNReal.ofReal c₂ • Measure.pi fun _ : ι => ArchimedeanRankinSelberg.mG μ m
def ExistsUnipotentNormalisedWeight : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ m : ℕ, ∃ θ : GL (Fin m) 𝕜 → ℝ≥0∞, Measurable θ ∧ (∀ g, θ g ≠ 0) ∧
  ∀ g, ∫⁻ u, θ (nN u * g) ∂(Measure.pi fun _ : {p : Fin m × Fin m // p.1 < p.2} => μ) = 1
def ProductIwasawaIntegration : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (m : ℕ) (ν : Measure (GL (Fin m) 𝕜)), NuK ν → ∃ c₃ : ℝ, 0 < c₃ ∧
  ∀ (θ : GL (Fin m) 𝕜 → ℝ≥0∞) (Φ : (ι → GL (Fin m) 𝕜) → ℝ≥0∞), Measurable θ → (∀ g, ∫⁻ u, θ (nN u * g) ∂(Measure.pi fun _ : {p : Fin m × Fin m // p.1 < p.2} => μ) = 1) → Measurable Φ →
  (∀ u v, (∀ i, Uni (u i)) → Φ (u * v) = Φ v) → ∫⁻ v, Φ v * ∏ i, θ (v i) ∂(Measure.pi fun _ : ι => ArchimedeanRankinSelberg.mG μ m) =
    ENNReal.ofReal c₃ * ∫⁻ p : ι → GL (Fin m) 𝕜 × (Fin m → 𝕜), Φ (fun i => tk (p i)) * ∏ i, dl (p i) ∂(Measure.pi fun _ : ι => ν.prod (Measure.pi fun _ => μ))
def ExistsPositiveIntegralTestFunction : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜), μ.IsAddHaarMeasure →
  ∀ (m : ℕ) (ν : Measure (GL (Fin m) 𝕜)) (M : (Ad k)ˣ), NuK ν → IsModulus₂ Set.univ M → ∃ F : G k m → ℝ≥0∞, Measurable F ∧ IsInvariantUnipotentTrivialColumns 0 F ∧
  (∀ g, F g ≠ 0 → ∃ (y : G k m) (x : GL (Fin m) (EE k)) (σ : G k m), Uni y ∧ Near Set.univ 0 M σ ∧ g = y * jE x * σ) ∧ (∀ (x : GL (Fin m) (EE k)) (σ : G k m), Near Set.univ 0 M σ → F (jE x * σ) = F (jE x)) ∧
  0 < ∫⁻ g, F g ∂qm k m 0 ∧ ∫⁻ g, F g ∂qm k m 0 < ⊤ ∧ (∀ᶠ x in 𝓝 (1 : GL (Fin m) (EE k)), F (jE x) ≠ 0) ∧
  ∫⁻ p : ι → GL (Fin m) 𝕜 × (Fin m → 𝕜), F (jE (gQ A fun i => tk (p i))) * ∏ i, dl (p i) ∂(Measure.pi fun _ : ι => ν.prod (Measure.pi fun _ => μ)) < ⊤

end GeneralLinearForms.ArchimedeanParameters
