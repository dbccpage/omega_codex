import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.LocalRankinSelberg
import Gln.AutomorphicForms.GeneralLinear.WhittakerRays.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker

def TotallyRealArchimedeanIdentification : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k], ∃ A : UniformInfinitePlaces k ℝ (k →+* ℂ), ∀ (n : ℕ) (τ : k →+* ℂ),
  (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ ∧ ∀ e : (InfinitePlace.mk τ).Completion ≃+* ℝ, (jA A τ : GL (Fin n) ℝ →* G k n) = infinitePlaceEmbedding _ e
def TotallyComplexArchimedeanIdentification : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyComplex k], ∃ A : UniformInfinitePlaces k ℂ (InfinitePlace k), ∀ (n : ℕ) (w : InfinitePlace k)
  (e : w.Completion ≃+* ℂ), Continuous e → (∀ x : k, e (algebraMap k _ x) = w.embedding x) → (jA A w : GL (Fin n) ℂ →* G k n) = infinitePlaceEmbedding w e

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}
def WhittakerFactorsAtInfinity (A : UniformInfinitePlaces k 𝕜 ι) (c : ℤ) (v : G k n → ℂ) (κ : G k n → ℂ) (W : ι → GL (Fin n) 𝕜 → ℂ) : Prop := (∃ y, glInfiniteComponent y = 1 ∧ κ y ≠ 0) ∧
  ∀ y x, glInfiniteComponent y = 1 → co (c : k) 0 v (y * jE x) = κ y * ∏ i, W i (A.gI i x)
end

def RankinSelbergForFactoredVectors : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜), IsSelfDualMeasure μ →
  ∀ (d c : Form k) (h : c.n ≤ d.n) (ν : Measure (GL (Fin c.n) 𝕜)) (S : Finset (Pl k)) (a b : Sys k) (v : AdelicBoundedContinuous k d.n) (v' : AdelicBoundedContinuous k c.n) κ κ' W W' (Φ : ι → (Fin c.n → 𝕜) → ℂ), NuK ν → IsUnramifiedCharacterOff (1 : k) S →
  InCuspidalClass d v → InCuspidalClass c v' → (∀ u ∉ S, Sat u v (a u)) → (∀ u ∉ S, Sat u v' (b u)) → IsSmoothVector₃ v → IsSmoothVector₃ v' → WhittakerFactorsAtInfinity A 1 v κ W → WhittakerFactorsAtInfinity A (-1) v' κ' W' → (∀ i, IsWhittakerTypeWithGauges 1 (W i) ∧ IsWhittakerTypeWithGauges (-1) (W' i)) →
  (∀ i, (c.n < d.n ∧ Φ i = fun _ => 1) ∨ (c.n = d.n ∧ ContDiff ℝ ∞ (Φ i) ∧ HasCompactSupport (Φ i) ∧ Φ i 0 = 0)) →
  ∃ (H : ℂ → ℂ) (u σ : ℝ), DifferentiableOn ℂ H {s | 0 < s.re} ∧ ∀ Λ, IsEuler S (fun w => eulerFactorPolynomial (ten (a w) (b w))) Λ → ∀ s : ℂ, σ < s.re →
    (∀ i, INi μ ν fun x => archZetaIntegrand h (W i) (W' i) s x * Φ i (ArchimedeanWhittaker.lastRow₃ x)) ∧ (∏ i, zetaWithLastRowTest μ ν h (W i) (W' i) (Φ i) s ≠ 0 → H s = (∏ i, zetaWithLastRowTest μ ν h (W i) (W' i) (Φ i) s) * ((s - 1 - u * I) * Λ s))
def ModelWhittakerSquareIntegrability : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜), IsSelfDualMeasure μ →
  ∀ (f : Form k) (ν : Measure (GL (Fin f.n) 𝕜)) M (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (L : ι → List CharacterEntry) (c : ℤ), NuK ν → IsClosedInvariantFormSpace f M 𝒰 → (c = 1 ∨ c = -1) → HasPrincipalSeriesWhittakerModel μ A c L 𝒰 →
  ∀ i, ∀ φ ∈ NormalisedPrincipalSeries (L i), IsWeightedSquareIntegrable μ ν (Wf μ (c : 𝕜) (L i) φ) ∧ IsWeightedSquareIntegrable μ ν fun g => Wf μ (c : 𝕜) (L i) φ (wl f.n * transposeInverse₃ g)

structure ComplexPlaceParameterProperties {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {ι : Type} [Fintype ι] (A : UniformInfinitePlaces k ℂ ι) (μ : Measure ℂ) (Φ : Form k → ι → Multiset CharacterEntry) : Prop where
  same : ∀ f g, Same f g → Φ f = Φ g
  card : ∀ f w, Eigen f → (Φ f w).card = f.n
  ht : ∀ f w, ∀ x ∈ Φ f w, |x.2.re| < 1 / 2
  unl : ∀ f w, ∀ x ∈ Φ f w, ∀ y ∈ Φ f w, ¬ IsLinkedBelow ℂ x y
  mir : ∀ f w, (Φ f w).map (fun x => (x.1, -conj x.2)) = Φ f w
  dual : ∀ f g w, (∀ᶠ v in cofinite, ∃ a, Sat v f.φ a ∧ Sat v g.φ (a.map (·⁻¹))) → Φ g w = (Φ f w).map fun x => -x
  det : ∀ f g w, (∀ᶠ v in cofinite, ∃ a, Sat v f.φ a ∧ Sat v g.φ {a.prod}) → Φ g w = {(Φ f w).sum}
  tw : ∀ (f g χ : Form k) w, χ.n = 1 → (∀ᶠ v in cofinite, ∃ a e, Sat v f.φ a ∧ Sat v χ.φ {e} ∧ Sat v g.φ (a.map (· * e))) → Φ g w = tR (Φ f w) (Φ χ w)
  mdl : ∀ (f : Form k) (L : ι → List CharacterEntry), Eigen f → (∀ w, (L w : Multiset CharacterEntry) = Φ f w) → IsArchimedeanParameterList μ A f L ∧
    ∀ (c : ℤ) M (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)), c = 1 ∨ c = -1 → IsClosedInvariantFormSpace f M 𝒰 → 𝒰 ≠ ⊥ → HasPrincipalSeriesWhittakerModel μ A c L 𝒰
def ComplexPlaceParametersExist : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k ℂ ι) (μ : Measure ℂ), IsSelfDualMeasure μ → ∃ Φ, ComplexPlaceParameterProperties A μ Φ
def RankinSelbergOrderOfVanishing : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k ℂ ι) (μ : Measure ℂ) Φ, IsSelfDualMeasure μ → ComplexPlaceParameterProperties A μ Φ →
  ∀ (c d : Form k) (S : Finset (Pl k)) a b (H : ℂ → ℂ) (u : ℝ) (s₁ : ℂ), IsUnramifiedCharacterOff (1 : k) S → Par c S a → Par d S b → DifferentiableOn ℂ H {s | 0 < s.re} →
  IsEuler S (fun w => eulerFactorPolynomial (ten (a w) (b w))) (fun s => H s / (s - 1 - u * I)) → 1 / 2 ≤ s₁.re → s₁.re < 1 →
  ((∑ w, (tR (Φ c w) (Φ d w)).count (0, -s₁) : ℕ) : ℕ∞) ≤ analyticOrderAt H s₁

end GeneralLinearForms.ArchimedeanParameters
