import Gln.AutomorphicForms.GeneralLinear.StandardLFunctions.Continuation
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.GodementJacquetLevelOne
import Gln.AutomorphicForms.GeneralLinear.Background.TransferHypotheses
import Gln.AutomorphicForms.GeneralLinear.PrimePowerMeans.HeckeLinearity
import Gln.AutomorphicForms.GeneralLinear.SaturatedPlaceSets.Statement
import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TrivialCharacters
import Gln.AutomorphicForms.GeneralLinear.NormTwist.Statement
import Gln.AutomorphicForms.GeneralLinear.PrimePowerMeans.Means
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.UnitaryWeakLifts
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.SelfDualMeasures
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CongruenceSubgroups
import Gln.AutomorphicForms.GeneralLinear.SphericalZetaIntegral.ZetaIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate SchwartzMap

noncomputable section
namespace GeneralLinearForms.FunctionalEquationLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

def ExistsClosedSpaceOfFormsOfLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (f : Form k) (S : Finset (Pl k)) (a : Sys k), Par f S a → ∃ (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)), ∃ φ ∈ 𝒰, IsModulus₂ S M ∧ IsClosedInvariantFormSpace f M 𝒰 ∧
  (∀ v ∈ 𝒰, ∀ u ∉ S, Sat u v (a u)) ∧ φ ≠ 0 ∧ ∀ u ∈ S, ‖pv u M.val‖ < 1 ∧ IsSimpleVector u M φ
def ZetaIntegralEvaluationAnyLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) S M (g : Sys k) (φ : G k n → ℂ) (b : (Fin (n * n) → EE k) → ℂ) (s w L : ℂ), 0 < n → MatrixZetaIntegrals.Vec S M g φ → (∀ u ∈ S, ‖pv u M.val‖ < 1) →
  Continuous b → RDe b → (n : ℝ) * n + 2 < s.re → w = s + (n - 1) / 2 → LR S g 1 s L →
  ∫ y in AvV S n M, AdelicProductTestFunction S (fun _ _ => 1) b (MatrixZetaIntegrals.vec y.val) * SpinorDefinitions.TranslatedInnerProduct φ φ y * exp (w * lnd y) ∂Measure.haar = L * A0 M b φ w
def DualZetaIntegralEvaluationAnyLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) S M (g : Sys k) (φ : G k n → ℂ) (d : (Ad k)ˣ) (r : Pl k → ℂ), 0 < n → MatrixZetaIntegrals.Vec S M g φ →
  (∀ u ∈ S, ‖pv u M.val‖ < 1 ∧ pv u d.val = 1) → pinf d.val = 1 → ∃ c : ℂ, ∀ (b : (Fin (n * n) → EE k) → ℂ) (s w L : ℂ), Continuous b → RDe b → (n : ℝ) * n + 2 < s.re → w = s + (n - 1) / 2 → LR S (iv g) 1 s L →
  ∫ y : G k n, AdelicProductTestFunction S (fun u x => r u * IK u (pv u M.val) x) b (fun i => (d⁻¹).val * MatrixZetaIntegrals.vec y.valᵀ i) * conj (SpinorDefinitions.TranslatedInnerProduct φ φ y) * exp (w * lnd y) ∂Measure.haar = c * exp (n * ln d * s) * B0 ∅ M μ b φ w * L
def pe {k : Type} [Field k] [NumberField k] (S : Finset (Pl k)) (P : Pl k → ℂ[X]) (s : ℂ) : ℂ := ∏ u ∈ S, (P u).eval (qs u s)
def PoissonSummationAnyLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (μ : Measure ℝ) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)), IsSelfDualMeasure μ → ∃ B : ℝ, ∀ (f : Form k) (S : Finset (Pl k)) M (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (a : Sys k) (μ' : ∀ u : Pl k, Measure (u.adicCompletion k)) (c : Pl k → ℤ → ℂ) (P Q : Pl k → ℂ[X]),
  ∀ φ ∈ 𝒰, IsModulus₂ S M → IsClosedInvariantFormSpace f M 𝒰 → (∀ v ∈ 𝒰, ∀ u ∉ S, Sat u v (a u)) → φ ≠ 0 → (∀ u, (μ' u).IsAddHaarMeasure) → (∀ u ∈ S, ‖pv u M.val‖ < 1 ∧ IsSimpleVector u M φ ∧ HasScalarZetaCoefficients u (μ' u) f (c u) ∧ Rep u f.n (c u) (P u) (Q u)) →
  ∃ (c₁ : ℂ) (b σ : ℝ), |b| ≤ B * f.n ∧ ∀ Ψ : (k →+* ℂ) → 𝓢(Mx f.n ℝ, ℂ), (∀ i, Cpt (Ψ i)) → (∀ i y, (of y).det = 0 → MatrixFourierTransform₂ μ (Ψ i) y = 0) → ∃ J : ℂ → ℂ, IsEntireBoundedInStrips J ∧ ∀ s : ℂ, σ < s.re → ∀ L L' : ℂ, LR S a 1 s L → LR S (iv a) 1 s L' →
    pe S Q s * J s = pe S P s * L * ArchimedeanZetaIntegral₃ μ (fun i => Ψ i) (fun x => ip (fun g => φ (g * pj A x)) φ) s ∧ J (1 - s) = c₁ * exp (b * s) * L' * ArchimedeanZetaIntegral₃ μ (fun i => MatrixFourierTransform₂ μ (Ψ i)) (fun x => ip (fun g => φ (g * (pj A x)⁻¹)) φ) s
def StandardFunctionalEquationIdentity (H : ℂ → ℂ) (u : ℝ) (m : ℕ) (P Q E E' : ℂ → ℂ) (c : ℂ) (b : ℝ) : Prop := ∀ s, P s * H s * E' s * (u * I - s) ^ m = c * exp (b * (1 - s)) * Q s * conj (H (conj (1 - s))) * E s * (s - 1 - u * I) ^ m
def StandardFunctionalEquationAnyLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (μ : Measure ℝ) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)), IsSelfDualMeasure μ → ∃ B : ℝ, ∀ (f : Form k) S a L (μ' : ∀ u : Pl k, Measure (u.adicCompletion k)) (c : Pl k → ℤ → ℂ) (P Q : Pl k → ℂ[X]) H u m,
  Par f S a → IsArchimedeanParameterList μ A f L → (∀ u, (μ' u).IsAddHaarMeasure) → (∀ u ∈ S, HasScalarZetaCoefficients u (μ' u) f (c u) ∧ Rep u f.n (c u) (P u) (Q u) ∧ P u ≠ 0) → Differentiable ℂ H → PairGroupings.IsZeroFreePairContinuation S a one H u m →
  ConverseTheoremPreliminaries.IsEntireFiniteOrderInStrips H ∧ ∃ (c₁ : ℂ) (b : ℝ), |b| ≤ B * f.n ∧ StandardFunctionalEquationIdentity H u m (pe S P) (pe S Q) (fun s => ∏ i, GaussianGammaProductLeft ℝ (L i) s) (fun s => ∏ i, GaussianGammaProductRight ℝ (L i) s) c₁ b
def St_gam : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (μ : Measure ℝ) (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (f : Form k) S a L, IsSelfDualMeasure μ → Par f S a → IsArchimedeanParameterList μ A f L →
  ∃ κ β : ℝ, 0 < κ ∧ ∀ s : ℂ, s.re = 1 / 2 → ‖∏ i, GaussianGammaProductRight ℝ (L i) s‖ = κ * Real.exp (β * s.im) * ‖∏ i, GaussianGammaProductLeft ℝ (L i) s‖
def St_rec : Prop := ∀ (L : Multiset CharacterEntry) (s : ℂ), GaussianGammaProductRight ℝ L (s + 2) * GaussianGammaProductLeft ℝ L s = (L.map fun x => -((s + x.2) * (s + x.2 + 1)) / (2 * Real.pi) ^ 2).prod * GaussianGammaProductRight ℝ L s * GaussianGammaProductLeft ℝ L (s + 2)

end GeneralLinearForms.FunctionalEquationLevel
