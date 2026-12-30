import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.InducedParameters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.WhittakerExponentBound
open GeneralLinearForms.DeepCharacters GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def T1F (k : Type) [Field k] [NumberField k] : Prop := ∀ [AdeleTopologyProperties k] (v : Pl k) (f : Form k) (δ : ℝ) α, Bdd f δ → Ray v f α → ht v α ≤ δ
def SolubleInductionHypothesis₂ (k : Type) [Field k] [NumberField k] : Prop := Reach k ∧ ∀ (L : Type) [Field L] [NumberField L] [Algebra k L], Module.finrank k L = 1 → T1F L

def St_sol : Prop := ∀ 𝒯 : ∀ (k : Type) [Field k] [NumberField k], Prop,
  (∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K], Module.finrank k K = 1 ∨ (Module.finrank k K).Prime → 𝒯 k → 𝒯 K) →
  ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K], Group.IsSolvable Gal(K/k) → 𝒯 k → 𝒯 K
def DegreeOneExtensionIsGalois : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L], Module.finrank K L = 1 → IsGalois K L
def St_deg1 : Prop := ∀ (k K L : Type) [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L] [IsGalois k K], Module.finrank K L = 1 →
  ∃ _ : Algebra k L, IsGalois k L ∧ Module.finrank k L = Module.finrank k K
def ReachPrimeDegreeExtension : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K], Module.finrank k K = 1 ∨ (Module.finrank k K).Prime → Reach k → Reach K
def CMFieldGaloisOverTotallyReal : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K], ∃ (k : Type) (_ : Field k) (_ : NumberField k) (_ : IsTotallyReal k) (_ : Algebra k K), IsGalois k K ∧ Module.finrank k K = 2

end GeneralLinearForms.WhittakerExponentBound
