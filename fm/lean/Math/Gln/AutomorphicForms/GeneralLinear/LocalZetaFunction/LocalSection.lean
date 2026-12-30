import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.AutomorphicModels

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.EisensteinSums

def LocalSectionMemInduced : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (i R : ℕ) (t : v.adicCompletion k) (ξ : ℕ → (v.adicCompletion k)ˣ →* ℂ) (β : List ℂ) F, β.length = i → Ind (chX v ξ β) F → Ind (chX v ξ (β ++ [(((q v) ^ (R : ℝ) : ℝ) : ℂ)])) (sectionMulLastRowEntry v i F R t (ξ i))
def LocalSectionHasLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (i : ℕ) (z : ℂ) (t t₁ : v.adicCompletion k) (ξn : (v.adicCompletion k)ˣ →* ℂ) F, t ≠ 0 → ‖t‖ < 1 → t₁ ≠ 0 → HasLevelAlong v (MonoidHom.id _) t₁ F → (∀ κ ∈ PrincipalCongruenceSubgroup₉ v 1 t, ξn (GeneralLinearGroup.det κ) = 1) → ∃ t' : v.adicCompletion k, t' ≠ 0 ∧ HasLevelAlong v (MonoidHom.id _) t' (sectionMulLastRowEntry v i F z t ξn)

end GeneralLinearForms.LocalZetaFunction
