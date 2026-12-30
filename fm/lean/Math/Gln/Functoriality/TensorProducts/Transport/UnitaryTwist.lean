import Gln.Functoriality.TensorProducts.Statements.AssemblyDefs
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Statement
import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
import Gln.Functoriality.Statements.ArchimedeanParameters.CuspFormStatement
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Traces
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnitaryTwists
import Gln.Functoriality.SmallRank.Assembly.MainTheorems.ConditionalDeclarations
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open CharactersWithLocalConditions (Fld)
open AutomorphicRepComparison (famC)
namespace TwistTransport
variable {k : Fld} [NumberField k]
theorem shiftFamily_eq (x : ℝ) (φ : TotallyRealAndCMFunctoriality.Fam k) : shF x φ = AutomorphicRepComparison.J.shFam x φ := rfl
theorem tensorFamily_shiftFamily (φ φ' : TotallyRealAndCMFunctoriality.Fam k) (x x' : ℝ) : tensorFamily₄ (shF x φ) (shF x' φ') = shF (x + x') (tensorFamily₄ φ φ') :=
  AutomorphicRepComparison.J.fam_ext (fun v => AutomorphicRepComparison.J.tenP_shift₂ x x' _ _) (fun w => AutomorphicRepComparison.J.tenP_shift₂ (l := WeilDeligneTheory.locR) x x' _ _)
    fun w => AutomorphicRepComparison.J.tenC_shCo_shCo x x' _ _
theorem exp_ex (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) {n : ℕ} (π : Cusp k (Fin n)) (hn : 0 < n) :
    ∃ (x : ℝ) (π₀ : Cusp k (Fin n)), π₀.Unitary ∧ famC π = shF x (famC π₀) := by
  obtain ⟨x, u, hu, rfl⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.exists_unitary_twAbs π hn
  exact ⟨x, u, hu, AutomorphicRepComparison.J.famC_twAbs (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG) WeilDeligneDictionary.gDim u x⟩
end TwistTransport
end FontaineMazurTheory
