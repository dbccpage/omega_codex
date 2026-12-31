import Gln.Functoriality.AdmissibleClasses.SolubleCase.Basic
import Gln.Functoriality.AdmissibleClasses.MainClauses.Statement
import Gln.Functoriality.AdmissibleClasses.Statements.FieldClass
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.AutomorphicForms.ConstantTerm.Admissibility
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.Main
open NumberField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AdmissibleClasses.P
class ClassCuspidalityHypotheses [AdmissibleFieldClass] : Prop where
  md : Mod AdmissibleFieldClass.IsAdmissible₃ AdmissibleFieldClass.A
  cl : AutomorphicRepComparison.AutomorphicHypotheses → AutomorphicRepComparison.MonodromyZeroOnModel → MainClauseHypotheses AdmissibleFieldClass.A → AutomorphicRepComparison.AllR fun rec => AutomorphicRepresentation.Par.Clauses AdmissibleFieldClass.IsAdmissible₃ rec (AutomorphicRepresentation.Formal rec)
  admissiblePrimeCyclic : TransferCuspidality.Ext fun F K _ _ _ _ _ => IsGalois F K → (Module.finrank F K).Prime → AdmissibleFieldClass.IsAdmissible₃ F → AdmissibleFieldClass.IsAdmissible₃ K
  admissibleCompositum : TransferCuspidality.Ext fun F K _ _ _ _ _ => AdmissibleFieldClass.IsAdmissible₃ K → ∀ (M : Type) [Field M] [NumberField M] [Algebra F M] (i j : K →ₐ[F] M),
    i.fieldRange ⊔ j.fieldRange = ⊤ → AdmissibleFieldClass.IsAdmissible₃ M
  inf : ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X Z A : AutomorphicTensorProduct.Isob k), AdmissibleFieldClass.A k → AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → AutomorphicTensorProduct.Unit A →
    AutomorphicTensorProduct.IsWeakTensorProduct₂ X Z A → ∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ = (BaseChangeAndInduction.isobaricInfinitesimalCharacter X φ).bind fun p => (BaseChangeAndInduction.isobaricInfinitesimalCharacter Z φ).map (p + ·)
variable [AdmissibleFieldClass]
def SO.BaseChange : Prop := ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K'], SO.Admissible K →
  CyclicBaseChange.CyclicBaseChangeConclusions K K'
abbrev DihedralCuspidalityModels.ModelClassClauseHypotheses : Prop := AdmissibleClasses.P.MainClauseHypotheses AdmissibleFieldClass.A
def CuspidalityCriteria₃.R.Main : Prop := AutomorphicRepresentation.Par.CuspidalityCriteriaOverClass AdmissibleFieldClass.IsAdmissible₃
variable [ClassCuspidalityHypotheses]
theorem DihedralCuspidalityModels.models : (∀ (K : Type) [Field K] [NumberField K], ∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k), Nonempty (k ≃+* K)) ∧
    (∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], ∃ (f k : CharactersWithLocalConditions.Fld) (_ : NumberField f)
      (_ : NumberField k) (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K), ∀ a : f, σ (AutomorphicRepresentationsGL.incl h a) = algebraMap F K (s a)) ∧
    (WeilDeligneDictionary.ForAllNumberFieldModels fun k _ K _ _ σ => SO.Admissible K → SO.Adm k) ∧ True :=
  ⟨_root_.AutomorphicRepComparison.models.1, _root_.AutomorphicRepComparison.models.2.1, ClassCuspidalityHypotheses.md, trivial⟩
theorem DihedralCuspidalityModels.clauses0 (k : _root_.AutomorphicRepComparison.AutomorphicHypotheses) (g : _root_.AutomorphicRepComparison.MonodromyZeroOnModel) (d : DihedralCuspidalityModels.ModelClassClauseHypotheses) :
    _root_.AutomorphicRepComparison.AllR fun rec => True ∧ AutomorphicRepresentation.Par.Clauses AdmissibleFieldClass.IsAdmissible₃ rec (_root_.AutomorphicRepresentation.Formal rec) :=
  fun a ε rec h => ⟨trivial, ClassCuspidalityHypotheses.cl k g d a ε rec h⟩
theorem CuspidalityCriteria₃.admissible_of_prime_galois : _root_.TransferCuspidality.Ext fun F K _ _ _ _ _ => IsGalois F K → (Module.finrank F K).Prime → SO.Admissible F → SO.Admissible K := ClassCuspidalityHypotheses.admissiblePrimeCyclic
theorem CuspidalityCriteria₃.admissible_compositum : _root_.TransferCuspidality.Ext fun F K _ _ _ _ _ => SO.Admissible K → ∀ (M : Type) [Field M] [NumberField M] [Algebra F M] (i j : K →ₐ[F] M),
    i.fieldRange ⊔ j.fieldRange = ⊤ → SO.Admissible M := ClassCuspidalityHypotheses.admissibleCompositum
end AdmissibleClasses.P
