import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Statement
import Gln.Functoriality.Statements.Assembly.AdmissibleFields.Clauses
import Gln.Functoriality.Statements.Assembly.AdmissibleFields.Main
import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.TemperednessRigidity
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
import Gln.Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleClasses.P
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealAndCMFunctoriality (cuspidalLocalParameters)
open AdmissibleField.In (isobaricFamily)
open AutomorphicRepComparison (C1' C2' C3' C4' C5' C6' RankLeSixOrSevenClause)
structure MainClauseHypotheses (𝒞 : Fld → Prop) : Prop where
  c1 : ∀ (k k' : Fld) [NumberField k] [NumberField k'] (h : k ≤ k'), 𝒞 k → 𝒞 k' → C1' h
  c6 : ∀ (k k' : Fld) [NumberField k] [NumberField k'] (h : k ≤ k'), 𝒞 k → 𝒞 k' → C6' h
  c5 : ∀ (k k' : Fld) [NumberField k] [NumberField k'] (h : k ≤ k'), 𝒞 k → 𝒞 k' → C5' h
  c2 : ∀ (k : Fld) [NumberField k], 𝒞 k → C2' k
  c3 : ∀ (k : Fld) [NumberField k], 𝒞 k → C3' k
  c4 : ∀ (k : Fld) [NumberField k], 𝒞 k → C4' k
  c67 : ∀ (k : Fld) [NumberField k], 𝒞 k → RankLeSixOrSevenClause k
  oneF : ∀ (k : Fld) [NumberField k], 𝒞 k → ∀ π : UC k, (∃ v, SymmetricPowerDeduction.Loc.IsTemperedParameter₂ ((cuspidalLocalParameters π).fin v)) → TotallyRealAndCMFunctoriality.Tempered π
  oneI : ∀ (k : Fld) [NumberField k], 𝒞 k → ∀ π : UC k, (∃ φ, ∀ e ∈ CyclicBaseChange.exI φ (TotallyRealFunctoriality.ofUnitaryCusp π), ∃ m : ℤ, 2 * e = m) → TotallyRealAndCMFunctoriality.Tempered π
  tensorIsobaric : ∀ (K : Fld) [NumberField K], 𝒞 K → ∀ X Z : AutomorphicTensorProduct.Isob K, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z →
    ∃ B, AutomorphicTensorProduct.rank B = AutomorphicTensorProduct.rank X * AutomorphicTensorProduct.rank Z ∧ AutomorphicTensorProduct.IsWeakTensorProduct₂ X Z B
  exT : ∀ (K : Fld) [NumberField K], 𝒞 K → ∀ X Z B : AutomorphicTensorProduct.Isob K, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → AutomorphicTensorProduct.IsWeakTensorProduct₂ X Z B →
    (∀ v, sup ((isobaricFamily B).fin v) = sup (tenP ((isobaricFamily X).fin v) ((isobaricFamily Z).fin v))) ∧
    (CMBaseChange.IsTemperedAlmostEverywhere₃ X ∨ CMBaseChange.IsTemperedAlmostEverywhere₃ Z → AutomorphicTensorProduct.Unit B ∧ AdmissibleField.In.IsTensorFamily₂ (isobaricFamily X) (isobaricFamily Z) (isobaricFamily B))
def Mod (Ad : ∀ (K : Type) [Field K], Prop) (𝒞 : Fld → Prop) : Prop := WeilDeligneDictionary.ForAllNumberFieldModels fun k _ K _ _ σ => Ad K → 𝒞 k
theorem classProperties_admissible (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : MainClauseHypotheses SolubleTowers.Adm :=
  have d := AdmissibleField.admissibleFieldClauses_hold hG
  have X := AdmissibleField.exactLifts hG
  ⟨d.c1, d.c6, d.c5, d.c2, d.c3, d.c4, d.c67, d.oneF, d.oneI, X.2.2.2.2.2.2.1, X.1.2⟩
theorem mod_adm : Mod (fun K _ => SolubleTowers.Admissible K) SolubleTowers.Adm := AutomorphicRepComparison.models.2.2.1
end AdmissibleClasses.P
