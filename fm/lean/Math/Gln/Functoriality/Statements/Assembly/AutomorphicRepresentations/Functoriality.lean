import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.Main
import Gln.Functoriality.Statements.GaloisRepresentations.ArtinFamilies.InductionMatching
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.HypothesisExamples
import Gln.Functoriality.Statements.Assembly.AdmissibleFields.Clauses
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.Hypotheses
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.CuspidalTheorems
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Admissibility
import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.Main
import Gln.Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
import Gln.Functoriality.Statements.Assembly.AdmissibleFields.Main
section
namespace TransferCuspidality
theorem extraG (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Extra :=
  CuspidalityAssembly.extraOf (transfers_of_admissible_theorem (AdmissibleField.theoremD hG)).1 (cuspidality_main hG) (ClosedImplications.SO.baseChange hG)
    (fun F _ _ a => (AdmissibleField.AdmissibleHypotheses.nonNormal (AdmissibleField.theoremD hG) F a).2.2.2) (ClosedImplications.AuxiliaryAutomorphy.main hG)
theorem satakeCuspidality_of_assumption (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : SatakeCuspidality.Thm := CuspidalityAssembly.satakeCuspidality_of_transfers (transfers_of_admissible_theorem (AdmissibleField.theoremD hG)).1 (transfers_of_admissible_theorem (AdmissibleField.theoremD hG)).2 (cuspidality_main hG)
theorem repG (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : R.Main :=
  R.mainOf (AutomorphicRepComparison.automorphicHypotheses_of_assumption hG) (AdmissibleField.admissibleFieldClauses_hold hG) (LocalCorrespondence.llc_of_GA1 hG) (transfers_of_admissible_theorem (AdmissibleField.theoremD hG)).1 (ClosedImplications.SO.baseChange hG) (cuspidality_main hG) (extraG hG)
theorem allG (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Main ∧ Extra ∧ R.Main := ⟨cuspidality_main hG, extraG hG, repG hG⟩
end TransferCuspidality
end
section
namespace AutomorphicRepresentation
theorem langlands : Langlands := AutomorphicRepComparison.langlands IsobaricSumTheory.a2I
theorem mainOf (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Main :=
  AutomorphicRepComparison.main_of_langlandsQuotientAllPlaces (AutomorphicRepComparison.automorphicHypotheses_of_assumption hG) WeilDeligneDictionary.gN0 (AdmissibleField.admissibleFieldClauses_hold hG) (LocalCorrespondence.llc_of_GA1 hG) IsobaricSumTheory.a2I (InducedModule.lQ4 IsobaricSumTheory.inducedModule_admissible IsobaricSumTheory.a2I)
theorem rigidOf (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : RigidityForMatch fun rec _ _ _ _ => Rep.Rec rec :=
  AutomorphicRepComparison.rigid4 (AutomorphicRepComparison.automorphicHypotheses_of_assumption hG) IsobaricSumTheory.a2I InducedModule.l2I (InducedModule.l4A IsobaricSumTheory.inducedModule_admissible)
theorem functorialityOf (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Functoriality := ⟨mainOf hG, rigidOf hG, TransferCuspidality.repG hG⟩
theorem allChecksOf (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AllChecks :=
  ⟨AutomorphicRepComparison.checks, AutomorphicRepComparison.checks2G hG, (AutomorphicRepComparison.cuspidalityCriterion_and_familyLink hG).2, AutomorphicRepComparison.relUnique, (AutomorphicRepComparison.cuspidalityCriterion_and_familyLink hG).1, WeilDeligneDictionary.main_of_supercuspidalCorrespondence (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG), ArchimedeanWeilGroup.mainRep,
    (AdmissibleField.functoriality_and_oneTemperedPlace_admissible hG).2.2.1, (AdmissibleField.functoriality_and_oneTemperedPlace_admissible hG).2.2.2.1⟩
end AutomorphicRepresentation
end
