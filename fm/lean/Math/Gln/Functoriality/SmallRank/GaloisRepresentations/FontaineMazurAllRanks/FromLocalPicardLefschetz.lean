import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.OddPrimes
import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.ReductionsAtOnePrime
import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.HessianAtNode
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.BrauerNesbitt
section

namespace DworkFamily
open DworkFamily.F

theorem fontaineMazur_odd_of_node_morse (hq : DworkPicardLefschetz.DoublePointCohomologyOdd) (hqu : DworkPicardLefschetz.DoublePointInertiaTrivialOdd) (hmu : DworkPicardLefschetz.DworkEquivariantMorseCharts) : FontaineMazurOddRankAtLeastThree :=
  have ⟨sw, dC, dT, dF, q, tw, s0⟩ := FontaineMazurAllRanksInputs.stageEIn
  DworkFamily.FontaineMazurAllRanks.fontaineMazur_odd_of_familyUnipotentOdd (DworkPicardLefschetz.familyUnipotentOdd_of_local hq hqu DworkPicardLefschetz.dworkMorseCharts_holds hmu) (DworkFamily.DworkMonodromyAllRanks.goursat_structure_any_rank DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank)
    (DworkFamily.ResidualMatchingAllRanks.DworkCurveStepFamily.dwork_curve_step_odd_of_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds) sw dC dT dF q tw s0

theorem fontaineMazur_all_of_node_morse_disc (hq : DworkPicardLefschetz.DoublePointCohomologyOdd) (hqu : DworkPicardLefschetz.DoublePointInertiaTrivialOdd) (hmu : DworkPicardLefschetz.DworkEquivariantMorseCharts) (disc : DiscHyp) : FontaineMazurRankAtLeastThree :=
  have ⟨sw, dC, dT, dF, q, tw, s0⟩ := FontaineMazurAllRanksInputs.stageEIn
  DworkFamily.FontaineMazurAllRanks.fontaineMazur_all_of_familyUnipotentOdd (DworkPicardLefschetz.familyUnipotentOdd_of_local hq hqu DworkPicardLefschetz.dworkMorseCharts_holds hmu) (DworkFamily.DworkMonodromyAllRanks.goursat_structure_any_rank DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank)
    (DworkFamily.ResidualMatchingAllRanks.DworkCurveStepFamily.dwork_curve_step_of_chebotarev_disc (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank disc) sw dC dT dF q tw s0

theorem fontaineMazur_odd_of_node_morse_charZero (hq : DworkPicardLefschetz.DoublePointCohomologyOdd) (hqu : DworkPicardLefschetz.DoublePointInertiaCharZeroOdd) (hmu : DworkPicardLefschetz.DworkEquivariantMorseCharts) : FontaineMazurOddRankAtLeastThree :=
  have ⟨sw, dC, dT, dF, q, tw, s0⟩ := FontaineMazurAllRanksInputs.stageEIn
  DworkFamily.FontaineMazurAllRanks.fontaineMazur_odd_of_familyUnipotentOdd (DworkPicardLefschetz.of_local_char0 hq hqu DworkPicardLefschetz.dworkMorseCharts_holds hmu) (DworkFamily.DworkMonodromyAllRanks.goursat_structure_any_rank DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank)
    (DworkFamily.ResidualMatchingAllRanks.DworkCurveStepFamily.dwork_curve_step_odd_of_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds) sw dC dT dF q tw s0

theorem fontaineMazur_all_of_node_morse_charZero_disc (hq : DworkPicardLefschetz.DoublePointCohomologyOdd) (hqu : DworkPicardLefschetz.DoublePointInertiaCharZeroOdd) (hmu : DworkPicardLefschetz.DworkEquivariantMorseCharts) (disc : DiscHyp) : FontaineMazurRankAtLeastThree :=
  have ⟨sw, dC, dT, dF, q, tw, s0⟩ := FontaineMazurAllRanksInputs.stageEIn
  DworkFamily.FontaineMazurAllRanks.fontaineMazur_all_of_familyUnipotentOdd (DworkPicardLefschetz.of_local_char0 hq hqu DworkPicardLefschetz.dworkMorseCharts_holds hmu) (DworkFamily.DworkMonodromyAllRanks.goursat_structure_any_rank DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank)
    (DworkFamily.ResidualMatchingAllRanks.DworkCurveStepFamily.dwork_curve_step_of_chebotarev_disc (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank disc) sw dC dT dF q tw s0

theorem fontaineMazur_odd_of_doublePoint (hq : DworkPicardLefschetz.DoublePointCohomologyOdd) (hqu : DworkPicardLefschetz.DoublePointInertiaCharZeroOdd) : FontaineMazurOddRankAtLeastThree :=
  have ⟨sw, dC, dT, dF, q, tw, s0⟩ := FontaineMazurAllRanksInputs.stageEIn
  DworkFamily.FontaineMazurAllRanks.fontaineMazur_odd_of_familyUnipotentOdd (DworkPicardLefschetz.familyUnipotentOdd_of_doublePoint_charZero hq hqu) (DworkFamily.DworkMonodromyAllRanks.goursat_structure_any_rank DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank)
    (DworkFamily.ResidualMatchingAllRanks.DworkCurveStepFamily.dwork_curve_step_odd_of_chebotarev (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds) sw dC dT dF q tw s0

theorem fontaineMazur_all_of_doublePoint_disc (hq : DworkPicardLefschetz.DoublePointCohomologyOdd) (hqu : DworkPicardLefschetz.DoublePointInertiaCharZeroOdd) (disc : DiscHyp) : FontaineMazurRankAtLeastThree :=
  have ⟨sw, dC, dT, dF, q, tw, s0⟩ := FontaineMazurAllRanksInputs.stageEIn
  DworkFamily.FontaineMazurAllRanks.fontaineMazur_all_of_familyUnipotentOdd (DworkPicardLefschetz.familyUnipotentOdd_of_doublePoint_charZero hq hqu) (DworkFamily.DworkMonodromyAllRanks.goursat_structure_any_rank DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank)
    (DworkFamily.ResidualMatchingAllRanks.DworkCurveStepFamily.dwork_curve_step_of_chebotarev_disc (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds DworkFamily.DeterminantClassAllRanks.geometric_detClass_trivial_any_rank disc) sw dC dT dF q tw s0

end DworkFamily

end
section

namespace DworkFamily.FontaineMazurCoprimeCase
open DworkFamily.F

theorem fontaineMazurOddNonDvd_pieces (hq : DworkPicardLefschetz.DoublePointCohomologyOdd) (hqu : DworkPicardLefschetz.DoublePointInertiaCharZeroOdd) (top : FontaineMazurOddNonDvdAssembly) (ci : DworkMonodromyCaseOneSmallPrime)
    (bq : DworkMonodromyCaseOneSmallPrime → DworkBigImageSmallPrime) (specialLinearLargeFieldBound_holds : SpecialLinearLargeFieldBound) (auxiliary_condition : DworkBigImageSmallPrime → SpecialLinearLargeFieldBound → DworkBigImageGoursatNonDvd) (brauerNesbittIrreducibleAnyChar_holds : BrauerNesbittIrreducibleAnyChar)
    (res : DworkFamily.F.HilbertIrreducibilityGaloisForm₂ → TotallyRealModularity.ChebotarevDegreeOne₂ → BrauerNesbittIrreducibleAnyChar → DworkCurveStepOddSmallPrime) (sw : PrimeSwitchSmallPrime) (s0 : InitialReductionSmallPrime) : FontaineMazurOddNonDvd :=
  have ⟨_, dC, dT, dF, q, tw, _⟩ := FontaineMazurAllRanksInputs.stageEIn
  top (DworkPicardLefschetz.familyUnipotentOdd_of_doublePoint_charZero hq hqu) (auxiliary_condition (bq ci) specialLinearLargeFieldBound_holds) (res (hi1 (hilbert_irreducibility_galois_of_root hilbert_irreducibility_root_form)) TotallyRealModularity.chebotarevDegreeOne_holds brauerNesbittIrreducibleAnyChar_holds) sw dC dT dF q tw s0

end DworkFamily.FontaineMazurCoprimeCase
end
