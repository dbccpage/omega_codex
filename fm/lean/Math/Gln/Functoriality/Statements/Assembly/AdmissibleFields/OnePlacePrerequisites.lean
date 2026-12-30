import Gln.Functoriality.Statements.Assembly.AdmissibleFields.Prerequisites
import Gln.Functoriality.Statements.Statements.AdmissibleFields.TemperedInfinitePlace
namespace AdmissibleField
theorem baseFieldArchimedeanResults_of_hypothesis (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : In.BaseFieldArchimedeanResults :=
  have o := ClosedImplications.AutomorphicImplications.Top.o2 hG
  have I := ClosedImplications.AutomorphicImplications.Top.inn hG
  have t := ClosedImplications.AutomorphicImplications.Top.tauT hG
  ⟨ClosedImplications.AutomorphicImplications.Top.topI hG, CyclicBaseChange.zero_order_of_finite_part_vanishing o.core (ArchimedeanWhittakerTheory.weakTensorInfinitesimalCharacter_holds I) CyclicBaseChange.finite_part_vanishes_to_pole_order t o.sch o.t3F o.smF,
    CyclicBaseChange.zeroMirrorImageOrder_of_inputs I (ClosedImplications.AutomorphicImplications.Top.mb hG) t o.smF o.sch, ClosedImplications.AutomorphicImplications.Top.nVX hG⟩
end AdmissibleField
