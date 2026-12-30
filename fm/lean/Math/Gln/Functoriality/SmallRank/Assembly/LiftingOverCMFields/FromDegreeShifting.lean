import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.LevelCommutativeAlgebra
import Gln.Functoriality.SmallRank.GaloisRepresentations.TraceComparisonCM.AdmissibleCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.TraceComparisonCM.GenericElement
import Gln.Functoriality.SmallRank.GaloisRepresentations.TraceComparisonCM.GaloisFamily
import Gln.Functoriality.SmallRank.GaloisRepresentations.TraceComparisonCM.FrobeniusTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.TraceComparisonCM.CongruencePolynomials
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnramifiedLiftingCM.LocalGlobalCompatibility

namespace DerivedPatching
theorem W.trW : W.TrW := W.residues_at_good_places (W.admissible_of_generic_exists W.generic_element_exists_weight_zero) W.galois_family_weight_zero W.burnside_two_subgroups
theorem cgAllD (hd : LocalGlobalTorsion.DegreeShiftingUniformUnramified) : ModularityOverCMFields.U.CgAllD := W.congruence_all_places U.a1f U.a1b LocallySymmetricDeRham.cuspForm_weight_zero_gives_eigenclass hd W.trW W.twoOfM
theorem lift1U7 (hm : LocalGlobalTorsion.Main2U) (hd : LocalGlobalTorsion.DegreeShiftingUniformUnramified) (hr : ModularityOverCMFields.ResOfU) : ModularityOverCMFields.Lift1U := lift1U (LocalGlobalTorsion.U.localGlobalCompatibility_of_degreeShifting hm hd hr)
theorem lift0U7 (ho : LocallySymmetricDeRham.ClassToCuspFormWithoutTemperedness) (hm : LocalGlobalTorsion.Main2U) (hd : LocalGlobalTorsion.DegreeShiftingUniformUnramified) (hr : ModularityOverCMFields.ResOfU) : ModularityOverCMFields.Lift0U :=
  lift0U ho (LocalGlobalTorsion.U.localGlobalCompatibility_of_degreeShifting hm hd hr)
end DerivedPatching
