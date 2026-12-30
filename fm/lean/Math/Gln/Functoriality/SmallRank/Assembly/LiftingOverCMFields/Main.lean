import Gln.Functoriality.SmallRank.Assembly.LiftingOverCMFields.FromVanishing
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalUnramified.Main
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroFormsCM.ResidualHypotheses

namespace DerivedPatching
variable (hV : MiddleDegreeVanishing.Van)
include hV
theorem lifting_theorem_holds : ModularityOverCMFields.Lift := lift08 LocallySymmetricDeRham.classToCuspFormWithoutTemperedness_holds hV
theorem lift1UV : ModularityOverCMFields.Lift1U := lift1U (LocalGlobalTorsion.FinalU.th2U (MiddleDegreeVanishing.VH.degreeShifting_unramified_of_vanishing hV))
theorem lift0UV : ModularityOverCMFields.Lift0U := lift0U LocallySymmetricDeRham.classToCuspFormWithoutTemperedness_holds (LocalGlobalTorsion.FinalU.th2U (MiddleDegreeVanishing.VH.degreeShifting_unramified_of_vanishing hV))
theorem congruences_all_degrees_holds : ModularityOverCMFields.U.CgAllD := cgAllD (MiddleDegreeVanishing.VH.degreeShifting_unramified_of_vanishing hV)
theorem galoisRep_rank_two_holds : Q.WeightZeroCrystallineGaloisRep := crystalline_galois_rep_of_vanishing hV (ModularityOverCMFields.Q.residualHypotheses_of_imageIrreducible ModularityOverCMFields.imIrr)
theorem lifting_local_global_galois_rep_all_hold : ModularityOverCMFields.ModularityLiftingOnePlaceBound ∧ ModularityOverCMFields.LGp ∧ ModularityOverCMFields.Lift ∧ ModularityOverCMFields.Lift1U ∧ ModularityOverCMFields.Lift0U ∧ ModularityOverCMFields.U.CgAllD ∧ ModularityOverCMFields.Q.GaloisRepOverBaseField :=
  ⟨lifting_of_vanishing hV, localGlobal_at_p_of_vanishing hV, lifting_theorem_holds hV, lift1UV hV, lift0UV hV, congruences_all_degrees_holds hV, Q.galois_representation_base_field (galoisRep_rank_two_holds hV)⟩
end DerivedPatching
