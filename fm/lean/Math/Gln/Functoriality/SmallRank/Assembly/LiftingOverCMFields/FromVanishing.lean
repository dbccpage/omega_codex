import Gln.Functoriality.SmallRank.Assembly.LiftingOverCMFields.FromDegreeShifting
import Gln.Functoriality.SmallRank.ClassFieldTheory.ChevalleyCongruence.DegreeOneModuli

namespace DerivedPatching
theorem lifting_of_vanishing (hV : MiddleDegreeVanishing.Van) : ModularityOverCMFields.ModularityLiftingOnePlaceBound := lifting_of_degree_shifting (ArithmeticGroupCohomology.degreeShiftingUniform_of_vanishing₂ hV)
theorem localGlobal_at_p_of_vanishing (hV : MiddleDegreeVanishing.Van) : ModularityOverCMFields.LGp := localGlobal_at_p_of_degreeShifting (ArithmeticGroupCohomology.degreeShiftingUniform_of_vanishing₂ hV)
theorem lift08 (ho : LocallySymmetricDeRham.ClassToCuspFormWithoutTemperedness) (hV : MiddleDegreeVanishing.Van) : ModularityOverCMFields.Lift := lifting_of_untempered_and_degree_shifting ho (ArithmeticGroupCohomology.degreeShiftingUniform_of_vanishing₂ hV)
theorem crystalline_galois_rep_of_vanishing (hV : MiddleDegreeVanishing.Van) (hr : ModularityOverCMFields.Q.ResidualHypothesesHold) : Q.WeightZeroCrystallineGaloisRep := crystalline_galois_rep_of_degree_shifting (ArithmeticGroupCohomology.degreeShiftingUniform_of_vanishing₂ hV) hr
end DerivedPatching
