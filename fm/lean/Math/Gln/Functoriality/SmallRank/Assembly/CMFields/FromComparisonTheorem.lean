import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.FieldExtensionData
import Gln.Functoriality.SmallRank.Statements.CMFields.FunctionalEquationConductor
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.LevelCommutativeAlgebra
import Gln.Functoriality.SmallRank.ClassFieldTheory.ChevalleyCongruence.DegreeOneModuli
import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.FromComparison
namespace ModularityOverCMFields
theorem main_results_of_degreeShifting (d : LocalGlobalTorsion.DegreeShiftingUniform) :
    Main ∧ ModularityOverCMViaEndomorphismRing ∧ EllipticModularityCMField.Main ∧ HasseWeilCMField ∧ FunctionalEquationConductorCMField ∧ EllipticLocalGlobalCompatibility ∧ ModLift ∧ GaloisRepWeightZeroCMField :=
  have h := DerivedPatching.lifting_of_degree_shifting d
  have g := DerivedPatching.localGlobal_at_p_of_degreeShifting d
  ⟨final1 h g, finalE h g, finalB h g, finalZ h g, finalC h g, finalL h g, modLiftOf h,
    galCMOf (DerivedPatching.Q.galois_representation_base_field (DerivedPatching.crystalline_galois_rep_of_degree_shifting d Q.resB'))⟩
theorem modularity_theorems_of_comparison (b : UniformisedCohomology.Main) :
    Main ∧ ModularityOverCMViaEndomorphismRing ∧ EllipticModularityCMField.Main ∧ HasseWeilCMField ∧ FunctionalEquationConductorCMField ∧ EllipticLocalGlobalCompatibility ∧ ModLift ∧ GaloisRepWeightZeroCMField := main_results_of_degreeShifting (ArithmeticGroupCohomology.degreeShiftingUniform_of_vanishing₂ (MiddleDegreeVanishing.vanishing_of_comparison b))
end ModularityOverCMFields
