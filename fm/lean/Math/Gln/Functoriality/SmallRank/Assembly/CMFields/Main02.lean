import Gln.Functoriality.SmallRank.Assembly.CMFields.FromVanishingTheorem
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Reduction
namespace ModularityOverCMFields.Final
theorem ends : Ends := main_theorems_of_comparison UniformisedCohomology.mainThm
theorem main : Main := ends.main
theorem mainEnd : ModularityOverCMViaEndomorphismRing := ends.mainEnd
theorem mainZ : HasseWeilCMField := ends.mainZ
theorem mainCond : FunctionalEquationConductorCMField := ends.mainCond
theorem auxiliaryCompatibilityDatum : EllipticLocalGlobalCompatibility := ends.auxiliaryCompatibilityDatum
theorem modLift : ModLift := ends.modLift
theorem modLift0 : ModularityLiftingWithoutRamanujan := ends.modLift0
theorem modLiftF : ModularityLiftingOrdinaryNoGenericity := ends.modLiftF
theorem galCM : GaloisRepWeightZeroCMField := ends.galCM
theorem weightZeroGaloisRepCM_holds : WeightZeroGaloisRepCM := ends.weightZeroGaloisRepCM₂
theorem fontaineMazurCM_basic_holds : FontaineMazurWithoutRamanujan := ends.fontaineMazurWithoutRamanujan₂
theorem fontaineMazurCM_full_holds : FontaineMazurOrdinaryCMNoGenericity := ends.fontaineMazurOrdinaryNoGenericity
theorem fm : WithoutGenericity.FontaineMazurCrystallineCMSplit := ends.fm
theorem fmU : WithoutGenericity.FontaineMazurGL2CMUnramified := ends.fmU
theorem fmF : WithoutGenericity.FontaineMazurCrystallineCMNoGenericity := ends.fmF
theorem sys : DerivedPatching.CompatibleSystemModularity.RankTwoCompatibleSystemModularityCM := ends.sys
theorem surf : PotentialRMSurfaceModularity := ends.surf
theorem surfL : PotentialRMSurfaceLFunction := ends.surfL
theorem elliptic_curve_modular_cmField : EllipticModularityCMField.Main := ends.blindModularityMainTheorems.1
theorem fontaineMazur_cmField : OrdinaryModularityCMField.Main := ends.blindModularityMainTheorems.2.1
theorem fontaineMazur_automorphy_cmField : CrystallineAutomorphyCMField.Main := ends.blindModularityMainTheorems.2.2.1
theorem abelian_surface_modular_potential_real_multiplication : AbelianSurfaceModularityStatement.Main := ends.blindModularityMainTheorems.2.2.2
theorem van : MiddleDegreeVanishing.Van := MiddleDegreeVanishing.vanishing_of_comparison UniformisedCohomology.mainThm
theorem degreeShiftingUniform_holds : LocalGlobalTorsion.DegreeShiftingUniform := ArithmeticGroupCohomology.degreeShiftingUniform_of_vanishing₂ van
end ModularityOverCMFields.Final
