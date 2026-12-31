import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.AllTheorems
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.FunctionalEquation
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.CyclotomicTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CharacteristicZeroLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResiduallyIrreducible.Adequacy
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.StatementComparison
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.LevelEqualsConductor
namespace TotallyRealModularity
theorem modularity_fontaineMazur_and_compatibleSystems :
    (Main ∧ HasseWeilTotallyReal ∧ HasseWeilConductorAwaySix ∧ FunctionalEquationWithConductor ∧ ModularityLevelEqConductor ∧ SemistableModularityLevel ∧ SatoTateNonCMTotallyReal ∧ SerreCMCriterion ∧ RealJModularityCMField ∧ ReciprocalGenusTwoModularity) ∧
    (SerreBarAll ∧ SerreBarAny ∧ SerreBar ∧ SerreAny ∧ SerreAll ∧ ResiduallyIrreducible.ResiduallyIrreducibleStatements.SerreIrr ∧ ResiduallyIrreducible.ResiduallyIrreducibleStatements.SerreIrrAny ∧ SerreFiniteFlatAnyCharacter ∧ SerreFlat) ∧
    (G.FontaineMazurStatements.FontaineMazurGL2FiniteInertia₂ ∧ G.FontaineMazurStatements.FontaineMazurGL2FiniteInertia ∧ G.FontaineMazurStatements.FontaineMazurGL2LargePrime ∧ G.FontaineMazurStatements.FontaineMazurGL2AnyRamification ∧ (ResiduallyIrreducible.ResiduallyIrreducibleStatements.FontaineMazurIrredFiniteInertia ∧ ResiduallyIrreducible.ResiduallyIrreducibleStatements.FontaineMazurIrredLargePrime) ∧ G.FontaineMazurStatements.FontaineMazurParallelWeight ∧ G.FontaineMazurStatements.FontaineMazurAnyResidueField ∧ FontaineMazurOrdinaryAnyCharacter) ∧
    (ResiduallyIrreducible.ResiduallyIrreducibleStatements.CompatibleSystemModularityRegular ∧ G.FontaineMazurStatements.CompatibleSystemModularityParallel ∧ OrdinaryCompatibleSystemModular) :=
  ⟨⟨main, mainZ, hasseWeilConductorAwaySix_holds, EllipticConductor.mainCond, CasselmanNewVector₂.mainLevel, EllipticConductor.semistableModularityLevel_holds, satoTateCM, cmCrit, realJAll, genus2⟩,
    ⟨serreBarAll, serreBarAny, serreBar, serreAny, serreAll, ResiduallyIrreducible.serreIrr, ResiduallyIrreducible.serreIrrAny, serreFlatN, serreFlat⟩,
    ⟨G.fontaine_mazur_finite_inertia, G.fontaineMazur_finite_inertia_any_residue_field, G.fontaine_mazur_any_ramification, G.fontaineMazur_any_ramification_any_residue_field, ResiduallyIrreducible.fontaineMazur_residually_irreducible, G.fm, D.fontaine_mazur_any_residue_field, fontaineMazurOrdN⟩, ⟨ResiduallyIrreducible.compatibleSystem_regularWeights, G.sys, ordinaryCompatibleSystemModular_holds⟩⟩
end TotallyRealModularity
