import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.FactorsAlongChains
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.TwistSystems
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.BrauerHeckeCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicTranslation
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.WeakLiftUniqueness
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.UnitaryInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.UnramifiedInductionDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.FieldInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.UnramifiedEpsilonFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.LocalIdentities
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.GammaFactorsOfLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.GammaRelationTransitivity
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.Patching
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.DecompositionGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.FieldIsomorphismTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.InductionAndBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.GammaFactorsOfSystems
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.InducedCharacterLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CharacterSeparation
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.SplitPlaceInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.SphericalBaseChange
namespace CMBaseChange
open AutomorphicTensorProduct
theorem fieldInductionPrinciple_holds : FieldInductionPrinciple := fInd f0 f1 (cyclicStepTranslation_holds f1) (cyclicStepLowersDecomposition_holds f1)
theorem subextensionChains_holds (I : In) : SubextensionChains := normRelationChains_of_transitivity I f0 f1 (nRt I) (gammaRelation_cyclic_of_transitivity I (nRt I))
theorem nBM (I : In) : SystemGammaFactors := nB f0 f1 (nRt I) (subextensionChains_holds I) (nR0 I f1 (brG f1) (nRs I f1 (trC I)) (subextensionChains_holds I))
theorem weakInduction_cm_holds (I : In) (BT : BaseChangeForTwistsUniform) : AIa :=
  aIa fieldInductionPrinciple_holds (inductionGoodCase_holds I (aIg I BT f0 f1 (nBM I) (nBc I) (cDx I) (induction_local_identities_of_transitivity I (nRt I)) (gammaFactors_of_lifts_monomial_of_transitivity I (nRt I)) (unitary_of_weakInduction I))) (weakInduction_descent_of_patching I f0 (patchH I)) I
theorem weakInduction_exact_at_split_places (H : LocalLanglandsInputs₂) (a : AIa) : AIs := aIs H f0 a (baseChange_induced_heckeCharacter H f0) (cmInductions_span H f0)
theorem xBM (H : LocalLanglandsInputs₂) (a : AIa) : WeakBaseChangeExactness := weakBaseChangeExactness_of_inputs H f0 f1 (cyclicStepTranslation_holds f1) a (weakInduction_exact_at_split_places H a)
theorem weakBaseChange_cm_holds (H : LocalLanglandsInputs₂) (a : AIa) (g : TotallyRealFunctoriality.BCg) (xa : ExA) : BCa :=
  bCa fieldInductionPrinciple_holds (baseChangeGoodCase_holds H.I g f0 f1 a xa (exB H (xBM H a))) (weakBaseChange_descent_of_patching H.I f0 (patchH H.I)) H.I
end CMBaseChange
