import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.LieElements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.ThickFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.Rank
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.Derivations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.Markings
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.CupProduct
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.LeadingTerm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.Lifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.LieElements.InnerOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.LieElements.Brackets
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.LieElements.WeightFiltration
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.LieElements.LoopLeadingTerm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Commutant.UniversalCharacter

namespace ProPGrothendieck.SurfaceGroupOuterActions.K
theorem onePuncture_implications_conjunction : (LogarithmConvergenceBounds₂ → FamiliesFromGenerators₂ → GradedRingFree) ∧ (LogarithmConvergenceBounds₂ → WordsAreLogarithmCombinations₂ → K0 → FamiliesFromGenerators₂ → GradedRingFree → LeadingTermCalculusVariant) ∧ (LogarithmConvergenceBounds₂ → WordsAreLogarithmCombinations₂ → K0 → WordDecomposition₂ → LeadingTermLieRepresentative → LeadingTermCalculusVariant → LeadingTermsLift) ∧ (LeadingTermLieRepresentative → GradedRingFree → LeadingTermCalculusVariant → LeadingTermsLift → N1) ∧ (LeadingTermCalculusVariant → N1 → C5) ∧ (LogarithmConvergenceBounds₂ → FamiliesFromGenerators₂ → LeadingTermCalculusVariant → OneParameterFamilyStatement ∧ GoodFamilyIdentityPrinciple) ∧ (FamiliesFromGenerators₂ → C4 → C5 → OneParameterFamilyStatement → GoodFamilyIdentityPrinciple → MovedGeneratorFamilyGood) ∧
    (LogarithmConvergenceBounds₂ → FamiliesFromGenerators₂ → K0 → FamilyOperatorExists → OperatorCommutesWithWords → KX → CommutingDerivationFamilyProperty) ∧ (FamiliesFromGenerators₂ → FamilyOperatorExists → CommutingDerivationFamilyProperty → MovedGeneratorFamilyGood → TriangularFamilyScalarCentraliser → FamilyMinorsStatement → OnePunctureCommutingDerivation) ∧ (FamiliesFromGenerators₂ → LF ∧ UniversalCharacterExists₂) ∧ (MarkedInducedFamilyExists → InducedFamilyExists) ∧ (LogarithmConvergenceBounds₂ → G0) ∧ (FamiliesFromGenerators₂ → MovedGeneratorFamilyGood → BoundedOrbitDichotomy → LF → InducedFamilyExists → G0 → PunctureLoopGood) :=
  ⟨onePunctureLie_FM_of_AN_RP, loopLeadingTerm_of_AN_LI_K0_RP_FM, innerOperator_of_LJ_AN_LI_K0_GB_GC_SK1 onePunctureBrackets_LJ_holds, weightFiltration_of_GC_FM_SK1_LI1, onePunctureFamily_C5, fun _ _ s => ⟨leadingTerm_of_CK_DX_GM_SK1 onePunctureFamilies_CK_holds onePunctureFamilies_DX_holds (goodIffTwoMinors_of_existsDerivationAtLoop onePunctureFamilies_CK_holds onePunctureFamilies_DX_holds s) s, onePunctureFamily_ID onePunctureFamilies_CK_holds (goodIffTwoMinors_of_existsDerivationAtLoop onePunctureFamilies_CK_holds onePunctureFamilies_DX_holds s)⟩, thickFamily_GD_of_RP_C4_C5_LD_ID, onePunctureFamily_KF, onePunctureFamilies_NI_of_RP_OP_KF_GD_YF_MI,
    fun r => ⟨familyLifting_of_DX_RP onePunctureFamilies_DX_holds r, universalCharacter_of_RP r⟩, markings_GV_of_GW, onePunctureFamily_G0, punctureLoopGood_of_inducedFamilyExists⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
