import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.WordOperators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.AdjointNormaliser
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.ScaledGenerator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.FractionFieldExactness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.CyclicMatrices
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.MatrixPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Saturation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Coverings
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Rank
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.LinearSurjection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Main

namespace ProPGrothendieck.SurfaceGroupOuterActions.K
theorem PZ1_of_LP_HZ1 (lp : LieWordsAgainstMatrix) (hz : BracketSymbolsAreGradients) : GoodMovePointExists := goodMovePointExists_of_padicSimpsonCocycles lp hz genusZero_XC_holds genusZero_CY_holds genusZero_PY_holds
theorem LZ1_of_AN_RP_SZ1 (an : LogarithmConvergenceBounds₂) (rp : FamiliesFromGenerators₂) (sz : SZ1) : BracketLeadingTerm := bracketLeadingTerm_of_lemmas an rp sz genusZero_XC_holds genusZero_CY_holds genusZero_SH_holds genusZero_CZ_holds (BM_of_AN_RP an rp) (goodInCoordinates_of_functionsLinearOnLine an rp sz genusZero_CY_holds (BM_of_AN_RP an rp))
theorem IY_of_AN_RP_SZ1 (an : LogarithmConvergenceBounds₂) (rp : FamiliesFromGenerators₂) (sz : SZ1) : GoodnessSpecialisation := goodnessSpecialisation_of_lemmas an rp genusZero_XC_holds genusZero_CY_holds genusZero_CZ_holds (goodInCoordinates_of_functionsLinearOnLine an rp sz genusZero_CY_holds (BM_of_AN_RP an rp))
theorem genusZero_wordsKillLoops (an : LogarithmConvergenceBounds₂) : SZ1 := wordOperators_of_analytic an (SA_of_SH genusZero_SH_holds)
theorem genusZero_reductions : (LogarithmConvergenceBounds₂ → WordsAreLogarithmCombinations₂ → FamiliesFromGenerators₂ → K0 → StableNormalLevels → BoundedOrbitDichotomy) ∧ (LieWordsAgainstMatrix → BracketSymbolsAreGradients → GoodMovePointExists) ∧ (LogarithmConvergenceBounds₂ → K0 → FamiliesFromGenerators₂ → SZ1 ∧ (SZ1 → FramingIndependence) ∧ (SZ1 → FramingIndependence → BracketLeadingTerm ∧ GoodnessSpecialisation)) ∧ (FamiliesFromGenerators₂ → GoodMovePointExists → BracketLeadingTerm → GoodnessSpecialisation → GoodThickeningExists) ∧ (LogarithmConvergenceBounds₂ → FamiliesFromGenerators₂ → K0 → FamilyOperatorExists → OperatorCommutesWithWords → KX → OperatorDifferentialVanishes) ∧
    (FamiliesFromGenerators₂ → FamilyOperatorExists → KX → OperatorDifferentialVanishes → GoodThickeningExists → OperatorKillsTraces) ∧ (LogarithmConvergenceBounds₂ → FamiliesFromGenerators₂ → FamilyOperatorExists → LayerCohomologyBasis → TraceKillingKillsHoms) ∧ (LogarithmConvergenceBounds₂ → TT) ∧ (FamiliesFromGenerators₂ → MovedFamilyDerivationProperty ∧ MarkedInducedFamilyExists) ∧ (LogarithmConvergenceBounds₂ → FamiliesFromGenerators₂ → GoodThickeningExists → BoundedOrbitDichotomy → MovedFamilyDerivationProperty → MarkedInducedFamilyExists → MarkedLoopsGood) :=
  ⟨GK_of_AN_LI_RP_K0_DC, PZ1_of_LP_HZ1, fun a _ r => ⟨genusZero_wordsKillLoops a, fun _ => BL_of_AN_RP a r, fun s _ => ⟨LZ1_of_AN_RP_SZ1 a r s, IY_of_AN_RP_SZ1 a r s⟩⟩, GZ_of_RP_PZ1_LZ1_IY, KZ_of_AN_RP_K0_OP_KB_KX, TZ_of_RP_OP_KX_KZ_GZ, NZ_of_AN_RP_OP_HA, TT_of_AN, fun r => ⟨LG_of_RP r, genusZero_GW_holds⟩, OZ_of_AN_RP_GZ_GK_LG_GW⟩
theorem genusZero_GK_holds : BoundedOrbitDichotomy := GK_of_AN_LI_RP_K0_DC unipotent_an_holds unipotent_li_holds unipotent_rp_holds unipotent_k0_holds unipotent_dc_holds
theorem genusZero_GZ_holds : GoodThickeningExists := GZ_of_RP_PZ1_LZ1_IY unipotent_rp_holds (PZ1_of_LP_HZ1 genusZero_LP_holds genusZero_HZ1_holds) (LZ1_of_AN_RP_SZ1 unipotent_an_holds unipotent_rp_holds (genusZero_wordsKillLoops unipotent_an_holds)) (IY_of_AN_RP_SZ1 unipotent_an_holds unipotent_rp_holds (genusZero_wordsKillLoops unipotent_an_holds))
theorem genusZero_TZ_holds : OperatorKillsTraces := TZ_of_RP_OP_KX_KZ_GZ unipotent_rp_holds unipotent_op_holds unipotent_kx_holds (KZ_of_AN_RP_K0_OP_KB_KX unipotent_an_holds unipotent_rp_holds unipotent_k0_holds unipotent_op_holds unipotent_kb_holds unipotent_kx_holds) genusZero_GZ_holds
theorem genusZero_NZ_holds : TraceKillingKillsHoms := NZ_of_AN_RP_OP_HA unipotent_an_holds unipotent_rp_holds unipotent_op_holds unipotent_ha_holds
theorem genusZero_TT_holds : TT := TT_of_AN unipotent_an_holds
theorem genusZero_OZ_holds : MarkedLoopsGood := OZ_of_AN_RP_GZ_GK_LG_GW unipotent_an_holds unipotent_rp_holds genusZero_GZ_holds genusZero_GK_holds (LG_of_RP unipotent_rp_holds) genusZero_GW_holds
end ProPGrothendieck.SurfaceGroupOuterActions.K
