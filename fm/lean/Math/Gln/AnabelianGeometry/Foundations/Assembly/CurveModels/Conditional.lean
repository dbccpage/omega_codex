import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part01
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part07
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part09
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part27
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part23
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part19
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part18
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part16
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part28
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part17
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part15
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part14
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part21
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part20
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part02
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part24
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part25
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part11
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part03
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part26
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part13
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part12
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part04
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part22
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part10
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part06
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Part05
namespace PadicSections.G.LocalCurveModels
theorem LtJ.lt_holds
    (hSd_Ax : PadicSections.G.SectionDatumSenTheory.AxLemma₄)
    (hSd_AxV : PadicSections.G.SectionDatumSenTheory.AxV)
    (hSd_Tate : PadicSections.G.SectionDatumSenTheory.Tate)
    (hSd_G0 : PadicSections.G.SectionDatumSenTheory.G0)
    (tm_holds₂ : PadicSections.G.ArtinSchreierPicard.TM)
    (tb_holds₂ : PadicSections.G.ArtinSchreierPicard.PicardTorsionBasisExists)
    (fb_holds₂ : PadicSections.G.ArtinSchreierPicard.FrobeniusLiftExists₂)
    (mp_holds₂ : PadicSections.G.ArtinSchreierPicard.CyclotomicMinimalPolynomial)
    (cyclotomicCharacter_first_auxiliary : PadicSections.G.ZarhinThetaJacobians.ZarhinJacobianStatement)
    (hHR_weilSchmidtFrobenius : PadicSections.G.HR.WeilSchmidtFrobenius)
    (principalDivisorDegreeZero_holds₂ : PadicSections.V.PrincipalDivisorDegreeZero₄.{0})
    (curveLemma_CI1_Base : PadicSections.V.CurveBasicProperties.{0})
    (picTorsionCardCharZeroOrFinite_holds : PadicSections.V.PicTorsionCardCharZeroOrAlgOverFinite)
    (picTorsionFiniteCharZeroOrFinite_holds : PadicSections.V.PicTorsionFiniteCharZeroOrAlgOverFinite) :
    PadicSections.G.ArtinSchreierPicard.LocalMapsFromCorrespondences := by
  obtain ⟨hLA, hM0, hLtL_NE_b, hLtL_NE_d, hND, hM1, hM2, hM3, hM4, hM5, hM6, hM7, hM9, hCn, hM8, hM3x, hL0, hL1, hL2, hL3, hR1, hN1, hN2, hN3, hN4, hW1, hW2, hG0⟩ := LtJ_A_of hSd_Ax
  obtain ⟨hP4, hLtL_M5y_P⟩ := LtJ_G_of hM0
  have hMC : PadicSections.G.LocalCurveModels.SourceDataMember := sourceDataMember_of_hypotheses mp_holds₂
  have hCJ : PadicSections.G.LocalCurveModels.CorrespondenceStatementC := correspondenceStatementC_of_hypotheses
  have hU7 : PadicSections.G.LocalCurveModels.U7 := LtJ_U7_of hSd_Ax hM1 hM2 hM3 hN1 hL1
  have cyclotomicLemma_Ge : PadicSections.G.LocalCurveModels.X.BoundedDegreeModelStatementA := LtJ_S2_of hND hM2 hM3 hM4 hCn
  obtain ⟨hDm, cyclotomicLemma_UL, cyclotomicLemma_OB, cyclotomicLemma_allLayersGenusZero, hFL, hLu, hO6e, hKc2⟩ := LtJ_S1_of hM0 hND hM1 hM2 hM3 hCn hN4 cyclotomicLemma_Ge picTorsionCardCharZeroOrFinite_holds hM4 hM7
  have hLm2 : PadicSections.G.LocalCurveModels.ModelExistenceStatement := modelExistenceStatement_of_hypotheses hDm hM0 hM2 hM5 picTorsionFiniteCharZeroOrFinite_holds
  have hLtL_SqT_P : PadicSections.G.LocalCurveModels.GaloisFixedSimpleZeroExists := LtJ_Z_of
  have hSq : PadicSections.G.LocalCurveModels.GaussModelSubfieldStatementA := LtJ_R_of hM0 hM1 hM2 hCn hDm hLtL_SqT_P
  have cyclotomicLemma_OnB : PadicSections.G.LocalCurveModels.X.OnB := curveModels_onB_of_statements hND hM2 hCn hM3 hM4 hM7
  have cyclotomicLemma_OnA : PadicSections.G.LocalCurveModels.X.OnA := curveModels_onA_of_statements hND hM2 hM3 hM4 hCn hFL
  have cyclotomicLemma_To : PadicSections.G.LocalCurveModels.X.BoundedDegreeModelStatementB := LtJ_T_of cyclotomicLemma_UL cyclotomicLemma_allLayersGenusZero hSq cyclotomicLemma_OnB
  obtain ⟨cyclotomicLemma_S3, hHS, hSR⟩ := LtJ_S3_of hLm2 hKc2 hFL hM7 hCn hM2 hM3 hSq cyclotomicLemma_To cyclotomicLemma_OnA cyclotomicLemma_OnB hM1 hM8 hM9 hND
  obtain ⟨hG1, hG2, hC1, hX0, hX1, hAI, hCT, hE1, auxiliaryLemma_Fi, auxiliaryLemma_Iz, auxiliaryLemma_sameCuspClass, auxiliaryLemma_KE, auxiliaryLemma_QA, hE2, hE3, auxiliaryLemma_TR, auxiliaryLemma_PG, hT0, hT1, hX2, auxiliaryLemma_puncturedLineExample, hT2, cyclotomicCharacter_second_auxiliary, hB1, hU3, hU6, hG3⟩ := LtJ_B_of cyclotomicCharacter_first_auxiliary tb_holds₂ principalDivisorDegreeZero_holds₂ picTorsionCardCharZeroOrFinite_holds curveLemma_CI1_Base hM0 hM3 hM3x hG0 hL0 hL2 hW2 hN1 hN4
  have hG4 : PadicSections.G.LocalCurveModels.G4 := LtJ_G4_of hM0 hN1 hN4 hW2 hT0 hG0 hL0 hL2
  have hU0 : PadicSections.G.LocalCurveModels.U0 := LtJ_V_of hE1 hE2 hM1 hM3 hL0 hL1 hL2 hN1 hN2 hN4 hW1 hG1
  have hCH : PadicSections.G.LocalCurveModels.ChartEnlargementStatement := changeOfModel_of_hypotheses hN2 hN4 hG1 hE1 hM1 hM3 hL1
  obtain ⟨auxiliaryLemma_pointSectionsExist, hB2, auxiliaryLemma_LF2, hZ1, hB3⟩ := LtJ_K_of hE2 hE3 hX0 hX1 auxiliaryLemma_Iz auxiliaryLemma_PG auxiliaryLemma_puncturedLineExample cyclotomicCharacter_second_auxiliary tb_holds₂ tm_holds₂ hHR_weilSchmidtFrobenius
  obtain ⟨hY0, hTCr, hTC, hAP, hD1⟩ := LtJ_C_of hX0 hM0 hL0 hL2 hW1 hW2 hN1 hX1 hM2 hM7 hND hM1 hM3 hG0 hG1 hM4 hM9 hCn hSd_Ax
  have hU5u : PadicSections.G.LocalCurveModels.U5u := LtJ_X5_of hY0 hU0 hG1 hG4 hN1 hN2 hW1 hL1
  obtain ⟨hBS, hO6f, hO6, hU5⟩ := LtJ_N_of hSd_Ax hL1 hN4 hU5u
  obtain ⟨hU2, hY1⟩ := LtJ_L_of hSd_Ax hM1 hM2 hM3 hN1 hN2 hN4 hW1 hW2 hG0 hG1 hL0 hL2 hL3 hE1 hE3 hX1
  obtain ⟨hPX, hU8, hD2, hC2, hK1, hC3, hBd, hKz, hH1, hPA⟩ := LtJ_D_of hSR hM0 hM1 hM2 hM3 hM5 hM6 hM7 hM8 hCn hU3 hD1 hC1 hG0 hG1 hG3 hY0 hB1 hT1 hX2 hU0 hW1 hN1 hN2 hL0 hL1 hL2 hTC hAP hCH hP4 hN3 hL3 hW2 hSd_Ax hSd_AxV hM9 hSd_Tate
  obtain ⟨hLtL_U4_EQs, hU4⟩ := LtJ_U_of hSd_G0 hM1 hM3 hX2 hU0 hU2 hY0 hY1 hB3 hC3 hG4 hT1 hW1 hN1
  obtain ⟨hA0, hRD, hD3, hIL⟩ := LtJ_I_of fb_holds₂ hND hM2 hM3 hM4 hM6 hCn hD1 hL0 hL2 hN1 hW1 hU5 hG3 hY0 hU0 hE2 hD2 hK1 hU4 hU2 hX2 hT0 hT1 auxiliaryLemma_Iz hG4 hB1 hB3
  obtain ⟨auxiliaryLemma_Hs, hE4⟩ := LtJ_F_of auxiliaryLemma_PG
  obtain ⟨hPT, hO1, hO2_PdL, hO2, hO3, hO4, hO5, hOP, hCN, hHL⟩ := LtJ_E_of hN1 hN3 hL1 hL3 hPA hW1 hL0 hL2 hR1 hBS hD2 hN2 hC3 hG3 hG4 hBd hO6 hH1 hSd_G0 hW2 hU4 hU5 hK1 hIL hY0 hU0 hCT hAI hC2 hM9 tm_holds₂ hCJ hLA hM0 hMC hE4 hPX hP4 hE2 hU6 hM6 hM1 hM3 hG1 hCH hU7 hU8 hD1 hC1
  exact hHL hND hSR
end PadicSections.G.LocalCurveModels
