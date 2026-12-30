import Gln.AnabelianGeometry.Foundations.LocalFields.PadicComplex.Main
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicTower.Main
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.AxSenTate.Main
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.AxSenTate.Variant
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.NormalizedTrace.Main
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Decompletion.Main
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.Decompletion.TateTheorem
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.AutomorphismMatrix
import Gln.AnabelianGeometry.Foundations.NumberFields.RealCyclotomicPolynomial.Main
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.Basis
import Gln.AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.OrdinaryCover
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsion.Finiteness
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.DivisibilityFinitenessCount
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.Main
import Gln.AnabelianGeometry.Foundations.Assembly.Implications.Part07
import Gln.AnabelianGeometry.Foundations.Assembly.CurveModels.Conditional
noncomputable section
namespace PadicSections.G.LtJ_Top16
theorem lt_closed : PadicSections.G.ArtinSchreierPicard.LocalMapsFromCorrespondences :=
  PadicSections.G.LocalCurveModels.LtJ.lt_holds (PadicSections.G.SectionDatumSenTheory.axLemma_of_G0 PadicSections.G.SectionDatumSenTheory.G0_holds)
    (PadicSections.G.SectionDatumSenTheory.AxV_C_axV_of (PadicSections.G.SectionDatumSenTheory.axLemma_of_G0 PadicSections.G.SectionDatumSenTheory.G0_holds))
    (PadicSections.G.SectionDatumSenTheory.Tate_Close_tate_of (PadicSections.G.SectionDatumSenTheory.T7_Cl_t7_of PadicSections.G.SectionDatumSenTheory.G0_holds PadicSections.G.SectionDatumSenTheory.G1_holds
      (PadicSections.G.SectionDatumSenTheory.T3_of PadicSections.G.SectionDatumSenTheory.G0_holds PadicSections.G.SectionDatumSenTheory.G1_holds (PadicSections.G.SectionDatumSenTheory.axLemma_of_G0 PadicSections.G.SectionDatumSenTheory.G0_holds))) PadicSections.G.SectionDatumSenTheory.G1_holds)
    PadicSections.G.SectionDatumSenTheory.G0_holds PadicSections.G.ArtinSchreierPicard.picardTorsion_automorphismMatrix_holds
    (PadicSections.G.ArtinSchreierPicard.picardTorsion_basis_of_divisible_finite PadicSections.K.ClTorDivP_main PadicSections.K.ClTorC_fin PadicSections.K.deg_principal_eq_zero)
    (PadicSections.G.ArtinSchreierPicard.frobeniusLift_fb_of_g0 PadicSections.G.SectionDatumSenTheory.G0_holds) (PadicSections.G.ArtinSchreierPicard.MP_of PadicSections.G.SectionDatumSenTheory.G1_holds)
    PadicSections.G.ImplicationsPart07.zarhinThetaJacobians_aux_6 PadicSections.w1_holds PadicSections.K.deg_principal_eq_zero PadicSections.V.CBaseT_base PadicSections.K.picTorsionCardCharZeroOrFinite_holds₂ PadicSections.K.ClTorC_fin
end PadicSections.G.LtJ_Top16
