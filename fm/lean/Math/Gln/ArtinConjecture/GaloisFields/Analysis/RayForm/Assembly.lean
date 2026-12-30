import Gln.ArtinConjecture.GaloisFields.Analysis.RayForm.Smoothness
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGalois.RayForm
open ArtinGalois.Z

def RayFormClosedOfTheta : Prop := ArtinGalois.OmegaClosedThetaDecay.ThD → ArtinGalois.QuotientStokesForms.HolomorphicImpliesSmooth → RayFormClosed

def OmegaIntegralEqRayFormWedgeOfTheta : Prop := ArtinGalois.OmegaClosedThetaDecay.ThD → ArtinGalois.QuotientStokesForms.HolomorphicImpliesSmooth → ArtinGalois.QuotientStokesForms.QuotientStokesVanishing → ArtinGalois.QuotientStokesForms.OmegaIntegrandAlternating → ArtinGalois.QuotientStokesForms.OmegaIntegrableSmooth → OmegaIntegralEqRayFormWedge

theorem beT_of_rayFormClosed_of_omegaIntegralEq (hC : RayFormClosedOfTheta) (hO : OmegaIntegralEqRayFormWedgeOfTheta) : ArtinGalois.OmegaClosedThetaDecay.BeT := by
  unfold ArtinGalois.OmegaClosedThetaDecay.BeT ArtinGalois.QuotientStokesForms.BeH ArtinGalois.QuotientStokesForms.BeM
  intro hTh hH hDiv hPt hInt
  exact beN_of_smooth_equivariant_closed_wedge (rayFormIsSmoothForm_of_holo hH) beEqv (hC hTh hH) (hO hTh hH hDiv hPt hInt)

end ArtinGalois.RayForm
