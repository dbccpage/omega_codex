import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormIntegral.Reduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormIntegral.RadialDecomposition
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormIntegral.KernelIntegral
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.RayFormEdgeVectors

theorem omegaIntegralEqRayFormWedgeOfTheta_of_rayPt (h : RayPt) : ArtinGalois.RayForm.OmegaIntegralEqRayFormWedgeOfTheta := by
  unfold ArtinGalois.RayForm.OmegaIntegralEqRayFormWedgeOfTheta
  intro hTh _ _ _ _
  exact omegaIntegralEqRayFormWedge_of_pieces rayFormFubini_holds radialDecomposition_holds (rayFormRadialIntegral_of h kerInt) hTh

end ArtinGaloisProofs.RayFormEdgeVectors
