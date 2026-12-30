import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.PrismLinear
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.BundledRayForm
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.GaussianConeIntegral
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.z6cyc2

theorem cyc2H_of (hG : GaussRay) (he : PrismEquivariant) : ArtinGalois.QuotientStokesForms.LinearConeReplacementOfHolomorphic := by
  unfold ArtinGalois.QuotientStokesForms.LinearConeReplacementOfHolomorphic
  intro hH0
  exact cyc2P_of6 (smoothClosedRayForm_of_holomorphic_smooth hH0) hG he

theorem cyc2H_of2 (hC : ConeVar) (he : PrismEquivariant) : ArtinGalois.QuotientStokesForms.LinearConeReplacementOfHolomorphic :=
  cyc2H_of (gaussRay_of hC gaussInt_holds) he


theorem cyc2H_of3 (hC : ConeVar) (he : SideEqv) : ArtinGalois.QuotientStokesForms.LinearConeReplacementOfHolomorphic := by
  unfold ArtinGalois.QuotientStokesForms.LinearConeReplacementOfHolomorphic
  intro hH0
  exact cyc2P_of4 (smoothClosedRayForm_of_holomorphic_smooth hH0) (gaussRay_of hC gaussInt_holds) (sideLin_of prismLinear_holds) he

end ArtinGaloisProofs.z6cyc2
