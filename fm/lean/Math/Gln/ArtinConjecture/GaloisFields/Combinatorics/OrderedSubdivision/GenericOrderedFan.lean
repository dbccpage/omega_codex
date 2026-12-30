import Gln.ArtinConjecture.GaloisFields.Combinatorics.OrderedSubdivision.ConjugatedAction
import Gln.ArtinConjecture.GaloisFields.Topology.FanSubdivision.FanExistence
import Gln.ArtinConjecture.GaloisFields.Topology.FanSubdivision.BarycentricSubdivision
import Gln.ArtinConjecture.GaloisFields.Topology.FanSubdivision.Refinement

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.OrderedFanTransport
open ArtinGalois.OpenConeFanExistence ArtinGalois.OrderedFanSubdivision

theorem oFanGen_of (hF : ArtinGalois.TFan.FanExP) (hO : ArtinGalois.OrderedFanSubdivision.OrdSub) : ArtinGalois.OpenConeFanExistence.OFanGen := by
  intro E _ _ _ n b0 Ω G _ act 𝒱 hΩ hP hA
  let ϕ : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (b0.equiv (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (Equiv.refl _)).toContinuousLinearEquiv
  have hΩ' := openConeOfTuple_pull ϕ hΩ
  have hP' := rays_pull ϕ hP
  have hA' := adm_pull ϕ hA
  obtain ⟨F, hSF, hInv, hSub⟩ := hF (EuclideanSpace ℝ (Fin n)) (ϕ.symm ⁻¹' Ω) G (conjugatedAction₅ ϕ act) _ hΩ' hP' hA'
  obtain ⟨S', hS'⟩ := hO (EuclideanSpace ℝ (Fin n)) n (b0.map ϕ.toLinearEquiv) _ G (conjugatedAction₅ ϕ act) _ F hΩ' hSF hInv hSub
  exact ⟨_, good_pull ϕ b0 Ω act 𝒱 S' hS'⟩

end ArtinGaloisProofs.OrderedFanTransport

namespace ArtinGalois.OrderedFanSubdivision

theorem oFanGenJ_holds : ArtinGalois.OrderedFanSubdivision.OFanGenJ := by
  intro hK hO
  exact ArtinGaloisProofs.OrderedFanTransport.oFanGen_of (ArtinGalois.TFan.fanJoinP_holds hK ArtinGalois.TFan.barySub_holds ArtinGalois.TFan.refine_holds) hO

end ArtinGalois.OrderedFanSubdivision
