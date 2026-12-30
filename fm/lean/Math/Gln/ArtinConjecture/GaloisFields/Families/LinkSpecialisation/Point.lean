import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.CompletedRing
import Gln.ArtinConjecture.GaloisFields.Families.LinkSpecialisation.PointFromCharpolyIdentity

set_option autoImplicit false

open scoped Classical NumberField Polynomial
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.IntegralLiftHeckePoint

theorem hatCore_of_matrix (hC : ArtinGaloisProofs.CompletedRingCrystallineJets.HatCore) : HatCore := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt d11 Q hQ hOk hRig hB82 Gm hImp ρ hLink K0 _ hK0 hSol
    T1 Sr _ _ _ _ sT sO u o t H1 hF2
  obtain ⟨Bh, _, ι, h, g, hinj, hcomp, ho, hid⟩ := hC p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt d11 Q hQ hOk
    hRig hB82 Gm hImp ρ hLink K0 hK0 hSol T1 Sr sT sO u o t H1 hF2
  refine ⟨Bh, inferInstance, ι, h, g, hinj, hcomp, ho, fun P hP hp f₁ f₂ h1 h2 φ hφ => ?_⟩
  obtain ⟨hmon, M, hM, hpow⟩ := hid P hP hp f₁ f₂ h1 h2 φ hφ
  refine ⟨hmon, ?_⟩
  rw [← hpow, pow_mul, charpoly_pow_eq_powerPolynomial, charpoly_pow_eq_powerPolynomial, hM]

end ArtinGaloisProofs.IntegralLiftHeckePoint

theorem ArtinGaloisProofs.CompletedRingCrystallineJets.charpolyPointOfCompletedRing_holds : ArtinGaloisProofs.CompletedRingCrystallineJets.CharpolyPointOfCompletedRing := by
  unfold ArtinGaloisProofs.CompletedRingCrystallineJets.CharpolyPointOfCompletedRing
  exact fun hC => ArtinGaloisProofs.IntegralLiftHeckePoint.pointX1_of_core (ArtinGaloisProofs.IntegralLiftHeckePoint.hatCore_of_matrix hC)
