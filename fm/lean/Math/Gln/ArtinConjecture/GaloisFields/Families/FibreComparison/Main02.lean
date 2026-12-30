import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.NilpotenceLargeLevel
import Gln.ArtinConjecture.GaloisFields.Families.FibreComparison.OpenPreimages
import Gln.ArtinConjecture.GaloisFields.Families.FibreComparison.TransportOfOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix
open scoped Classical
noncomputable section

theorem ArtinGalois.Fam.fibreMatchLargeLevel_holds : ArtinGalois.Fam.FibreMatchLargeLevel := by
  unfold ArtinGalois.Fam.FibreMatchLargeLevel
  intro h1 h2 _ h4 B D c W0 C _ hSp χ f0 hδ _ hEv hle _ I hI _ _ _ _ _ _ _ _ _ _
  obtain ⟨πU, hπ, htop⟩ := ArtinGaloisProofs.MatchesRestrictScalars.top h1 h2 h4 W0 C hSp
  refine ⟨πU, hπ, fun m => ?_⟩
  have ho := ArtinGaloisProofs.LevelZeroFibreOpenness.openI_comap_rangeRestrict hδ hEv hle I hI m
  obtain ⟨K, hK⟩ := htop 0 _ ho
  obtain ⟨hid, -⟩ := h4 B D c 0 _ ho
  obtain ⟨-, -, h7, -⟩ := h1
  obtain ⟨c7, hc7⟩ := h7 B D c W0 0 _ hid
  refine ⟨K + c7, fun c' hc R _ _ φR hQ => ?_⟩
  obtain ⟨hO, hsur, hker⟩ := hQ
  let φ : ArtinGalois.Fam.LevelWeightDiamondAlgebra D c 0 →+* R := φR.comp f0.rangeRestrict
  have hk : RingHom.ker φ = (I m).comap f0.rangeRestrict := by
    ext x; exact hker _
  have hs : Function.Surjective φ := hsur.comp f0.rangeRestrict_surjective
  let e : (ArtinGalois.Fam.LevelWeightDiamondAlgebra D c 0 ⧸ (I m).comap f0.rangeRestrict) ≃+* R :=
    (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hs)
  let σ : (ArtinGalois.Fam.LevelWeightDiamondAlgebra D c 0 ⧸ (I m).comap f0.rangeRestrict) ≃ₐ[c.O] R :=
    AlgEquiv.ofRingEquiv (f := e) (fun o => hO o)
  obtain ⟨ψT, ψU, hops, hM⟩ := ArtinGaloisProofs.LevelZeroFibreOpenness.at0_R (σ := σ) (φ := φ) C (fun _ => rfl) (hc7 c' (by omega))
    (hK c' (by omega))
  exact ⟨ψT, ψU, hops, hM⟩
