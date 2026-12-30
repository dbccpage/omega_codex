import Gln.ArtinConjecture.GaloisFields.Families.ClassicalForms.InfinitesimalCharacter
set_option autoImplicit false
open NumberField Filter
noncomputable section

theorem ArtinGalois.ZZ.datumFormWeightsOfExtra_holds : ArtinGalois.ZZ.DatumFormWeightsOfExtra := by
  unfold ArtinGalois.ZZ.DatumFormWeightsOfExtra ArtinGalois.ZZ.DatumFormWeights
  intro _ hFIn J D n χ φ π hF hm hOf
  obtain ⟨pos, cusp, odd, sph, k, inf, rfl⟩ := hOf
  obtain ⟨P, hU, hL⟩ := RamanujanSelberg.down D.K ⟨D.N, pos, φ, cusp⟩
  have hb : ∀ σ, P.inf σ = ArtinGaloisProofs.BasicWeightAtInfinity.bw J.b J.κ D.N :=
    ArtinGaloisProofs.BasicWeightAtInfinity.infinitesimalCharacter_eq_basicWeight hFIn.2.1 χ hm n hF sph P hU hL
  have hk : ∀ σ, k σ = Finset.univ.image fun i : Fin D.N => (J.κ : ℤ) * ((J.b : ℤ) - i.val) := by
    intro σ
    obtain ⟨ψ, hψ, hae, hI⟩ := inf σ
    have e := ArtinGaloisProofs.CuspFormFixedVector.inf_eq ⟨D.N, pos, φ, cusp⟩ sph P hL hψ hae hI
    rw [hb] at e
    exact ArtinGaloisProofs.BasicWeightAtInfinity.fin_of _ _ e.symm
  exact ⟨rfl, rfl, fun g => hk _⟩
