import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedCompatibility.CrystallineAboveP
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.SphericalForms
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.UnipotentCharpolySatake
open NumberField Filter
open LocalCorrespondence (lf)

theorem loc_transfer {F : Type} [Field F] [NumberField F] {n : ℕ} {v : RamanujanSelberg.Pl F} {φ χ : RamanujanSelberg.G F n → ℂ}
    {σ : LocalCorrespondence.Irr (lf v) n} (hσ : ArtinGalois.Aut.Loc v φ σ) (hχ : χ ≠ 0) (hs : ArtinGalois.Aut.Sph χ)
    (hu : ∀ᶠ u in cofinite, ∀ b, RamanujanSelberg.Sat u φ b → RamanujanSelberg.Sat u χ b) : ArtinGalois.Aut.Loc v χ σ := by
  obtain ⟨hsφ, T, hT, hE, hY⟩ := hσ
  refine ⟨hs, T, hT, hE, fun y hy => ⟨(hY y hy).1, ?_⟩⟩
  filter_upwards [(hY y hy).2, hu, hsφ] with u h1 h2 h3 a ha
  obtain ⟨b, hb⟩ := h3
  have e : a = b := ArtinGaloisProofs.e_tw.sat_unique hχ ha (h2 b hb)
  subst e
  exact h1 a hb

theorem iso_refl {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) : LocalCorrespondence.WD.Iso V V :=
  ⟨1, by simp, fun w => by simp⟩

theorem spSph : ArtinGalois.AutomorphyLiftingGlobalData.SphericalVectorCuspForm := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.SphericalVectorCuspForm
  intro F _ _ n φ v a _ _ _ hs
  obtain ⟨ψ, hψ, h0, hv⟩ := hs
  obtain ⟨χ, hc, hχ, hu⟩ := ArtinGaloisProofs.b1_b91.exists_spherical_cuspForm_of_mem_span hψ h0 hv
  exact ⟨χ, hc, hu, hχ⟩

end ArtinGaloisProofs.UnipotentCharpolySatake
