import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.SphericalWhittakerModel
set_option autoImplicit false
noncomputable section
open ArtinGaloisProofs.NormalisedSphericalWhittaker

theorem ArtinGalois.AutomorphicHeckeAnalysis.Uw.normalisedSphericalWhittakerExists_holds : ArtinGalois.AutomorphicHeckeAnalysis.Uw.NormalisedSphericalWhittakerExists := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Uw.NormalisedSphericalWhittakerExists
  intro k _ _ Tw n i τ w ψ hN hw h0 h1
  have hc := psi_cont ψ h0
  have hU : SymplecticTransfer.Unram w ψ := ⟨h0, h1⟩
  by_cases hex : ∃ (φ₀ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1)),
      ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces.IsFormOfMember τ φ₀ ∧ ArtinGalois.Aut.Loc w φ₀ σ
  · obtain ⟨φs, σs, ⟨hφs, hMs⟩, hLs⟩ := hex
    obtain ⟨W, hW, hW1, hK⟩ := exists_spherical_mem_whittakerModel (Nat.succ_pos _) hφs (hMs.2.2.1 ⟨w, hw⟩) hLs ψ hc hU
    refine ⟨W, hW1, hK, fun φ₀ σ hM₀ hL₀ => ?_⟩
    obtain ⟨hφ₀, hM₀⟩ := hM₀
    have hL' : ArtinGalois.Aut.Loc w φs σ :=
      loc_swap hφs.ne Tw.S (fun u hu => τ.1 ⟨u, hu⟩) (fun u hu => hM₀.2.2.1 ⟨u, hu⟩)
        (fun u hu => hMs.2.2.1 ⟨u, hu⟩) hL₀
    exact mem_Wh_of_iso (ArtinGaloisProofs.FormLocalComponentsFinite.loc_uniq (Nat.succ_pos _) hLs hL') hW
  · exact ⟨fun _ => 1, rfl, fun _ _ _ => rfl, fun φ₀ σ hM hL => (hex ⟨φ₀, σ, hM, hL⟩).elim⟩
