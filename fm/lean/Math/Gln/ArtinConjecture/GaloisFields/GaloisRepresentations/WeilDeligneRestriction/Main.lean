import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligneRestriction.Mackey
import Gln.ArtinConjecture.GaloisFields.TraceFormula.EllipticTerms.Localization
import Gln.ArtinConjecture.GaloisFields.LocalFields.BoundedParameters.Main
set_option autoImplicit false
open NumberField
noncomputable section

theorem ArtinGalois.UnramifiedRestrictionExistence.localRestrictionStatement_holds : ArtinGalois.UnramifiedRestrictionExistence.LocalRestrictionOfBoundedConductor := by
  unfold ArtinGalois.UnramifiedRestrictionExistence.LocalRestrictionOfBoundedConductor ArtinGalois.TopFieldSteps.UniformLocalGaloisExtension
  intro hBdd hCond hUnr hRestrictionExistsSurjective hIns hFin _hTemp hLLC k _k' _L _K _ _ _ _ _hS _T Tw _hB _hd w _hw
  obtain ⟨a₀, ε₀, r₀, hL₀⟩ := hLLC.2.2.1
  have hiso : ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n),
      (r x n σ).Iso (r₀ x n σ) := fun a ε r h x n σ => hLLC.2.2.2.2.2.1 a ε r a₀ ε₀ r₀ h hL₀ x n σ
  by_cases hdeep : w ∈ Tw.Sd
  · obtain ⟨y, j, hN, hlift⟩ := hUnr (LocalCorrespondence.lf w) Tw.N Tw.prime.pos
    refine ⟨y, j, hN, 0, fun e _ t f hM a ε r hL σ hσ => ⟨hBdd a ε r hL k Tw e t f hM w σ hσ, ?_⟩⟩
    have hEll : ArtinGalois.EllipticPrimeRank.Ell e σ := ArtinGalois.EntirenessBoundedConductor.ellLocN_holds hIns.1 k f e w σ hσ.1 (hM.2.2.2.1 w hdeep) hσ
    have hB0 : ArtinGalois.BoundedStepLemmas.HasBoundedWeilImage (r₀ _ f.n σ) := hBdd a₀ ε₀ r₀ hL₀ k Tw e t f hM w σ hσ
    have key : ∀ (m : ℕ), m = Tw.N → ∀ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) m, ArtinGalois.EllipticPrimeRank.Ell e σ → ArtinGalois.BoundedStepLemmas.HasBoundedWeilImage (r₀ _ m σ) →
        ∃ V : LocalCorrespondence.WD y m, LocalCorrespondence.WD.IsRes j (r₀ _ m σ) V ∧ ArtinGalois.SupportRestrictionCharacters.IsSumOfCharacters V := by
      intro m hm σ hE hBd
      subst hm
      obtain ⟨y', j', χ, ϖ, hdeg, hϖ, hϖ', hInd, -⟩ :=
        hIns.2.2.2.2.2.1 a₀ ε₀ r₀ hL₀ (LocalCorrespondence.lf w) Tw.N e σ Tw.prime Tw.odd hE
      obtain ⟨U', hU'⟩ := hRestrictionExistsSurjective _ _ j _ (r₀ _ _ σ) (ArtinGalois.BoundedStepLemmas.boundedParameters_holds _ _ _ hBd)
      exact ⟨U', hU', ArtinGaloisProofs.locY.mackey j j' _ χ hInd hN (hlift y' j' ϖ hdeg hϖ hϖ')
        (fun w' => (hLLC.2.1.2.1 _ _ j w').exists) U' hU'⟩
    obtain ⟨V, hV, hV'⟩ := key f.n hM.1.1 σ hEll hB0
    exact ⟨V, ArtinGaloisProofs.locY.isRes_of_iso (hiso a ε r hL _ _ σ) hV, hV'⟩
  · obtain ⟨C, hC⟩ := hCond a₀ ε₀ r₀ hL₀ k Tw
    obtain ⟨y, j, -, -, hN, hF⟩ := hFin a₀ ε₀ r₀ hL₀ (LocalCorrespondence.lf w) (LocalCorrespondence.lf w) (ArtinGaloisProofs.locY.extRefl _) Tw.N C
    refine ⟨y, j, hN, 0, fun e _ t f hM a ε r hL σ hσ => ⟨hBdd a ε r hL k Tw e t f hM w σ hσ, ?_⟩⟩
    have hc : ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε₀ (r₀ _ f.n σ) ≤ C := by
      have := hC e t f hM w σ hσ
      rwa [if_neg hdeep, zero_add] at this
    have key : ∀ (m : ℕ), m = Tw.N → ∀ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) m, ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε₀ (r₀ _ m σ) ≤ C →
        ∃ V : LocalCorrespondence.WD y m, LocalCorrespondence.WD.IsRes j (r₀ _ m σ) V ∧ ArtinGalois.SupportRestrictionCharacters.IsSumOfCharacters V := by
      intro m hm σ hσc
      subst hm
      exact hF σ hσc
    obtain ⟨V, hV, hV'⟩ := key f.n hM.1.1 σ hc
    exact ⟨V, ArtinGaloisProofs.locY.isRes_of_iso (hiso a ε r hL _ _ σ) hV, hV'⟩
