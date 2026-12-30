import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.ConductorIndependence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.BoundedRestriction
import Gln.ArtinConjecture.GaloisFields.LocalFields.BoundedParameters.Main
import Gln.ArtinConjecture.GaloisFields.TraceFormula.EllipticTerms.Localization
set_option autoImplicit false
open NumberField
noncomputable section

theorem ArtinGalois.TopFieldLocalInputs.locConsR2_holds : ArtinGalois.TopFieldLocalInputs.LocConsR2 := by
  unfold ArtinGalois.TopFieldLocalInputs.LocConsR2 ArtinGalois.DeepLocalFacts.LocConsR ArtinGalois.TopFieldSupport.LocCons
  intro hLLC hDR hLB hCS hIns htemperedMember hCRL hCRU k k' L K _ _ _ _ hS T Tw hB hd K'' _ h
  letI := ArtinGalois.alg h
  intro u hu j hj
  obtain ⟨a0, ε0, r0, h0⟩ := hLLC.2.2.1
  have hSan := hLLC.2.1
  obtain ⟨C1, hC1⟩ := hCRU a0 ε0 r0 h0 k K'' h u j hj
  obtain ⟨C2, hC2⟩ := hCS a0 ε0 r0 h0 k Tw
  refine ⟨C1 + u.asIdeal.ramificationIdx (𝓞 k) * C2, fun M => ?_⟩
  obtain ⟨e₁, he₁⟩ := hDR a0 ε0 r0 h0 (LocalCorrespondence.lf (u.under (𝓞 k))) (LocalCorrespondence.lf u) j Tw.N Tw.prime Tw.odd M
  have key : ∀ e ≥ e₁, ∀ (n : ℕ), n = Tw.N → ∀ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf (u.under (𝓞 k))) n, ArtinGalois.EllipticPrimeRank.Ell e σ →
      ∀ U : LocalCorrespondence.WD (LocalCorrespondence.lf u) n, ArtinGalois.SupportRestrictionCharacters.IsResS j (r0 _ n σ) U → ArtinGalois.SupportRestrictionCharacters.IsSumOfCharacters U →
      ∀ {ι : Type} [Fintype ι] (d : ι → ℕ) (Us : ∀ i, LocalCorrespondence.WD (LocalCorrespondence.lf u) (d i)) (s : ι → ℂ),
        LocalCorrespondence.WD.IsSum Us s U → ∀ i, 0 < d i → M ≤ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε0 (Us i) := by
    intro e he n hn
    subst hn
    exact he₁ e he
  refine ⟨e₁, fun e he t f hMem a ε r hL σ hLoc m U hm hRes hSum => ?_⟩
  subst hm
  change ArtinGalois.SupportRestrictionCharacters.IsResS j (r _ f.n σ) U at hRes
  have hIso : LocalCorrespondence.WD.Iso (r0 _ f.n σ) (r _ f.n σ) := hLLC.2.2.2.2.2.1 a0 ε0 r0 a ε r h0 hL _ _ σ
  have hRes0 : ArtinGalois.SupportRestrictionCharacters.IsResS j (r0 _ f.n σ) U := ArtinGaloisProofs.locCons.isRestriction_of_iso hRes hIso
  have hBV := hLB a ε r hL k Tw e t f hMem (u.under (𝓞 k)) σ hLoc
  have hBV0 := hLB a0 ε0 r0 h0 k Tw e t f hMem (u.under (𝓞 k)) σ hLoc
  have hBU : ArtinGalois.BoundedStepLemmas.HasBoundedWeilImage U := ArtinGaloisProofs.locCons.bdd_res hBV (fun w' => (hSan.2.1 _ _ j w').exists) hRes
  have hUN := ArtinGalois.BoundedStepLemmas.boundedParameters_holds _ _ U hBU
  have hVN := ArtinGalois.BoundedStepLemmas.boundedParameters_holds _ _ _ hBV0
  refine ⟨hBU, ?_, ?_⟩
  · have h1 := hC1 f.n (r0 _ f.n σ) U hVN hUN hRes0
    have h2 := hC2 e t f hMem (u.under (𝓞 k)) σ hLoc
    rw [ArtinGaloisProofs.locCons.conductorExponent_eq_of_isLocalLanglands hLLC hL h0 U]
    have h3 := Nat.mul_le_mul_left (u.asIdeal.ramificationIdx (𝓞 k)) h2
    split_ifs at h2 h3 ⊢ <;> nlinarith
  · intro hdeep ι _ d Us s hSum' i hi
    rw [ArtinGaloisProofs.locCons.conductorExponent_eq_of_isLocalLanglands hLLC hL h0 (Us i)]
    have hEl := ArtinGalois.EntirenessBoundedConductor.ellLocN_holds hIns.1 k f e _ σ hLoc.1 (hMem.2.2.2.1 _ hdeep) hLoc
    exact key e he f.n hMem.1.1 σ hEl U hRes0 hSum d Us s hSum' i hi
