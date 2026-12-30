import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConductorBounds.EllipticComponentLevel
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open scoped Classical

theorem ArtinGalois.LevelConductorBound.conductorBoundOfLevel_holds : ArtinGalois.LevelConductorBound.ConductorBoundOfLevel := by
  unfold ArtinGalois.LevelConductorBound.ConductorBoundOfLevel ArtinGalois.DeepLocalFacts.MemberConductorBound
  intro hCF hSL hLC hE a ε r hL k _ _ Tw
  obtain ⟨C₀, hC₀⟩ := hLC Tw.N
  have he1 : 1 ≤ Tw.e₀ := le_trans Tw.prime.one_lt.le Tw.e0
  refine ⟨C₀ * Tw.e₀, fun e t f hm v σ hσ => ?_⟩
  have hf : ArtinGalois.Aut.Sph f.φ := hm.1.2.2.1
  obtain ⟨⟨σ₀, hσ₀, hg₀⟩, hiso⟩ := (hCF a ε r hL k f hf).1 v
  have hgen : σ.Generic := ArtinGaloisProofs.condS.gen_iso (hiso σ₀ σ hσ₀ hσ) hg₀
  have hN : f.n = Tw.N := hm.1.1
  by_cases hd : v ∈ Tw.Sd
  · rw [if_pos hd]
    have h1 := ArtinGaloisProofs.condS.deep hSL hE hL e v f hf (hm.2.2.2.1 v hd) σ hσ
      (by rw [hN]; exact Tw.prime.two_le) (by rw [hN]; exact Tw.odd)
    calc _ ≤ e * f.n := h1
      _ = Tw.N * e := by rw [hN, mul_comm]
      _ ≤ _ := Nat.le_add_right _ _
  · rw [if_neg hd, zero_add]
    have key : ∀ (n : ℕ) (hn : n = Tw.N) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n), σ.Generic → ∀ l : ℕ,
        (∃ y : σ.V, y ≠ 0 ∧ ∀ g : (LocalCorrespondence.lf v).G n,
          (∀ i j, Valued.v ((g.val - 1) i j) ≤ WithZero.exp (-(l + 1 : ℤ))) → σ.π g y = y) →
        ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (r _ n σ) ≤ C₀ * (l + 1) := by
      intro n hn
      subst hn
      exact fun σ hg l hy => hC₀ a ε r hL _ σ l hg hy
    have hlt : ∀ l : ℕ, WithZero.exp (-(l + 1 : ℤ)) < 1 := fun l => by
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    by_cases hsf : v ∈ Tw.Sf
    · obtain ⟨hcl, -⟩ := hm.2.2.2.2 v hsf
      obtain ⟨ϖ, φ', hϖ, hspan, h0, hK⟩ := hcl
      have hsp := ArtinGaloisProofs.TensorFunctionalEquation.mem_formSpace_of_inSpan ArtinGalois.BaseChangeLemmaOfInputs.sphericalCuspFormTranslateClaim_holds f hf hspan
      have hfix : ∀ g : GL (Fin f.n) (v.adicCompletion k),
          (∀ i j, Valued.v (((g : Matrix (Fin f.n) (Fin f.n) (v.adicCompletion k)) - 1) i j) ≤
            WithZero.exp (-((Tw.e₀ - 1 : ℕ) + 1 : ℤ))) → ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding v g) = φ' h := by
        intro g hg h
        refine hK g (ArtinGaloisProofs.condS.mem_integralGL_of_congr_one v g fun i j => lt_of_le_of_lt (hg i j) (hlt _)) (fun i j _ => ?_) h
        rw [ArtinGaloisProofs.condS.v_pow v ϖ hϖ]
        have := hg i j
        rw [Matrix.sub_apply, Matrix.one_apply] at this
        have hc : (-((Tw.e₀ - 1 : ℕ) + 1 : ℤ)) = -(Tw.e₀ : ℤ) := by
          rw [Nat.cast_sub he1]; ring
        rw [hc] at this
        convert this using 3
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      have h2 := key f.n hN σ hgen (Tw.e₀ - 1) (ArtinGaloisProofs.condS.exists_fixed_vector_local_component hSL f v σ hσ hsp h0 (Tw.e₀ - 1) hfix)
      calc _ ≤ C₀ * (Tw.e₀ - 1 + 1) := h2
        _ = C₀ * Tw.e₀ := by rw [Nat.sub_add_cancel he1]
    · have hvS : v ∉ Tw.S := by simp [ArtinGalois.FieldTowers.Tower.S, hd, hsf]
      have hsat := (hm.2.2.1 ⟨v, hvS⟩).2.1
      have hsp : f.φ ∈ ArtinGalois.Aut.SatakeSpan f.φ := by
        have := ArtinGalois.BaseChangeLemmaOfInputs.sphericalCuspFormTranslateClaim_holds k f.n f.φ 1 hf f.cusp
        simpa using this
      have hfix : ∀ g : GL (Fin f.n) (v.adicCompletion k),
          (∀ i j, Valued.v (((g : Matrix (Fin f.n) (Fin f.n) (v.adicCompletion k)) - 1) i j) ≤
            WithZero.exp (-((0 : ℕ) + 1 : ℤ))) → ∀ h, f.φ (h * RamanujanSelberg.finitePlaceEmbedding v g) = f.φ h :=
        fun g hg h => hsat g (ArtinGaloisProofs.condS.mem_integralGL_of_congr_one v g fun i j => lt_of_le_of_lt (hg i j) (hlt 0)) h
      have h2 := key f.n hN σ hgen 0 (ArtinGaloisProofs.condS.exists_fixed_vector_local_component hSL f v σ hσ hsp f.cusp.ne 0 hfix)
      calc _ ≤ C₀ * (0 + 1) := h2
        _ ≤ C₀ * Tw.e₀ := Nat.mul_le_mul_left _ (by omega)
