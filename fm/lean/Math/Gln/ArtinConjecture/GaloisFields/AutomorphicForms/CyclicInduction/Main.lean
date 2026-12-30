import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.ArchimedeanUniqueness
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open ArtinGalois.Fam

theorem ArtinGalois.Fam.CuspidalInduction.notInvariantOfWeights_holds : ArtinGalois.Fam.CuspidalInduction.NotInvariantOfWeights := by
  unfold ArtinGalois.Fam.CuspidalInduction.NotInvariantOfWeights
  intro hTw hSmo B k L _ _ σ hσL hτ χ hχ hE hCj
  obtain ⟨τ, hτ⟩ := hτ
  obtain ⟨s, hs⟩ := ArtinGaloisProofs.CuspidalInduction.exists_restrict L σ hσL
  have hT := ((hTw L 1 χ hχ).2.2.2.2.2 σ s χ hs hχ hCj).1
  set e : L →+* ℂ := (B.iC.toRingHom.comp τ).comp (algebraMap L Qb) with he
  have hes : e.comp s.toRingHom = (B.iC.toRingHom.comp (τ.comp (σ : Qb →+* Qb))).comp (algebraMap L Qb) := by
    ext x
    simp [he, hs]
  have h1 : HasEmbeddingParameter e χ {(2 * k (τ.comp (σ : Qb →+* Qb)), 0)} := hT e _ (by rw [hes]; exact hE _)
  have h2 : HasEmbeddingParameter e χ {(2 * k τ, 0)} := hE τ
  rcases ArtinGaloisProofs.CuspidalInduction.archimedean_parameter_unique_up_to_sign hSmo χ hχ e _ _ h1 h2 with h | h
  · simp at h
    exact hτ h
  · simp at h
    exact hτ h

theorem ArtinGalois.Fam.CuspidalInduction.n_join_holds : ArtinGalois.Fam.CuspidalInduction.N_join := by
  unfold ArtinGalois.Fam.CuspidalInduction.N_join
  intro h1 h2 h3 h4
  unfold ArtinGalois.Fam.DescentsExistUnique.N_ind
  intro _ hIns _ hWt
  unfold ArtinGalois.Fam.DescentsExistUnique.CyclicInductionCuspFormExists
  intro B D A η hη K _ hMid hω
  obtain ⟨hTC, hFD, hTCL, hKL, hML, hCyc, ⟨σ, hσK, hσL, hσkF, hσω, hσcc⟩, η', hη'⟩ := h1 B D A K hMid hω
  let _ : NumberField ↥(K ⊔ A.Mt) := ⟨⟩
  have : IsTotallyComplex ↥(K ⊔ A.Mt) := hTCL
  obtain ⟨k, hk1, hk2, hk3, -⟩ := hWt B D A η hη
  obtain ⟨χ, hχ, hχE, hχW⟩ := h2 hIns B D A η hη k ⟨hk1, hk2⟩ (K ⊔ A.Mt) hML
  have hnc : ¬ IsGaloisConjugateForm σ χ χ := h3 hIns.tw hIns.smo B k (K ⊔ A.Mt) σ (fun x hx => hCyc.2.2.2.1 σ hσK x hx)
    (hk3 σ hσkF hσω hσcc) χ hχ hχE
  have hbc := hIns.bc K (K ⊔ A.Mt) hKL B.p σ η' B.fp.out hCyc hσK hσL hη'
  have hex := (hbc 1 one_pos).2.2.2 χ hχ hnc
  rw [Nat.mul_one] at hex
  obtain ⟨φ, hφ, hAI⟩ := hex
  exact ⟨φ, h4 hIns B D A η hη K hMid hω (K ⊔ A.Mt) rfl χ hχ hχW φ hφ hAI⟩
