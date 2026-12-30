import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.FixedCompletion
set_option autoImplicit false
open NumberField
open LocalCorrespondence (lf)
noncomputable section

theorem ArtinGalois.CharacterRestrictionTraces.lift_holds : ArtinGalois.CharacterRestrictionTraces.Lift := by
  unfold ArtinGalois.CharacterRestrictionTraces.Lift
  intro E E' _ _ h w w' _ i i' e _ hi' he hii' g γ hg hγ
  letI := ArtinGalois.alg h
  obtain ⟨M, M', hLe, hb, -, -, hI⟩ := LocalCorrespondence.exAll' (lf w) (lf w') e
  have hσ : ∀ y : E', g.1.1 (ArtinGaloisProofs.e_conj.sig e y) = ArtinGaloisProofs.e_conj.sig e y := by
    intro y
    have h1 : ArtinGaloisProofs.e_conj.sig e y = i (y : DworkFamily.St.Qb) := by
      show e.b.symm (algebraMap (lf w').K (lf w').Kb (algebraMap E' (lf w').K y)) = _
      rw [← hi' y, hii', RingEquiv.symm_apply_apply]
    have h2 : γ (y : DworkFamily.St.Qb) = y := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ _ y.2
    rw [h1, ← hg, h2]
  have hfix := ArtinGaloisProofs.lift.fixes_completion_of_fixes_field e he g.1.1 hσ
  have hk : (M.θ g : CharactersWithLocalConditions.G) ∈ CharactersWithLocalConditions.Gal M'.pt.k := by
    rw [CharactersWithLocalConditions.Gal, IntermediateField.mem_fixingSubgroup_iff]
    intro a ha
    apply M.ι.injective
    rw [M.eq g a]
    have e1 : M.ι a = e.b.symm (M'.ι a) := by rw [← hb a, RingEquiv.symm_apply_apply]
    rw [e1, show M'.ι a = _ from M'.alg ⟨a, ha⟩, hfix]
  have hW : (M.θ g : CharactersWithLocalConditions.G) ∈ M'.pt.W := by
    rw [(WeilDeligneTheory.weil.sub _ _ hLe).1]
    exact ⟨(M.θ g).2, hk⟩
  refine ⟨M'.θ.symm ⟨_, hW⟩, (hI _ _).2 ?_⟩
  rw [MulEquiv.apply_symm_apply]
