import Mathlib

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

theorem exists_isTranscendenceBasis_sum_elim {R A : Type} [Field R] [Field A] [Algebra R A] {ι : Type} (T : ι → A)
    (hT : AlgebraicIndependent R T) :
    ∃ (B : Type) (w : B → A), IsTranscendenceBasis R (Sum.elim T w) := by
  classical
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset (R := R) (s := Set.range T)
    (by exact hT.to_subtype_range)
  let e : ι ⊕ ↥(t \ Set.range T) ≃ t :=
    (Equiv.sumCongr (Equiv.ofInjective T hT.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumDiffSubset hst)
  refine ⟨↥(t \ Set.range T), Subtype.val, ?_⟩
  have hfun : Sum.elim T (Subtype.val : ↥(t \ Set.range T) → A) = (Subtype.val : t → A) ∘ e := by
    funext z
    rcases z with z | z
    · simp [e, Equiv.Set.sumDiffSubset_apply_inl]
    · simp [e, Equiv.Set.sumDiffSubset_apply_inr]
  rw [hfun]
  exact ht.comp_equiv e

theorem exists_algEquiv_conj_embeddings {k k' F : Type} [Field k] [Field k'] [Field F] [Algebra k k'] [Algebra k F]
    [IsAlgClosed k'] (hF : Algebra.trdeg k F < Cardinal.aleph0) (φ φ' : F →ₐ[k] k') {ι : Type}
    [Finite ι] (T : ι → k') (hT : AlgebraicIndependent φ.fieldRange T)
    (hT' : AlgebraicIndependent φ'.fieldRange T) :
    ∃ σ : k' ≃ₐ[k] k', (∀ j, σ (T j) = T j) ∧ ∀ a, σ (φ a) = φ' a := by
  classical
  set K := φ.fieldRange
  set K' := φ'.fieldRange
  let e0 : K ≃+* K' :=
    ((AlgEquiv.ofInjectiveField φ).symm.trans (AlgEquiv.ofInjectiveField φ')).toRingEquiv
  have he0 : ∀ a : F, e0 (AlgEquiv.ofInjectiveField φ a) = AlgEquiv.ofInjectiveField φ' a := by
    intro a
    exact congrArg (AlgEquiv.ofInjectiveField φ') ((AlgEquiv.ofInjectiveField φ).symm_apply_apply a)
  obtain ⟨B, w, hv⟩ := exists_isTranscendenceBasis_sum_elim T hT
  obtain ⟨B', w', hv'⟩ := exists_isTranscendenceBasis_sum_elim T hT'
  have h1 := hv.cardinalMk_eq_trdeg
  have h2 := hv'.cardinalMk_eq_trdeg
  have hK : Algebra.trdeg k K + Algebra.trdeg K k' = Algebra.trdeg k k' := trdeg_add_eq (A := k') k K
  have hK' : Algebra.trdeg k K' + Algebra.trdeg K' k' = Algebra.trdeg k k' := trdeg_add_eq (A := k') k K'
  have hFK : Algebra.trdeg k F = Algebra.trdeg k K := (AlgEquiv.ofInjectiveField φ).trdeg_eq
  have hFK' : Algebra.trdeg k F = Algebra.trdeg k K' := (AlgEquiv.ofInjectiveField φ').trdeg_eq
  have htr : Algebra.trdeg K k' = Algebra.trdeg K' k' := by
    have h := hK.trans hK'.symm
    rw [← hFK, ← hFK', add_comm, add_comm (Algebra.trdeg k F),
      Cardinal.add_right_inj_of_lt_aleph0 hF] at h
    exact h
  have hB : Cardinal.mk B = Cardinal.mk B' := by
    have h := h1.trans (htr.trans h2.symm)
    rw [← Cardinal.add_def, ← Cardinal.add_def, add_comm, add_comm (Cardinal.mk ι),
      Cardinal.add_right_inj_of_lt_aleph0 (Cardinal.lt_aleph0_of_finite ι)] at h
    exact h
  obtain ⟨eB⟩ := Cardinal.eq.1 hB
  let eι : ι ⊕ B ≃ ι ⊕ B' := Equiv.sumCongr (Equiv.refl ι) eB
  set v := Sum.elim T w with hvdef
  set v' := Sum.elim T w' with hv'def
  let S := Algebra.adjoin K (Set.range v)
  let R := Algebra.adjoin K' (Set.range v')
  let E : S ≃+* R := hv.1.aevalEquiv.symm.toRingEquiv.trans
    ((MvPolynomial.mapEquiv (σ := ι ⊕ B) e0).trans
      ((MvPolynomial.renameEquiv K' eι).toRingEquiv.trans hv'.1.aevalEquiv.toRingEquiv))
  have hE : ∀ p : MvPolynomial (ι ⊕ B) K, algebraMap R k' (E (hv.1.aevalEquiv p)) =
      MvPolynomial.aeval v' (MvPolynomial.rename eι (MvPolynomial.map (e0 : K →+* K') p)) := by
    intro p
    rw [← hv'.1.algebraMap_aevalEquiv]
    congr 1
    simp [E]
  have iS : IsAlgClosure S k' := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  have iR : IsAlgClosure R k' := IsAlgClosed.isAlgClosure_of_transcendence_basis v' hv'
  let σ0 : k' ≃+* k' := IsAlgClosure.equivOfEquiv k' k' E
  have hσ0 : ∀ s : S, σ0 (algebraMap S k' s) = algebraMap R k' (E s) := fun s =>
    IsAlgClosure.equivOfEquiv_algebraMap k' k' E s
  have hX : ∀ j, σ0 (T j) = T j := by
    intro j
    have h := hσ0 (hv.1.aevalEquiv (MvPolynomial.X (Sum.inl j)))
    rw [hv.1.algebraMap_aevalEquiv, hE] at h
    simpa [eι, v, v'] using h
  have hC : ∀ y : K, σ0 (y : k') = (e0 y : k') := by
    intro y
    have h := hσ0 (hv.1.aevalEquiv (MvPolynomial.C y))
    rw [hv.1.algebraMap_aevalEquiv, hE] at h
    simpa using h
  have hφ : ∀ a : F, σ0 (φ a) = φ' a := by
    intro a
    have h := hC (AlgEquiv.ofInjectiveField φ a)
    rw [he0] at h
    exact h
  refine ⟨AlgEquiv.ofRingEquiv (f := σ0) (fun c => ?_), hX, hφ⟩
  have := hφ (algebraMap k F c)
  rwa [AlgHom.commutes, AlgHom.commutes] at this

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
