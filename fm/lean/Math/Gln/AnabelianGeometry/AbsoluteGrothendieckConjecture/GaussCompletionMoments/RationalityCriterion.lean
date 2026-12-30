import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.ReducedRepresentation

open MvPolynomial

noncomputable section

section RationalityDescent

variable {H : Type*} [Field H] [CharZero H]

theorem constants_incl (δ : Derivation ℤ H H) (C F : Subfield H) (hle : F ≤ C)
    (hC : ∀ x, x ∈ C ↔ δ x = 0) (L : Subfield H) (hL : ∀ x ∈ L, δ x ∈ L) (t : H) (htL : t ∈ L)
    (ht : δ t = 1) (f : H) (hf : f ∈ L) (R S : Polynomial F) (hRS : IsCoprime R S)
    (hS : S.Monic) (hfRS : f * Polynomial.aeval t S = Polynomial.aeval t R) :
    ∀ i, ((R.coeff i : F) : H) ∈ L ∧ ((S.coeff i : F) : H) ∈ L := by
  intro i
  have key := coeff_num_denom_mem_differential_subfield δ C hC L hL t htL ht f hf (R.map (Subfield.inclusion hle))
    (S.map (Subfield.inclusion hle)) (hRS.map (Polynomial.mapRingHom (Subfield.inclusion hle)))
    (hS.map _) (by rw [rationalityDescent_aeval_incl, rationalityDescent_aeval_incl]; exact hfRS) i
  rw [Polynomial.coeff_map, Polynomial.coeff_map] at key
  exact key

end RationalityDescent

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K] {d : ℕ}

theorem subfieldAdjoinFractions_of_frac (J : Set (Fin (d + 1))) (j : Fin (d + 1)) (f : GaussCompletion K d)
    (P Q : Polynomial (GaussCompletion K d)) (hP : ∀ i, P.coeff i ∈ omitVarsClosure K d J)
    (hQ : ∀ i, Q.coeff i ∈ omitVarsClosure K d J) (hQ0 : Q.eval (gaussCompletionVar K d j) ≠ 0)
    (hf : f * Q.eval (gaussCompletionVar K d j) = P.eval (gaussCompletionVar K d j)) :
    f ∈ subfieldAdjoinFractions (omitVarsClosureSubfield (K := K) (d := d) J) (gaussCompletionVar K d j) := by
  obtain ⟨p, rfl⟩ := exists_map_subtype_eq_of_coeff_mem₂ (omitVarsClosureSubfield (K := K) (d := d) J) P
    (fun i => (mem_ESub J _).mpr (hP i))
  obtain ⟨q, rfl⟩ := exists_map_subtype_eq_of_coeff_mem₂ (omitVarsClosureSubfield (K := K) (d := d) J) Q
    (fun i => (mem_ESub J _).mpr (hQ i))
  rw [eval_map_subtype_eq_aeval] at hQ0 hf
  rw [eval_map_subtype_eq_aeval] at hf
  exact ⟨p, q, hQ0, hf⟩

theorem frac_of_adj (J : Set (Fin (d + 1))) (j : Fin (d + 1)) (f : GaussCompletion K d)
    (hf : f ∈ subfieldAdjoinFractions (omitVarsClosureSubfield (K := K) (d := d) J) (gaussCompletionVar K d j)) :
    ∃ P Q : Polynomial (GaussCompletion K d), (∀ i, P.coeff i ∈ omitVarsClosure K d J) ∧
      (∀ i, Q.coeff i ∈ omitVarsClosure K d J) ∧ Q.eval (gaussCompletionVar K d j) ≠ 0 ∧
      f * Q.eval (gaussCompletionVar K d j) = P.eval (gaussCompletionVar K d j) := by
  obtain ⟨p, q, hq, e⟩ := hf
  refine ⟨p.map (omitVarsClosureSubfield J).subtype, q.map (omitVarsClosureSubfield J).subtype, fun i => ?_, fun i => ?_,
    ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact (mem_ESub J _).mp (p.coeff i).2
  · rw [Polynomial.coeff_map]
    exact (mem_ESub J _).mp (q.coeff i).2
  · rw [eval_map_subtype_eq_aeval]
    exact hq
  · rw [eval_map_subtype_eq_aeval, eval_map_subtype_eq_aeval]
    exact e

theorem mem_range_of_mem_omitVarsClosure_of_compl_eq_empty (hK : isDiscretelyValuedNorm K) (J : Set (Fin (d + 1))) (hJ : Jᶜ = ∅) (f : GaussCompletion K d)
    (hf : f ∈ omitVarsClosure K d J) : f ∈ Set.range (toGaussCompletion K d) := by
  have hmem : ∀ j, j ∈ J := by
    intro j
    by_contra hj
    have : j ∈ Jᶜ := hj
    rw [hJ] at this
    exact this
  obtain ⟨c, hc⟩ := exists_const_of_forall_gaussCompletionPderiv_eq_zero hK f (fun j => gaussCompletionPderiv_eq_zero_of_mem_E J j (hmem j) f hf)
  exact ⟨algebraMap K _ c, hc.symm⟩

theorem reduced_repr_coeff_mem_ratFunc (hK : isDiscretelyValuedNorm K) (J : Set (Fin (d + 1))) (l : Fin (d + 1)) (hl : l ∉ J)
    (ih : ∀ g : GaussCompletion K d, g ∈ omitVarsClosure K d (J ∪ {l}) →
      (∀ j, j ∉ J ∪ {l} → ∃ P Q : Polynomial (GaussCompletion K d),
        (∀ i, P.coeff i ∈ omitVarsClosure K d ((J ∪ {l}) ∪ {j})) ∧
        (∀ i, Q.coeff i ∈ omitVarsClosure K d ((J ∪ {l}) ∪ {j})) ∧
        Q.eval (gaussCompletionVar K d j) ≠ 0 ∧ g * Q.eval (gaussCompletionVar K d j) = P.eval (gaussCompletionVar K d j)) →
      g ∈ Set.range (toGaussCompletion K d))
    (f : GaussCompletion K d)
    (h : ∀ j, j ∉ J → ∃ P Q : Polynomial (GaussCompletion K d),
      (∀ i, P.coeff i ∈ omitVarsClosure K d (J ∪ {j})) ∧ (∀ i, Q.coeff i ∈ omitVarsClosure K d (J ∪ {j})) ∧
      Q.eval (gaussCompletionVar K d j) ≠ 0 ∧ f * Q.eval (gaussCompletionVar K d j) = P.eval (gaussCompletionVar K d j)) :
    f ∈ Set.range (toGaussCompletion K d) := by
  have hlJ : l ∈ J ∪ {l} := Or.inr rfl
  obtain ⟨P, Q, hP, hQ, hQ0, hfPQ⟩ := h l hl
  obtain ⟨R, S, hRS, hS, hfRS⟩ := exists_reduced_representation_omittedVars (J ∪ {l}) l hlJ f P Q hP hQ hQ0 hfPQ
  have hle : omitVarsClosureSubfield (K := K) (d := d) (J ∪ {l}) ≤ omitVarsClosureSubfield (K := K) (d := d) {l} := by
    intro x hx
    rw [mem_ESub] at hx ⊢
    exact omitVarsClosure_anti (Set.subset_union_right) hx
  have hC : ∀ x, x ∈ omitVarsClosureSubfield (K := K) (d := d) {l} ↔ derivationOfAddLeibniz (gaussCompletionPderiv K d l) (gaussCompletionPderiv_add l) (gaussCompletionPderiv_mul l) x = 0 := by
    intro x
    rw [mem_ESub, ← ker_gaussCompletionPderiv_eq_omitVarsClosure hK, derivationOfAddLeibniz_apply]
    simp
  have hcoef : ∀ j, j ∉ J ∪ {l} → ∀ i,
      ((R.coeff i : omitVarsClosureSubfield (K := K) (d := d) (J ∪ {l})) : GaussCompletion K d) ∈
        subfieldAdjoinFractions (omitVarsClosureSubfield (K := K) (d := d) (J ∪ {j})) (gaussCompletionVar K d j) ∧
      ((S.coeff i : omitVarsClosureSubfield (K := K) (d := d) (J ∪ {l})) : GaussCompletion K d) ∈
        subfieldAdjoinFractions (omitVarsClosureSubfield (K := K) (d := d) (J ∪ {j})) (gaussCompletionVar K d j) := by
    intro j hj i
    have hjJ : j ∉ J := fun h' => hj (Or.inl h')
    have hjl : j ≠ l := fun h' => hj (Or.inr h')
    have hlj : l ∉ J ∪ {j} := by
      rintro (h' | h')
      · exact hl h'
      · exact hjl (Set.mem_singleton_iff.mp h').symm
    have hF : ∀ x ∈ omitVarsClosureSubfield (K := K) (d := d) (J ∪ {j}),
        derivationOfAddLeibniz (gaussCompletionPderiv K d l) (gaussCompletionPderiv_add l) (gaussCompletionPderiv_mul l) x ∈ omitVarsClosureSubfield (K := K) (d := d) (J ∪ {j}) :=
      fun x hx => (mem_ESub _ _).mpr (gaussCompletionPderiv_mem_E _ l x ((mem_ESub _ x).mp hx))
    have htj : derivationOfAddLeibniz (gaussCompletionPderiv K d l) (gaussCompletionPderiv_add l) (gaussCompletionPderiv_mul l) (gaussCompletionVar K d j) = 0 := by
      rw [derivationOfAddLeibniz_apply, gaussCompletionPderiv_th, if_neg hjl]
    have hstab := subfieldAdjoinFractions_stable (H := GaussCompletion K d) (omitVarsClosureSubfield (K := K) (d := d) (J ∪ {j}))
      (derivationOfAddLeibniz (gaussCompletionPderiv K d l) (gaussCompletionPderiv_add l) (gaussCompletionPderiv_mul l)) hF _ htj
    have htl : gaussCompletionVar K d l ∈ subfieldAdjoinFractions (omitVarsClosureSubfield (K := K) (d := d) (J ∪ {j})) (gaussCompletionVar K d j) := by
      have hm : gaussCompletionVar K d l ∈ omitVarsClosureSubfield (K := K) (d := d) (J ∪ {j}) :=
        (mem_ESub _ _).mpr (gaussCompletionVar_mem_E _ l hlj)
      refine ⟨Polynomial.C ⟨_, hm⟩, 1, by simp, ?_⟩
      rw [map_one, mul_one, Polynomial.aeval_C]
      rfl
    have hδl : derivationOfAddLeibniz (gaussCompletionPderiv K d l) (gaussCompletionPderiv_add l) (gaussCompletionPderiv_mul l) (gaussCompletionVar K d l) = 1 := by
      rw [derivationOfAddLeibniz_apply, gaussCompletionPderiv_th, if_pos rfl]
    obtain ⟨P₁, Q₁, hP₁, hQ₁, hQ₁0, hf₁⟩ := h j hjJ
    have hfL := subfieldAdjoinFractions_of_frac (J ∪ {j}) j f P₁ Q₁ hP₁ hQ₁ hQ₁0 hf₁
    have : CharZero (GaussCompletion K d) := (RingHom.charZero_iff (gaussCompletionConst K d).injective).mp inferInstance
    exact constants_incl (H := GaussCompletion K d)
      (derivationOfAddLeibniz (gaussCompletionPderiv K d l) (gaussCompletionPderiv_add l) (gaussCompletionPderiv_mul l)) (omitVarsClosureSubfield (K := K) (d := d) {l})
      _ hle hC _ hstab (gaussCompletionVar K d l) htl hδl f hfL R S hRS hS hfRS i
  have hrange : ∀ c : omitVarsClosureSubfield (K := K) (d := d) (J ∪ {l}),
      (∀ j, j ∉ J ∪ {l} → (c : GaussCompletion K d) ∈
        subfieldAdjoinFractions (omitVarsClosureSubfield (K := K) (d := d) (J ∪ {j})) (gaussCompletionVar K d j)) →
      (c : GaussCompletion K d) ∈ Set.range (toGaussCompletion K d) := by
    intro c hc
    have hcE : (c : GaussCompletion K d) ∈ omitVarsClosure K d (J ∪ {l}) := (mem_ESub _ _).mp c.2
    apply ih c hcE
    intro j hj
    have hjl : j ≠ l := fun h' => hj (Or.inr h')
    have hlj : l ∉ J ∪ {j} := by
      rintro (h' | h')
      · exact hl h'
      · exact hjl (Set.mem_singleton_iff.mp h').symm
    obtain ⟨P₂, Q₂, hP₂, hQ₂, hQ₂0, hc₂⟩ := frac_of_adj _ j _ (hc j hj)
    have h0 : gaussCompletionPderiv K d l c = 0 := gaussCompletionPderiv_eq_zero_of_mem_E _ l hlJ _ hcE
    obtain ⟨P₃, Q₃, hP₃, hQ₃, hQ₃0, hc₃⟩ := exists_quotient_rep_coeff_mem_omitVarsClosure_union hK (J ∪ {j}) j l (Or.inr rfl) hlj
      hjl c P₂ Q₂ hP₂ hQ₂ hQ₂0 hc₂ h0
    rw [Set.union_right_comm] at hP₃ hQ₃
    exact ⟨P₃, Q₃, hP₃, hQ₃, hQ₃0, hc₃⟩
  have hS0 : Polynomial.aeval (gaussCompletionVar K d l) S ≠ 0 := fun h0 =>
    hS.ne_zero (gaussCompletionVar_transcendental_omittedVars (J ∪ {l}) l hlJ S h0)
  have hsub : ∀ p : Polynomial (omitVarsClosureSubfield (K := K) (d := d) (J ∪ {l})),
      (∀ i, ((p.coeff i : omitVarsClosureSubfield (K := K) (d := d) (J ∪ {l})) : GaussCompletion K d) ∈
        Set.range (toGaussCompletion K d)) →
      Polynomial.aeval (gaussCompletionVar K d l) p ∈ (toGaussCompletion K d).fieldRange := by
    intro p hp
    refine aeval_mem_subfield_of_coeff_mem _ _ _ ?_ p fun i => ?_
    · exact RingHom.mem_fieldRange.mpr ⟨_, rfl⟩
    · obtain ⟨y, hy⟩ := hp i
      exact RingHom.mem_fieldRange.mpr ⟨y, hy⟩
  have hRm := hsub R fun i => hrange _ fun j hj => (hcoef j hj i).1
  have hSm := hsub S fun i => hrange _ fun j hj => (hcoef j hj i).2
  have hfe : f = Polynomial.aeval (gaussCompletionVar K d l) R / Polynomial.aeval (gaussCompletionVar K d l) S :=
    eq_div_of_mul_eq hS0 hfRS
  have hfm : f ∈ (toGaussCompletion K d).fieldRange := by
    rw [hfe]
    exact Subfield.div_mem _ hRm hSm
  obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp hfm
  exact ⟨y, hy⟩

theorem rationalOfSeparatelyRational_ind (hK : isDiscretelyValuedNorm K) (J : Set (Fin (d + 1))) (f : GaussCompletion K d)
    (hf : f ∈ omitVarsClosure K d J)
    (h : ∀ j, j ∉ J → ∃ P Q : Polynomial (GaussCompletion K d),
      (∀ i, P.coeff i ∈ omitVarsClosure K d (J ∪ {j})) ∧ (∀ i, Q.coeff i ∈ omitVarsClosure K d (J ∪ {j})) ∧
      Q.eval (gaussCompletionVar K d j) ≠ 0 ∧ f * Q.eval (gaussCompletionVar K d j) = P.eval (gaussCompletionVar K d j)) :
    f ∈ Set.range (toGaussCompletion K d) := by
  classical
  suffices key : ∀ s : Finset (Fin (d + 1)), ∀ J : Set (Fin (d + 1)), Jᶜ = ↑s →
      ∀ f : GaussCompletion K d, f ∈ omitVarsClosure K d J →
      (∀ j, j ∉ J → ∃ P Q : Polynomial (GaussCompletion K d),
        (∀ i, P.coeff i ∈ omitVarsClosure K d (J ∪ {j})) ∧ (∀ i, Q.coeff i ∈ omitVarsClosure K d (J ∪ {j})) ∧
        Q.eval (gaussCompletionVar K d j) ≠ 0 ∧ f * Q.eval (gaussCompletionVar K d j) = P.eval (gaussCompletionVar K d j)) →
      f ∈ Set.range (toGaussCompletion K d) by
    exact key (Set.toFinite Jᶜ).toFinset J (Set.Finite.coe_toFinset _).symm f hf h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro J hJ f hf _
    exact mem_range_of_mem_omitVarsClosure_of_compl_eq_empty hK J (by rw [hJ, Finset.coe_empty]) f hf
  | insert l s hls ih =>
    intro J hJ f _ h
    have hl : l ∉ J := by
      intro h'
      have : l ∈ Jᶜ := by rw [hJ]; simp
      exact this h'
    have hJ' : (J ∪ {l})ᶜ = ↑s := by
      ext x
      have hx : x ∉ J ↔ x = l ∨ x ∈ s := by
        have := Set.ext_iff.mp hJ x
        simpa using this
      simp only [Set.compl_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
        Finset.mem_coe]
      rw [hx]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h1 h2
        · exact h1
      · intro h1
        exact ⟨Or.inr h1, fun e => hls (e ▸ h1)⟩
    exact reduced_repr_coeff_mem_ratFunc hK J l hl (fun g hg hg' => ih (J ∪ {l}) hJ' g hg hg') f h

theorem rationalOfSeparatelyRational_var (hK : isDiscretelyValuedNorm K) (f : GaussCompletion K d)
    (h : ∀ j : Fin (d + 1), ∃ P Q : Polynomial (GaussCompletion K d),
      (∀ i, P.coeff i ∈ omitVarsClosure K d {j}) ∧ (∀ i, Q.coeff i ∈ omitVarsClosure K d {j}) ∧
      Q.eval (gaussCompletionVar K d j) ≠ 0 ∧ f * Q.eval (gaussCompletionVar K d j) = P.eval (gaussCompletionVar K d j)) :
    f ∈ Set.range (toGaussCompletion K d) := by
  refine rationalOfSeparatelyRational_ind hK ∅ f (by rw [omitVarsClosure_empty]; trivial) fun j _ => ?_
  rw [Set.empty_union]
  exact h j

end
