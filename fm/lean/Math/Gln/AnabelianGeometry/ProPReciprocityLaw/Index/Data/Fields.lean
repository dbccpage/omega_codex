import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Index.Package
open Filter Set ProP.Count
open AlgebraicIndependent (matroid)

variable {S T X : Set ℂ} {c : ℂ} {τ : ℂ ≃+* ℂ}

theorem algebraicOver_eq_closure (S : Set ℂ) : algebraicOver S = (matroid ℚ ℂ).closure S := by
  rw [AlgebraicIndependent.matroid_closure_eq]
  exact Set.ext fun _ => IntermediateField.isAlgebraic_adjoin_iff

theorem subset_algebraicOver : S ⊆ algebraicOver S :=
  algebraicOver_eq_closure S ▸ Matroid.subset_closure _ _ (subset_univ _)

theorem algebraicOver_subset (h : S ⊆ algebraicOver T) : algebraicOver S ⊆ algebraicOver T := by
  simp only [algebraicOver_eq_closure] at h ⊢
  exact Matroid.closure_subset_closure_of_subset_closure h

theorem algebraicOver_mono (h : S ⊆ T) : algebraicOver S ⊆ algebraicOver T :=
  algebraicOver_subset (h.trans subset_algebraicOver)

theorem isAlgebraic_apply {K L : Type} [Field K] [Field L] [Algebra K L] (f : ℂ →+* L)
    (h : ∀ s ∈ S, IsAlgebraic K (f s)) (hc : c ∈ algebraicOver S) : IsAlgebraic K (f c) := by
  let E := algebraicClosure K L
  have le : (IntermediateField.adjoin ℚ S).toSubfield ≤ E.toSubfield.comap f :=
    IntermediateField.adjoin_le_subfield _ _ (range_subset_iff.2 (SubfieldClass.ratCast_mem _))
      fun s hs => mem_algebraicClosure_iff.2 (h s hs)
  let i : IntermediateField.adjoin ℚ S →+* E := f.restrict _ _ fun _ h => le h
  exact (IsAlgebraic.ringHom_of_comp_eq i f hc i.injective rfl).restrictScalars K

theorem algebraicOver_empty : algebraicOver ∅ = {c | IsAlgebraic ℚ c} :=
  Set.ext fun _ => ⟨isAlgebraic_apply (.id ℂ) nofun, fun h => IsAlgebraic.tower_top _ h⟩

theorem image_subset_algebraicOver (hX : X ⊆ algebraicOver S) (h : τ '' S ⊆ algebraicOver T) :
    τ '' X ⊆ algebraicOver T :=
  image_subset_iff.2 fun _ hc => isAlgebraic_apply τ.toRingHom (fun s hs => h ⟨s, hs, rfl⟩) (hX hc)

theorem image_subset_of_fixes (hX : X ⊆ algebraicOver T) (h : τ ∈ fixingSubgroup (ℂ ≃+* ℂ) T) :
    τ '' X ⊆ algebraicOver T :=
  image_subset_algebraicOver hX <| image_subset_iff.2 fun s hs =>
    subset_algebraicOver (mem_of_eq_of_mem (h ⟨s, hs⟩) hs)

theorem exists_subset_algebraicOver {T : Finset ℂ} {Y : ℕ → Set ℂ} (h : ∀ i, Y i ⊆ algebraicOver T) :
    ∃ k ≤ T.card, Y k ⊆ algebraicOver (⋃ i < k, Y i) := by
  simp only [algebraicOver_eq_closure] at h ⊢
  by_contra! new
  have grows (k : ℕ) (hk : k ≤ T.card + 1) : k ≤ (matroid ℚ ℂ).eRk (⋃ i < k, Y i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨c, hc, out⟩ := not_subset.1 (new k (by omega))
      rw [biUnion_lt_succ, Nat.cast_succ]
      grw [ih (by omega), ← Matroid.eRk_insert_eq_add_one ⟨mem_univ c, out⟩]
      exact Matroid.eRk_mono _ (insert_subset (.inr hc) subset_union_left)
  have := (grows _ le_rfl).trans (Matroid.eRk_mono _ (iUnion₂_subset fun i _ => h i))
  grw [Matroid.eRk_closure_eq, Matroid.eRk_le_encard, encard_coe_eq_coe_finsetCard, Nat.cast_le] at this
  omega

theorem image_mul (σ τ : ℂ ≃+* ℂ) (X : Set ℂ) : ⇑(σ * τ) '' X = σ '' (τ '' X) := image_comp σ τ X

theorem image_pow_subset_of_initial {T : Finset ℂ} (hX : X ⊆ algebraicOver T)
    (hτ : τ ∈ fixingSubgroup (ℂ ≃+* ℂ) (T : Set ℂ)) (h : ∀ i ≤ T.card, ⇑(τ ^ i) '' X ⊆ S) (i : ℕ) :
    ⇑(τ ^ i) '' X ⊆ algebraicOver S := by
  obtain ⟨k, hk, old⟩ := exists_subset_algebraicOver fun i => image_subset_of_fixes hX (pow_mem hτ i)
  induction i using Nat.strong_induction_on with | _ i ih =>
  obtain hi | hi := le_total i k
  · exact (h i (hi.trans hk)).trans subset_algebraicOver
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [pow_add, image_mul]
  refine image_subset_algebraicOver old ?_
  simp only [image_iUnion, iUnion_subset_iff, ← image_mul, ← pow_add]
  exact fun i hi => ih _ (by omega)

theorem image_pow_subset_of_consecutive {T : Finset ℂ} (hX : X ⊆ algebraicOver T)
    (hτ : τ ∈ fixingSubgroup (ℂ ≃+* ℂ) (T : Set ℂ)) {k : ℕ}
    (h : ∀ i, k ≤ i → i ≤ k + T.card → ⇑(τ ^ i) '' X ⊆ S) (i : ℕ) :
    ⇑(τ ^ i) '' X ⊆ algebraicOver S := by
  have inside (j : ℕ) := image_subset_of_fixes hX (pow_mem hτ j)
  obtain hi | hi := le_total k i
  · have := image_pow_subset_of_initial (S := S) (inside k) hτ
    simp only [← image_mul, ← pow_add] at this
    exact Nat.sub_add_cancel hi ▸ this (fun j hj => h _ (by omega) (by omega)) (i - k)
  · have back (a b : ℕ) (e : a + b = k + T.card) :
        ⇑(τ⁻¹ ^ a) '' (⇑(τ ^ (k + T.card)) '' X) = ⇑(τ ^ b) '' X := by
      rw [← image_mul, ← e, pow_add, inv_pow, inv_mul_cancel_left]
    rw [← back (k + T.card - i) i (by omega)]
    refine image_pow_subset_of_initial (inside _) (inv_mem hτ) (fun j hj => ?_) _
    rw [back j (k + T.card - j) (by omega)]
    exact h _ (by omega) (by omega)

theorem tendsto_conj (h : τ '' X ⊆ algebraicOver S) :
    Tendsto (τ⁻¹ * · * τ) (fixing (algebraicOver S)) (fixing (algebraicOver X)) :=
  tendsto_iInf.2 fun c => tendsto_iInf.2 fun hc => tendsto_principal.2 <| mem_iInf_of_mem (τ c) <|
    mem_iInf_of_mem (image_subset_algebraicOver subset_rfl h ⟨c, hc, rfl⟩) fun _ => τ.symm_apply_eq.2

theorem exists_superset {q : (ℂ ≃+* ℂ) → Prop} (h : ∀ᶠ σ in fixing S, q σ) {G : Finset ℂ} (hG : ↑G ⊆ S) :
    ∃ G' : Finset ℂ, G ⊆ G' ∧ ↑G' ⊆ S ∧ ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ G', σ c = c) → q σ := by
  obtain ⟨T, finite, le, hT⟩ := mem_biInf_principal.1 h
  lift T to Finset ℂ using finite
  exact ⟨G ∪ T, Finset.subset_union_left, fun c hc => (Finset.mem_union.1 hc).elim (@hG c) (le c),
    fun σ hσ => hT (mem_iInter₂.2 fun c hc => hσ c (Finset.mem_union_right _ hc))⟩

end MainClauses.AnabelianReciprocity.ProP.Index.Package
