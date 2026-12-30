import Gln.AnabelianGeometry.TeichmullerForms.Prym.Embeddings

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Motives
open Polynomial IntermediateField

theorem countable_adjoin {k : Type} [Field k] [Algebra ℚ k] {S : Set k} (hS : S.Countable) :
    Countable (adjoin ℚ S) :=
  Cardinal.mk_le_aleph0_iff.1 ((cardinalMk_adjoin_le _ _).trans
    (max_le (max_le Cardinal.mk_le_aleph0 hS.le_aleph0) le_rfl))

theorem exists_apply_eq_of_transcendental {S : Set ℂ} (hS : S.Countable) {x y : ℂ}
    (hx : Transcendental (adjoin ℚ S) x) (hy : Transcendental (adjoin ℚ S) y) :
    ∃ σ ∈ fixingSubgroup (ℂ ≃+* ℂ) S, σ x = y := by
  have := countable_adjoin hS
  have : Countable (adjoin ℚ S)[X] := Cardinal.mk_le_aleph0_iff.1
    (Polynomial.cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  obtain ⟨σ, hσ⟩ := Forms.Prym.Embeddings.exists_conj (aeval (R := adjoin ℚ S) x).toRingHom
    (aeval (R := adjoin ℚ S) y).toRingHom (transcendental_iff_injective.1 hx)
    (transcendental_iff_injective.1 hy)
  exact ⟨σ, fun s => by simpa using hσ (C ⟨s, subset_adjoin ℚ S s.2⟩), by simpa using hσ X⟩

theorem isAlgebraic_of_countable (S : Set ℂ) (G : Subgroup (ℂ ≃+* ℂ)) (x : ℂ) (hS : S.Countable)
    (hG : G.relIndex (fixingSubgroup (ℂ ≃+* ℂ) S) ≠ 0)
    (hx : ((fun σ : ℂ ≃+* ℂ => σ x) '' G).Countable) : IsAlgebraic (adjoin ℚ S) x := by
  by_contra h
  have := countable_adjoin hS
  let H := G.subgroupOf (fixingSubgroup (ℂ ≃+* ℂ) S)
  have : H.FiniteIndex := ⟨hG⟩
  refine not_countable_complex (((Algebraic.countable (adjoin ℚ S) ℂ).union
    (Set.countable_iUnion fun c : _ ⧸ H => hx.image c.out.1)).mono fun y _ => ?_)
  refine or_iff_not_imp_left.2 fun hy => ?_
  obtain ⟨σ, hσ, rfl⟩ := exists_apply_eq_of_transcendental hS h hy
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_out_eq_mul H ⟨σ, hσ⟩
  refine Set.mem_iUnion.2 ⟨QuotientGroup.mk ⟨σ, hσ⟩, _, ⟨τ.1.1⁻¹, G.inv_mem τ.2, rfl⟩, ?_⟩
  rw [hτ]
  exact congrArg σ (τ.1.1.apply_symm_apply x)

theorem isAlgebraic_of_countable_conjugates {S T X : Set ℂ} (hT : T.Countable) (hX : X.Countable)
    (hST : ∀ t ∈ T, IsAlgebraic (adjoin ℚ S) t) {x : ℂ}
    (hx : ∀ σ : ℂ ≃+* ℂ, (∀ t ∈ T, σ t = t) → σ x ∈ X) : IsAlgebraic (adjoin ℚ S) x := by
  have h := isAlgebraic_of_countable T (fixingSubgroup (ℂ ≃+* ℂ) T) x hT (by simp)
    (hX.mono (Set.image_subset_iff.2 fun σ hσ => hx σ fun t ht => hσ ⟨t, ht⟩))
  simp only [isAlgebraic_adjoin_iff] at h hST ⊢
  exact h.adjoin_of_forall_isAlgebraic fun t ht => hST t ht.1

end MainClauses.AnabelianReciprocity.ProP.Motives
