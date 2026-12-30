import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.BoundedFamilies

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
theorem not_countable_norm_le {C : Type} [NormedField C] [Uncountable C] {q : C} (h0 : q ≠ 0) (h1 : ‖q‖ < 1) {ε : ℝ} (hε : 0 < ε) : ¬ {x : C | ‖x‖ ≤ ε}.Countable := by
  intro hc
  refine Set.not_countable_univ (α := C) ((Set.countable_iUnion fun n : ℕ => hc.image (· / q ^ n)).mono fun x _ => ?_)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) h1).const_mul ‖x‖
  rw [mul_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (ge_mem_nhds hε)).exists
  exact Set.mem_iUnion.2 ⟨n, x * q ^ n, by simpa using hn, mul_div_cancel_right₀ _ (pow_ne_zero _ h0)⟩
theorem countable_setOf_isAlgebraic_map {C E : Type} [Field C] [Field E] (e : C →+* E) (R : Type) [CommRing R] [IsDomain R] [Algebra R E] [FaithfulSMul R E] [Countable R] :
    {x : C | IsAlgebraic R (e x)}.Countable :=
  (Algebraic.countable R E).preimage_of_injOn e.injective.injOn
theorem countable_adjoin_range {L E : Type} [Field L] [Field E] [Algebra L E] [Countable L] {s : ℕ} (v : Fin s → E) : Countable (Algebra.adjoin L (Set.range v)) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (Algebra.cardinalMk_adjoin_le L _).trans ?_
  have := (Set.countable_range v).to_subtype
  simp
theorem genericElementsExist_holds : GenericElementsExist := by
  intro C E L _ _ _ _ _ e p s ε _ _ hp hq hε
  have h0 : (p : C) ≠ 0 := fun h => by
    have h1 := congrArg e h
    rw [map_natCast, map_zero, ← map_natCast (algebraMap L E), map_eq_zero_iff _ (algebraMap L E).injective] at h1
    exact hp (Nat.cast_eq_zero.1 h1)
  constructor
  · intro hf
    refine Set.not_countable_univ (α := C) ((hf.countable.union (countable_setOf_isAlgebraic_map e L)).mono fun x _ => ?_)
    by_cases hx : IsAlgebraic L (e x)
    · exact Or.inr hx
    · exact Or.inl hx
  · induction s with
    | zero => exact ⟨0, norm_zero.trans_le hε.le, algebraicIndependent_empty_type⟩
    | succ s ih =>
      obtain ⟨u, hu, hi⟩ := ih
      have := countable_adjoin_range (L := L) (e ∘ u)
      obtain ⟨x, hx, ht⟩ : ∃ x : C, ‖x‖ ≤ ε ∧ Transcendental (Algebra.adjoin L (Set.range (e ∘ u))) (e x) := by
        by_contra hn
        refine not_countable_norm_le h0 hq hε ((countable_setOf_isAlgebraic_map e (Algebra.adjoin L (Set.range (e ∘ u)))).mono fun x hx => ?_)
        by_contra h2
        exact hn ⟨x, hx, h2⟩
      refine ⟨Fin.cons x u, (pi_norm_le_iff_of_nonneg hε.le).2 fun i => ?_, ?_⟩
      · refine Fin.cases hx (fun j => ?_) i
        exact (norm_le_pi_norm u j).trans hu
      · convert ((hi.option_iff_transcendental _).2 ht).comp _ (finSuccEquiv s).injective using 1
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
end ProPGrothendieck.SeriesGrowthTranscendence
