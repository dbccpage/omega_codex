import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
theorem generalizedDerivedSubgroup_lt {G : Type} [Group G] [Finite G] {B : Subgroup G} (h : B ≠ ⊥) : generalizedDerivedSubgroup B < B := by
  obtain ⟨U, ⟨lt, nm⟩, mx⟩ := WellFounded.has_min (wellFounded_gt (α := Subgroup G)) {U | U < B ∧ NormalizesSubgroup₃ B U}
    ⟨⊥, bot_lt_iff_ne_bot.2 h, fun b _ u m => by rw [Subgroup.mem_bot.1 m, mul_one, mul_inv_cancel]; exact one_mem _⟩
  have n : IsAbelianSimpleQuotient B U := ⟨lt.le, nm, Or.inr fun W a b c => or_iff_not_imp_right.2 fun d => by_contra fun e => mx W ⟨lt_of_le_of_ne b d, c⟩ (lt_of_le_of_ne a (Ne.symm e))⟩
  exact lt_of_le_of_lt (sInf_le n) lt
theorem abelianSimpleLengthElementaryBounds_of_comap (abelian_simple_quotient_comap : HilbertianFields.AbelianSimpleQuotientComap) (dnm : HilbertianFields.GeneralizedDerivedSubgroupNormal) : HilbertianFields.AbelianSimpleLengthElementaryBounds := by
  intro G _ _
  have bot : generalizedDerivedSubgroup (⊥ : Subgroup G) = ⊥ := le_bot_iff.1 (dnm.1 G ⊥).1
  refine ⟨fun m n le h => ?_, ?_, fun cm => ?_, fun W nw mn => ?_⟩
  · have h' : generalizedDerivedSubgroup^[m] (⊤ : Subgroup G) = ⊥ := h
    show generalizedDerivedSubgroup^[n] (⊤ : Subgroup G) = ⊥
    rw [← Nat.sub_add_cancel le, Function.iterate_add_apply, h', Function.iterate_fixed bot]
  · have key : ∀ n, generalizedDerivedSubgroup^[n] (⊤ : Subgroup G) = ⊥ ∨ ((generalizedDerivedSubgroup^[n] (⊤ : Subgroup G) : Subgroup G) : Set G).ncard + n ≤ Nat.card G := fun n => by
      induction n with
      | zero => exact Or.inr (Set.ncard_univ G).le
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        by_cases e : generalizedDerivedSubgroup^[n] (⊤ : Subgroup G) = ⊥
        · exact Or.inl (by rw [e, bot])
        · have a := ih.resolve_left e
          have b := Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.2 (generalizedDerivedSubgroup_lt e)) (Set.toFinite _)
          exact Or.inr (by omega)
    refine (key _).resolve_right fun h => ?_
    have := (Set.ncard_pos (Set.toFinite _)).2 (⟨1, one_mem _⟩ : ((generalizedDerivedSubgroup^[Nat.card G] (⊤ : Subgroup G) : Subgroup G) : Set G).Nonempty)
    omega
  · have n : IsAbelianSimpleQuotient (⊤ : Subgroup G) ⊥ := ⟨bot_le, fun b _ u m => by rw [Subgroup.mem_bot.1 m, mul_one, mul_inv_cancel]; exact one_mem _,
      Or.inl (Subgroup.commutator_le.2 fun a _ b _ => Subgroup.mem_bot.2 (commutatorElement_eq_one_iff_mul_comm.2 (cm a b)))⟩
    exact le_bot_iff.1 (sInf_le n)
  · have z : generalizedDerivedSubgroup W = ⊥ := by
      by_cases e : W = ⊥
      · rw [e, bot]
      · exact (mn _ ((dnm.1 G W).2 nw) (dnm.1 G W).1).resolve_right (generalizedDerivedSubgroup_lt e).ne
    have e : (⊤ : Subgroup W).map W.subtype = W := by rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
    refine le_bot_iff.1 fun x (m : x ∈ generalizedDerivedSubgroup (⊤ : Subgroup W)) => Subgroup.mem_bot.2 (Subtype.ext (Subgroup.mem_bot.1 (z.le (Subgroup.mem_sInf.2 fun U n => ?_))))
    have q := abelian_simple_quotient_comap W G W.subtype ⊤ W U e.le (by
      rw [e]
      exact fun b p u q => mul_mem (mul_mem p q) (inv_mem p)) n
    exact (Subgroup.mem_sInf.1 m _ q).2
end HilbertianFields.HilbertianProofs
