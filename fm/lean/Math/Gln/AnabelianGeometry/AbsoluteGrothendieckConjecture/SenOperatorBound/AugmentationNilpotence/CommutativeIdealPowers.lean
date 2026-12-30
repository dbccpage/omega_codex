import Mathlib
namespace AbsoluteGrothendieck.SenOperatorTraceBound.AugmentationNilpotence

theorem span_pow_bot {R : Type} [CommRing R] (q : ℕ) :
    ∀ L : List R, (∀ y ∈ L, y ^ q = 0) → Ideal.span {x | x ∈ L} ^ (L.length * q + 1) = ⊥
  | [], _ => by simp
  | y :: L, hL => by
    have hs : {x | x ∈ y :: L} = insert y {x | x ∈ L} := by ext; simp
    have hn : (y :: L).length * q + 1 = q + (L.length * q + 1) := by simp; ring
    rw [hs, Ideal.span_insert, hn, eq_bot_iff]
    refine Ideal.sup_pow_add_le_pow_sup_pow.trans ?_
    rw [Ideal.span_singleton_pow, hL y List.mem_cons_self, Ideal.span_singleton_eq_bot.mpr rfl,
      span_pow_bot q L (fun z hz => hL z (List.mem_cons_of_mem y hz))]
    simp

theorem list_prod_mem_ideal_pow_length {R : Type} [CommRing R] (I : Ideal R) :
    ∀ L : List R, (∀ x ∈ L, x ∈ I) → L.prod ∈ I ^ L.length
  | [], _ => by simp
  | x :: L, hL => by
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact Ideal.mul_mem_mul (hL x List.mem_cons_self)
      (list_prod_mem_ideal_pow_length I L fun z hz => hL z (List.mem_cons_of_mem x hz))

end AbsoluteGrothendieck.SenOperatorTraceBound.AugmentationNilpotence
