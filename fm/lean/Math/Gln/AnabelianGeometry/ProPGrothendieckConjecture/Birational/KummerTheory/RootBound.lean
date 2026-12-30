import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RootFixingStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
open Finset Polynomial
section
variable {Ω : Type} [Field Ω] (V : ValuationSubring Ω) {N : ℕ} (n0 : N ≠ 0)
include n0
theorem valuation_eq_one_of_pow_sub_one_lt {z : Ω} (h : V.valuation (z ^ N - 1) < 1) : V.valuation z = 1 := by
  have := V.valuation.map_one_add_of_lt h
  rwa [add_sub_cancel, map_pow, pow_eq_one_iff_of_nonneg zero_le' n0] at this
theorem hr_le {z : Ω} (h : z ^ N = 1) (k : ℕ) : V.valuation (1 - z ^ k) ≤ V.valuation (1 - z) := by
  rw [← mul_neg_geom_sum, map_mul]
  exact mul_le_of_le_one_right' (V.valuation.map_sum_le fun i _ => by rw [map_pow, valuation_eq_one_of_pow_sub_one_lt V n0 (by simp [h]), one_pow])
theorem exists_rootOfUnity_valuation_one_sub_lt [CharZero Ω] [IsAlgClosed Ω] (G : Ω →+* Ω) (lt : ∀ x z, V.valuation x < V.valuation z → V.valuation (G x) < V.valuation (G z)) (fx : ∀ z, z ^ N = 1 → G z = z)
    {b : Ω} (e : G (b ^ N) = b ^ N) (h : V.valuation (b ^ N - 1) < 1) :
    ∃ ζ, ζ ^ N = 1 ∧ G b = ζ * b ∧ ∀ c, G c = c → V.valuation (b ^ N - 1) < V.valuation c ^ N → V.valuation (1 - ζ) < V.valuation c := by
  have b1 := valuation_eq_one_of_pow_sub_one_lt V n0 h
  have b0 : b ≠ 0 := fun o => by simp [o] at b1
  refine ⟨G b / b, by rw [div_pow, ← map_pow, e, div_self (pow_ne_zero _ b0)], (div_mul_cancel₀ _ b0).symm, fun c hc o => ?_⟩
  have : NeZero N := ⟨n0⟩
  obtain ⟨μ, hμ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω N
  have p := congrArg (eval b) (X_pow_sub_C_eq_prod hμ (α := 1) (a := 1) n0.bot_lt (one_pow _))
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod, mul_one] at p
  obtain ⟨i, u⟩ : ∃ i, V.valuation (b - μ ^ i) < V.valuation c := by_contra fun q => o.not_ge (by
    rw [p, map_prod]
    simpa using pow_card_le_prod (range N) _ _ fun i _ => not_lt.1 (not_exists.1 q i))
  have w := lt _ _ u
  rw [hc, map_sub, fx (μ ^ i) (by rw [pow_right_comm, hμ.pow_eq_one, one_pow])] at w
  rw [one_sub_div b0, map_div₀, b1, div_one]
  simpa using V.valuation.map_sub_lt u w
omit n0 in
theorem hr_lt {g : Ω ≃+* Ω} (k : PreservesValuationSubring₂ V g) (x z : Ω) (h : V.valuation x < V.valuation z) : V.valuation (g x) < V.valuation (g z) := lt_of_not_ge fun o => h.not_ge (by
  obtain ⟨⟨a, m⟩, e⟩ := (V.valuation_le_iff _ _).1 o
  obtain ⟨a, rfl⟩ := g.surjective a
  exact (V.valuation_le_iff _ _).2 ⟨⟨a, (k a).1 m⟩, g.injective ((map_mul g a x).trans e)⟩)
end
theorem rootFixingNearOne_of_subgroupProperties (_ : RootFixingSubgroupProperties) : RootFixingNearOne := fun l hl Ω _ _ _ g V fo cy k => by
  have l0 := hl.out.ne_zero
  refine ⟨fun y e h => ?_, fun l1 u h => ?_⟩
  · have fx : ∀ z, z ^ l = 1 → g z = z := fun z o => cy 1 z (by rwa [pow_one])
    obtain ⟨ζ, z1, z2, z3⟩ := exists_rootOfUnity_valuation_one_sub_lt V l0 g.toRingHom (hr_lt V k) fx e (h.trans_le ((V.valuation_le_one_iff _).2 (pow_mem (natCast_mem V l) 2)))
    by_contra n
    have z0 : ζ ≠ 1 := fun o => n (z2.trans (by rw [o, one_mul]))
    refine (z3 _ ((map_sub g 1 ζ).trans (by rw [map_one, fx ζ z1])) (h.trans_le ?_)).false
    have pr : IsPrimitiveRoot ζ l := orderOf_eq_prime z1 z0 ▸ IsPrimitiveRoot.orderOf ζ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl.out.two_le
    have a : V.valuation (m + 2 : ℕ) ≤ V.valuation (1 - ζ) ^ (m + 1) := by
      rw [Nat.cast_succ, ← pr.prod_one_sub_pow_eq_order, map_prod]
      simpa using prod_le_pow_card (range (m + 1)) _ _ fun i _ => hr_le V l0 z1 (i + 1)
    rw [map_pow, sq, pow_succ]
    refine mul_le_mul' a (a.trans ?_)
    rw [pow_succ]
    exact mul_le_of_le_one_left' (pow_le_one' (V.valuation.map_sub_le (map_one _).le (valuation_eq_one_of_pow_sub_one_lt V l0 (by simp [z1])).le) _)
  · obtain ⟨m, m0, e⟩ := fo u
    refine ⟨m, m0, fun n b o => ?_⟩
    subst o
    have n0 := pow_ne_zero n l0
    have c : ⇑(g.toRingHom ^ m) = g^[m] := RingHom.coe_pow _ _
    obtain ⟨ζ, z1, z2, z3⟩ := exists_rootOfUnity_valuation_one_sub_lt V n0 (g.toRingHom ^ m) (fun x z o => by
      rw [c]
      clear e m0 c
      induction m with
      | zero => exact o
      | succ m i => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact hr_lt V k _ _ i)
      (fun z o => by rw [c]; exact Function.iterate_fixed (cy n z o) m) (by rw [c]; exact e) h
    have s := z3 1 (map_one _) (by simpa using h)
    rw [map_one] at s
    by_contra q
    have z0 : 1 - ζ ≠ 0 := fun o => q (by rw [← c, z2, ← sub_eq_zero.1 o, one_mul])
    have t := V.valuation.map_sum_lt (s := range (l ^ n)) one_ne_zero fun i _ => (hr_le V n0 z1 i).trans_lt s
    rw [sum_sub_distrib, (mul_eq_zero.1 ((mul_neg_geom_sum ζ _).trans (sub_eq_zero.2 z1.symm))).resolve_left z0] at t
    simp [l1] at t
end ProPGrothendieck.Birational₂
