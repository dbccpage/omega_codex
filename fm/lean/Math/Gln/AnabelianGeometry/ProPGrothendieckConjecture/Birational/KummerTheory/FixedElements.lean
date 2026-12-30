import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RootFixingStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
open Polynomial
variable {l : ℕ} [Fact l.Prime] {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {f : (Ω ≃ₐ[F] Ω) → Ω → ℚ_[l]} {x g : Ω ≃ₐ[F] Ω} {a b : Ω}
theorem pow_apply_eq_of_apply_eq (h : g a = a) (m : ℕ) : (g ^ m) a = a := by
  rw [AlgEquiv.coe_pow]; exact Function.iterate_fixed h m
theorem exists_pos_pow_apply_eq₂ [Algebra.IsAlgebraic F Ω] (g : Ω ≃ₐ[F] Ω) (a : Ω) : ∃ m > 0, (g ^ m) a = a := by
  have i := Algebra.IsIntegral.isIntegral (R := F) a
  obtain ⟨m, n, o, e⟩ := ((minpoly F a).rootSet_finite Ω).exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => (g ^ n) a) fun n =>
    mem_rootSet.2 ⟨minpoly.ne_zero i, by rw [aeval_algEquiv]; simp⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt o
  refine ⟨k + 1, k.succ_pos, (g ^ m).injective ?_⟩
  rw [← AlgEquiv.mul_apply, ← pow_add, ← add_assoc]; exact e.symm
theorem kummer_one_eq_zero (K : Kf l f) (c : FixesPowerRootsOfUnity l g) : f g 1 = 0 := by simpa using K.mul g 1 1 c one_ne_zero one_ne_zero
theorem kummer_prod_eq_sum (K : Kf l f) (c : FixesPowerRootsOfUnity l g) (n : ℕ) (u : ℕ → Ω) (h : ∏ i ∈ Finset.range n, u i ≠ 0) : f g (∏ i ∈ Finset.range n, u i) = ∑ i ∈ Finset.range n, f g (u i) := by
  induction n with
  | zero => simpa using kummer_one_eq_zero K c
  | succ n ih =>
    rw [Finset.prod_range_succ] at h ⊢
    rw [K.mul _ _ _ c (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), ih (left_ne_zero_of_mul h), Finset.sum_range_succ]
theorem kummer_eq_mul_of_pow_eq (K : Kf l f) (c : FixesPowerRootsOfUnity l g) {n : ℕ} (e : b ^ n = a) (h : a ≠ 0) : f g a = n * f g b := by
  simpa [e] using kummer_prod_eq_sum K c n (fun _ => b) (by simpa only [Finset.prod_const, Finset.card_range, e] using h)
theorem kummer_one_sub_eq_sum (K : Kf l f) (c : FixesPowerRootsOfUnity l g) {n : ℕ} (n0 : 0 < n) {ζ : Ω} (z : IsPrimitiveRoot ζ n) (e : b ^ n = a) (h : a ≠ 1) : f g (1 - a) = ∑ i ∈ Finset.range n, f g (1 - ζ ^ i * b) := by
  have : 1 - a = ∏ i ∈ Finset.range n, (1 - ζ ^ i * b) := by simpa [eval_prod] using congrArg (eval 1) (X_pow_sub_C_eq_prod z n0 e)
  rw [this, kummer_prod_eq_sum K c _ _ (this ▸ sub_ne_zero.2 h.symm)]
theorem norm_kummer_le_one (K : Kf l f) (c : FixesPowerRootsOfUnity l g) (h : g a = a) : ‖f g a‖ ≤ 1 := (K.fix g a 0 c (by simpa using h)).1 h
theorem fixes_root_iff_norm_kummer_le (K : Kf l f) (c : FixesPowerRootsOfUnity l g) {n : ℕ} (e : b ^ l ^ n = a) (h : a ≠ 0) (k : g a = a) : g b = b ↔ ‖f g a‖ ≤ ‖(l : ℚ_[l])‖ ^ n := by
  rw [K.fix g b n c (by rwa [e]), kummer_eq_mul_of_pow_eq K c e h, norm_mul, Nat.cast_pow, norm_pow, mul_le_iff_le_one_right (pow_pos (norm_pos_iff.2 (NeZero.ne _)) n)]
variable [IsAlgClosed Ω] [CharZero Ω]
theorem cyclotomicCharacter_toRingEquiv_eq_one (c : FixesPowerRootsOfUnity l g) : cyclotomicCharacter Ω l g.toRingEquiv = 1 := by
  rw [← map_one (cyclotomicCharacter Ω l)]
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun n => ?_)
  rw [cyclotomicCharacter.toZModPow, cyclotomicCharacter.toZModPow]
  exact (modularCyclotomicCharacter.unique _ _ _ fun t h => (c n t ((mem_rootsOfUnity' _ _).1 h)).trans (modularCyclotomicCharacter.spec _ _ 1 h)).symm
theorem kummer_mul_eq_add (K : Kf l f) (c : FixesPowerRootsOfUnity l g) (d : FixesPowerRootsOfUnity l x) (h : g a = a) (k : x a = a) : f (g * x) a = f g a + f x a := by
  obtain ⟨κ, -, e⟩ := K.co a
  have := (e g h).2 x k
  rwa [(e g h).1 c, (e x k).1 d, (e _ (by simp [h, k])).1 (fun n z o => by simp [c n z o, d n z o]), cyclotomicCharacter_toRingEquiv_eq_one c, Units.val_one, PadicInt.coe_one, one_mul] at this
theorem kummer_commute_relation_of_norm_eq_one (K : Kf l f) (c : FixesPowerRootsOfUnity l g) (d : FixesPowerRootsOfUnity l x) (cm : Commute x g) (a0 : a ≠ 0) (a1 : a ≠ 1) (h : g a = a) (k : x a = a) (u : ‖f x a‖ = 1) : f x a * f g (1 - a) = f x (1 - a) * f g a := by
  have q0 : 0 < ‖(l : ℚ_[l])‖ := norm_pos_iff.2 (NeZero.ne _)
  have q1 : ‖(l : ℚ_[l])‖ < 1 := Padic.norm_p_lt_one
  have l0 : ∀ n, 0 < l ^ n := fun n => pow_pos (Fact.out : l.Prime).pos n
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' ((Filter.tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1)) fun n => ?_))
  have x0 : f x a ≠ 0 := by rintro e; simp [e] at u
  obtain ⟨m, hm⟩ := PadicInt.denseRange_natCast.exists_dist_lt (⟨-f g a / f x a, by simpa [u] using norm_kummer_le_one K c h⟩ : ℤ_[l]) (pow_pos q0 (n + 1))
  have dm : FixesPowerRootsOfUnity l ⇑(x ^ m) := fun n z o => pow_apply_eq_of_apply_eq (d n z o) m
  have s : FixesPowerRootsOfUnity l ⇑(g * x ^ m) := fun n z o => by rw [AlgEquiv.mul_apply, dm n z o, c n z o]
  have ad : ∀ {y}, g y = y → x y = y → f (g * x ^ m) y = f g y + m * f x y := fun h k => by rw [kummer_mul_eq_add K c dm h (pow_apply_eq_of_apply_eq k m), K.pow _ _ _ d]
  have sa : ‖f (g * x ^ m) a‖ ≤ ‖(l : ℚ_[l])‖ ^ (n + 1) := by
    rw [ad h k, show f g a + m * f x a = (m - -f g a / f x a) * f x a by field_simp; ring, norm_mul, u, mul_one, ← dist_eq_norm, dist_comm]
    exact le_of_eq_of_le (by rw [← PadicInt.coe_natCast]; rfl) hm.le
  obtain ⟨b, e⟩ := IsAlgClosed.exists_pow_nat_eq a (l0 (n + 1))
  have b0 : b ≠ 0 := by rintro rfl; exact a0 (by rw [← e, zero_pow (l0 _).ne'])
  have sb := (fixes_root_iff_norm_kummer_le K s e a0 (by rw [AlgEquiv.mul_apply, pow_apply_eq_of_apply_eq k, h])).2 sa
  have z1 : (x b / b) ^ l ^ (n + 1) = 1 := by rw [div_pow, ← map_pow, e, k, div_self a0]
  have z : IsPrimitiveRoot (x b / b) (l ^ (n + 1)) := orderOf_eq_prime_pow (fun o => by
    rw [div_pow, ← map_pow, div_eq_one_iff_eq (pow_ne_zero _ b0), fixes_root_iff_norm_kummer_le K d (n := 1) (by rw [← pow_mul, ← pow_add, e]) a0 k, u, pow_one] at o
    exact q1.not_ge o) z1 ▸ IsPrimitiveRoot.orderOf _
  have cs : ∀ i, f (g * x ^ m) (1 - (x b / b) ^ i * b) = f (g * x ^ m) (1 - b) := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have := K.cj _ (g * x ^ m) x.toRingEquiv (1 - (x b / b) ^ i * b) s fun y => congrArg (· y) (cm.mul_right ((Commute.refl x).pow_right m)).eq
      rw [cyclotomicCharacter_toRingEquiv_eq_one d, Units.val_one, PadicInt.coe_one, one_mul, ih] at this
      rw [← this]; congr 1
      change _ = x _
      rw [map_sub, map_one, map_mul, map_pow, d _ _ z1, pow_succ, mul_assoc, div_mul_cancel₀ _ b0]
  have s1 : ‖f (g * x ^ m) (1 - a)‖ ≤ ‖(l : ℚ_[l])‖ ^ (n + 1) := by
    rw [kummer_one_sub_eq_sum K s (l0 _) z e a1]
    simp only [cs, Finset.sum_const, Finset.card_range, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (norm_kummer_le_one K s (by rw [map_sub, map_one, sb]))
  have k1 : x (1 - a) = 1 - a := by simp [k]
  have : f x a * f g (1 - a) - f x (1 - a) * f g a = f x a * f (g * x ^ m) (1 - a) + -(f x (1 - a) * f (g * x ^ m) a) := by
    rw [ad h k, ad (by simp [h]) k1]; ring
  rw [this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rwa [norm_mul, u, one_mul]) ?_)
  rw [norm_neg, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_kummer_le_one K d k1)).trans sa
theorem kummer_commute_relation_of_norm_le (K : Kf l f) (c : FixesPowerRootsOfUnity l g) (d : FixesPowerRootsOfUnity l x) (cm : Commute x g) (a0 : a ≠ 0) (a1 : a ≠ 1) (h : g a = a) (k : x a = a) (u : ‖f g a‖ ≤ ‖f x a‖) : f x a * f g (1 - a) = f x (1 - a) * f g a := by
  by_cases x0 : f x a = 0
  · rw [x0, norm_zero, norm_le_zero_iff] at u; simp [x0, u]
  obtain ⟨n, hn⟩ : ∃ n, ‖f x a‖ = ‖(l : ℚ_[l])‖ ^ n := ⟨_, (PadicInt.norm_eq_zpow_neg_valuation (x := ⟨_, norm_kummer_le_one K d k⟩) fun e => x0 (congrArg Subtype.val e)).trans (by rw [← norm_pow, Padic.norm_p_pow])⟩
  have l0 : 0 < l ^ n := pow_pos (Fact.out : l.Prime).pos n
  obtain ⟨b, e⟩ := IsAlgClosed.exists_pow_nat_eq a l0
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (l ^ n)
  rw [kummer_one_sub_eq_sum K c l0 z e a1, kummer_one_sub_eq_sum K d l0 z e a1, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e' : (ζ ^ i * b) ^ l ^ n = a := by rw [mul_pow, pow_right_comm, z.pow_eq_one, one_pow, one_mul, e]
  have := kummer_commute_relation_of_norm_eq_one K c d cm (a := ζ ^ i * b) (fun o => a0 (by rw [← e', o, zero_pow l0.ne'])) (fun o => a1 (by rw [← e', o, one_pow])) ((fixes_root_iff_norm_kummer_le K c e' a0 h).2 (u.trans hn.le)) ((fixes_root_iff_norm_kummer_le K d e' a0 k).2 hn.le) (by
    rw [kummer_eq_mul_of_pow_eq K d e' a0, norm_mul, Nat.cast_pow, norm_pow] at hn
    exact (mul_eq_left₀ (pow_ne_zero _ (norm_ne_zero_iff.2 (NeZero.ne _)))).1 hn)
  rw [kummer_eq_mul_of_pow_eq K c e' a0, kummer_eq_mul_of_pow_eq K d e' a0]
  linear_combination (l ^ n : ℕ) * this
omit [IsAlgClosed Ω] [CharZero Ω]
theorem commutingPairRelation_holds : CommutingPairRelation := fun l _ F Ω _ _ _ _ _ f K x g a d c cm a0 a1 => by
  have := IsAlgClosure.isAlgClosed F (K := Ω)
  have := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  obtain ⟨m, m0, k⟩ := exists_pos_pow_apply_eq₂ x a
  obtain ⟨n, n0, h⟩ := exists_pos_pow_apply_eq₂ g a
  have d' : FixesPowerRootsOfUnity l ⇑(x ^ m) := fun _ z o => pow_apply_eq_of_apply_eq (d _ z o) m
  have c' : FixesPowerRootsOfUnity l ⇑(g ^ n) := fun _ z o => pow_apply_eq_of_apply_eq (c _ z o) n
  have : f (x ^ m) a * f (g ^ n) (1 - a) = f (x ^ m) (1 - a) * f (g ^ n) a := (le_total _ _).elim (kummer_commute_relation_of_norm_le K c' d' (cm.pow_pow m n) a0 a1 h k) fun o => by
    linear_combination -kummer_commute_relation_of_norm_le K d' c' (cm.pow_pow m n).symm a0 a1 k h o
  simp only [K.pow _ _ _ c, K.pow _ _ _ d] at this
  refine mul_left_cancel₀ (a := (m * n : ℚ_[l])) (mul_ne_zero (Nat.cast_ne_zero.2 m0.ne') (Nat.cast_ne_zero.2 n0.ne')) ?_
  linear_combination this
end ProPGrothendieck.Birational₂
