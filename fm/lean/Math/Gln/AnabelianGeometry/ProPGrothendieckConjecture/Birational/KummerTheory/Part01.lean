import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RootFixingStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
open Finset
theorem exists_eigen_decomposition_of_iterate_eq {l : ℕ} (hl : l.Prime) {Ω : Type} [Field Ω] [CharZero Ω] (σ : Ω ≃+* Ω) {ζ : Ω} (hζ : IsPrimitiveRoot ζ l) (z : σ ζ = ζ) {y : Ω} (h : σ^[l] y = y) :
    ∃ Y : ℕ → Ω, (∀ i, σ (Y i) = ζ ^ i * Y i) ∧ ∑ i ∈ range l, Y i = y := by
  have l0 : (l : Ω) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have z0 := hζ.ne_zero hl.ne_zero
  refine ⟨fun i => (l : Ω)⁻¹ * ∑ j ∈ range l, (ζ⁻¹ ^ i) ^ j * σ^[j] y, fun i => ?_, ?_⟩
  · have e := (sum_range_succ (fun j => (ζ⁻¹ ^ i) ^ j * σ^[j] y) l).symm.trans (sum_range_succ' _ l)
    rw [h, ← pow_mul, mul_comm i, pow_mul, hζ.inv.pow_eq_one, one_pow, pow_zero, Function.iterate_zero_apply, add_left_inj] at e
    rw [map_mul, map_inv₀, map_natCast, mul_left_comm, map_sum]
    congr 1
    rw [e, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, map_pow, map_inv₀, z, Function.iterate_succ_apply', pow_succ', ← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ z0, one_pow, one_mul]
  · rw [← mul_sum, sum_comm, sum_eq_single 0 (fun j m o => ?_) fun m => absurd (mem_range.2 hl.pos) m]
    · simp [l0]
    · simp only [← pow_mul, mul_comm _ j]
      simp only [pow_mul]
      rw [← sum_mul, (hζ.inv.pow_of_coprime j (Nat.coprime_of_lt_prime o (mem_range.1 m) hl).symm).geom_sum_eq_zero hl.one_lt, zero_mul]
theorem exists_apply_pow_sub_pow_eq_mul {l : ℕ} (hl : l.Prime) {Ω : Type} [Field Ω] [CharZero Ω] (σ : Ω ≃+* Ω) (W : ValuationSubring Ω) {ζ : Ω} (hζ : IsPrimitiveRoot ζ l) (z : σ ζ = ζ)
    (hu : ∀ u, W.valuation u = 1 → σ (u ^ l) = u ^ l → σ u = u) {y : Ω} (m : y ∈ W) (h : σ^[l] y = y) : ∃ w ∈ W, σ (y ^ l) - y ^ l = l * (ζ - 1) * w := by
  obtain ⟨Y, a, rfl⟩ := exists_eigen_decomposition_of_iterate_eq hl σ hζ z h
  have fx : ∀ i, σ (Y i ^ l) = Y i ^ l := fun i => by rw [map_pow, a, mul_pow, ← pow_mul, mul_comm i, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have zW : ζ ∈ W := (W.valuation_le_one_iff _).1 ((pow_le_one_iff hl.ne_zero).1 (by rw [← map_pow, hζ.pow_eq_one, map_one]))
  obtain ⟨j, mj, hj⟩ := exists_max_image (range l) (fun i => W.valuation (Y i)) ⟨0, mem_range.2 hl.pos⟩
  have yW : ∀ i ∈ range l, Y i ∈ W := fun i o => (W.valuation_le_one_iff _).1 ((hj i o).trans (by
    by_cases n : Y j = 0
    · simp [n]
    rw [← W.valuation.map_sum_eq_of_lt mj fun k u => ?_]
    · exact (W.valuation_le_one_iff _).2 m
    rw [mem_sdiff, mem_singleton] at u
    refine (hj k u.1).lt_of_ne fun e => u.2 (hζ.pow_inj (mem_range.1 u.1) (mem_range.1 mj) ?_)
    have n' := (W.valuation.ne_zero_iff).2 n
    have k0 : Y k ≠ 0 := (W.valuation.ne_zero_iff).1 (e ▸ n')
    have := hu (Y k / Y j) (by rw [map_div₀, e, div_self n']) (by rw [div_pow, map_div₀, fx, fx])
    rw [map_div₀, a, a, div_eq_div_iff (mul_ne_zero (pow_ne_zero _ (hζ.ne_zero hl.ne_zero)) n) n] at this
    exact mul_right_cancel₀ (mul_ne_zero k0 n) (by linear_combination this)))
  let R : Subring Ω :=
    { carrier := {x | x ∈ W ∧ ∃ w ∈ W, σ x - x = (ζ - 1) * w}
      mul_mem' := fun {x x'} ⟨p, w, q, e⟩ ⟨p', w', q', e'⟩ => ⟨mul_mem p p', w * x' + x * w' + (ζ - 1) * w * w',
        add_mem (add_mem (mul_mem q p') (mul_mem p q')) (mul_mem (mul_mem (sub_mem zW (one_mem _)) q) q'), by rw [map_mul]; linear_combination σ x' * e + (x + (ζ - 1) * w) * e'⟩
      one_mem' := ⟨one_mem _, 0, zero_mem _, by simp⟩
      add_mem' := fun {x x'} ⟨p, w, q, e⟩ ⟨p', w', q', e'⟩ => ⟨add_mem p p', w + w', add_mem q q', by rw [map_add]; linear_combination e + e'⟩
      zero_mem' := ⟨zero_mem _, 0, zero_mem _, by simp⟩
      neg_mem' := fun {x} ⟨p, w, q, e⟩ => ⟨neg_mem p, -w, neg_mem q, by rw [map_neg]; linear_combination -e⟩ }
  refine (sum_induction Y (fun x => x ∈ R ∧ ∃ w ∈ W, σ (x ^ l) - x ^ l = l * (ζ - 1) * w) (fun x x' ⟨p, w, q, e⟩ ⟨p', w', q', e'⟩ => ⟨add_mem p p', ?_⟩)
    ⟨zero_mem _, 0, zero_mem _, by simp [hl.ne_zero]⟩ fun i o => ⟨⟨yW i o, (∑ k ∈ range i, ζ ^ k) * Y i, mul_mem (sum_mem fun k _ => pow_mem zW k) (yW i o), by
      rw [a, ← mul_assoc, mul_geom_sum]; ring⟩, 0, zero_mem _, by rw [fx]; simp⟩).2
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hl (⟨x, p⟩ : R) ⟨x', p'⟩
  obtain ⟨-, t, u, v⟩ := mul_mem (mul_mem p p') r.2
  replace hr : (x + x') ^ l = x ^ l + x' ^ l + l * (x * x' * r) := by simpa [mul_assoc] using congrArg Subtype.val hr
  exact ⟨w + w' + t, add_mem (add_mem q q') u, by rw [hr, map_add, map_add, map_mul, map_natCast]; linear_combination e + e' + l * v⟩
theorem rootFixingUnitsAwayFromPrime_of_properties (hy : ProPGrothendieck.Birational₂.RootFixingSubgroupProperties) : ProPGrothendieck.Birational₂.RootFixingUnitsAwayFromPrime := by
  intro l hl Ω _ _ _ g W fo cy un
  have hl : l.Prime := hl.out
  have cy' : ∀ r, FixesPowerRootsOfUnity l ⇑(g ^ r) := fun r n z e => by rw [RingAut.coe_pow]; exact Function.iterate_fixed (cy n z e) r
  have fx : ∀ r > 0, ∀ b, W.valuation (b ^ l) = 1 → (g ^ r) (b ^ l) = b ^ l → (g ^ r) b = b := fun r o b u e => (hy l Ω (g ^ r) W (fun a => (fo a).imp fun m h => ⟨h.1, by
    rw [RingAut.coe_pow, ← Function.iterate_mul, mul_comm, Function.iterate_mul]; exact Function.iterate_fixed h.2 r⟩) (cy' r) _).2.2.1 e
      (by rw [RingAut.coe_pow]; exact ((hy l Ω g W fo cy _).2.1 r o).2.2 (un _ u)) 1 b (by rw [pow_one])
  have key : ∀ a ∈ W, IsUnitAwayFromPrime l W a → IterateFixesPowerRoots l g a := fun a m ⟨N, _, u, a0⟩ => by_contra fun n => by
    have a1 : W.valuation a < 1 := ((W.valuation_le_one_iff _).2 m).lt_of_ne fun e => n (un a e)
    have a2 : W.valuation l ^ N ≤ W.valuation a := by
      have := (W.valuation_le_one_iff _).2 u
      rwa [map_mul, map_pow, map_inv₀, mul_inv_le_iff₀ (zero_lt_iff.2 (W.valuation.ne_zero_iff.2 a0)), one_mul] at this
    obtain ⟨k, hk, r, r0, b, rfl, b1, b2⟩ := (hy l Ω g W fo cy a).2.2.2 n N 1 one_pos
    rw [one_mul, ← RingAut.coe_pow] at b1 b2
    have b0 : b ≠ 0 := fun e => b2 (by simp [e])
    obtain ⟨ζ, e⟩ : ∃ ζ, (g ^ r) b = ζ * b := ⟨_, (div_mul_cancel₀ _ b0).symm⟩
    have z1 : ζ ^ l = 1 := mul_right_cancel₀ (pow_ne_zero l b0) (by rw [← mul_pow, ← e, ← map_pow, b1, one_mul])
    have z2 : ζ ≠ 1 := fun o => b2 (by rw [e, o, one_mul])
    have z3 : (g ^ r) ζ = ζ := cy' r 1 ζ (by rwa [pow_one])
    have it : ∀ i, (g ^ r)^[i] b = ζ ^ i * b := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [Function.iterate_succ_apply', ih, map_mul, map_pow, z3, e, pow_succ, mul_assoc]
    rw [map_pow] at a1 a2
    have b3 : W.valuation b < 1 := (pow_lt_one_iff (pow_pos hl.pos k).ne').1 a1
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (1 + b) hl.pos
    have y1 : W.valuation (y ^ l) = 1 := hy ▸ W.valuation.map_one_add_of_lt b3
    obtain ⟨w, q, f⟩ := exists_apply_pow_sub_pow_eq_mul hl (g ^ r) W (IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime z1 z2)) z3 (fun u o => fx r r0 u (by rw [map_pow, o, one_pow]))
      ((W.valuation_le_one_iff _).1 ((pow_le_one_iff hl.ne_zero).1 (by rw [← map_pow, y1]))) (by
        rw [← RingAut.coe_pow, ← pow_mul]
        refine fx _ (Nat.mul_pos r0 hl.pos) y y1 ?_
        rw [hy, map_add, map_one, pow_mul, RingAut.coe_pow (g ^ r), it, z1, one_mul])
    rw [hy, map_add, map_one, e] at f
    have b4 : W.valuation b ≤ W.valuation l := by
      rw [show b = l * w from mul_left_cancel₀ (sub_ne_zero.2 z2) (by linear_combination f), map_mul]
      exact mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 q)
    have l1 : W.valuation l < 1 := by
      by_contra! o
      exact (a2.trans_lt a1).not_ge (one_le_pow₀ o)
    exact (a2.trans (pow_le_pow_left₀ zero_le b4 _)).not_gt
      (pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 (W.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hl.ne_zero))) l1 (hk.trans_lt (Nat.lt_pow_self hl.one_lt)))
  rintro a ⟨N, u, v, a0⟩
  refine (W.mem_or_inv_mem a).elim (fun m => key a m ⟨N, u, v, a0⟩) fun m => ?_
  simpa using (hy l Ω g W fo cy 1).1 _ (un 1 (map_one _)) (key _ m ⟨N, v, by rwa [inv_inv], inv_ne_zero a0⟩)
end ProPGrothendieck.Birational₂
