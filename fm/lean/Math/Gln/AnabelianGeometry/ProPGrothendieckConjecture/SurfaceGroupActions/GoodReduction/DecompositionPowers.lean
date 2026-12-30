import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.InertiaGenerators

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open ProPGrothendieck.NodalCurveReduction
section
variable {K : Type} [Field K] {O : ValuationSubring K} {σ : RingAut K} {ν : K → ℚ}
theorem isInertiaGenerator_order_pow (d : IsInertiaGenerator O σ ν) {a : K} (h : a ≠ 0) (n : ℕ) : ν (a ^ n) = n * ν a := by
  induction n with
  | zero => have := d.mul 1 one_ne_zero 1 one_ne_zero; simp only [mul_one] at this; simp; linarith
  | succ n ih => rw [pow_succ, d.mul _ (pow_ne_zero _ h) _ h, ih]; push_cast; ring
theorem isInertiaGenerator_valuation_pow_apply (d : IsInertiaGenerator O σ ν) (c : ℕ) (a : K) : O.valuation ((σ ^ c) a) = O.valuation a := by
  induction c with
  | zero => rfl
  | succ c ih => rw [pow_succ', RingAut.mul_apply, d.ine.2, ih]
theorem ine_pow_of_dk (d : IsInertiaGenerator O σ ν) (c : ℕ) : Ine (σ ^ c : RingAut K) O := by
  intro f hf
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ', RingAut.mul_apply, ← sub_add_sub_cancel _ ((σ ^ c) f)]
    exact O.valuation.map_add_lt (d.ine.1 _ ((O.valuation_le_one_iff _).1 (by rw [isInertiaGenerator_valuation_pow_apply d]; exact (O.valuation_le_one_iff _).2 hf))) ih
theorem valuation_pow_div_sub_div_pow_lt_one (d : IsInertiaGenerator O σ ν) (c : ℕ) {a : K} (h : a ≠ 0) : O.valuation ((σ ^ c) a / a - (σ a / a) ^ c) < 1 := by
  have v0 : O.valuation a ≠ 0 := by simpa using h
  have u : O.valuation (σ a / a) = 1 := by rw [map_div₀, d.ine.2, div_self v0]
  induction c with
  | zero => simp [h]
  | succ c ih =>
    have n : (σ ^ c) a ≠ 0 := (map_ne_zero _).2 h
    rw [show (σ ^ (c + 1)) a / a - (σ a / a) ^ (c + 1) = ((σ ^ c) (σ a / a) - σ a / a) * ((σ ^ c) a / a) + σ a / a * ((σ ^ c) a / a - (σ a / a) ^ c) by
      rw [pow_succ σ, RingAut.mul_apply, map_div₀, pow_succ]; field_simp; ring]
    refine O.valuation.map_add_lt ?_ (by rw [map_mul, u, one_mul]; exact ih)
    rw [map_mul, map_div₀ O.valuation, isInertiaGenerator_valuation_pow_apply d, div_self v0, mul_one]
    exact ine_pow_of_dk d c _ ((O.valuation_le_one_iff _).1 u.le)
end
theorem decompositionPowers_holds : InertiaGeneratorPowers := by
  intro K _ _ _ k _ _ _ O π hπ σ ν d
  have one : π 1 = 1 := by
    have h := hπ.mul 1 O.one_mem 1 O.one_mem
    have h0 : π 1 ≠ 0 := fun e => by simpa using (hπ.ker 1 O.one_mem).1 e
    rw [mul_one] at h; exact (mul_eq_left₀ h0).1 h.symm
  have nat : ∀ n : ℕ, π n = n := fun n => by
    induction n with
    | zero => simpa using (hπ.ker 0 O.zero_mem).2 (by simp)
    | succ n ih => push_cast; rw [hπ.add _ (natCast_mem O n) _ O.one_mem, ih, one]
  have rt : ∀ n : ℕ, n ≠ 0 → ∀ ζ : K, ζ ^ n = 1 → σ ζ = ζ := fun n hn ζ h => by
    have z0 : ζ ≠ 0 := fun e => by simp [e, hn] at h
    have v1 : O.valuation ζ = 1 := by
      have := congrArg O.valuation h
      rw [map_pow, map_one] at this
      exact (pow_eq_one_iff_of_nonneg zero_le hn).1 this
    have vn : O.valuation (n : K) = 1 := le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O n))
      (not_lt.1 fun e => by have := (hπ.ker _ (natCast_mem O n)).2 e; rw [nat] at this; exact hn (by exact_mod_cast this))
    refine (div_eq_one_iff_eq z0).1 (eq_one_of_pow_eq_one_of_valuation_sub_one_lt₄ O vn (by rw [div_pow, ← map_pow, h, map_one, div_one]) ?_)
    rw [div_sub_one z0, map_div₀, v1, div_one]
    exact d.ine.1 _ ((O.valuation_le_one_iff _).1 v1.le)
  obtain ⟨u, u0, u1, u2⟩ := d.one
  have rw : ∀ n : ℕ, n ≠ 0 → ∃ w ≠ 0, (σ w / w) ^ n = 1 ∧ n * ν w = 1 := fun n hn => by
    obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq u (Nat.pos_of_ne_zero hn)
    have w0 : w ≠ 0 := fun e => u0 (by simp [e, hn])
    exact ⟨w, w0, by rw [div_pow, ← map_pow, u1, div_self u0], by rw [← isInertiaGenerator_order_pow d w0, u2]⟩
  refine ⟨fun c hc => ⟨fun a ha b hb => by rw [d.mul a ha b hb, mul_add], fun a ha => ?_, ⟨ine_pow_of_dk d c, isInertiaGenerator_valuation_pow_apply d c⟩, fun a ha h => ?_, ?_⟩, fun n hn => ⟨rt n hn, ?_⟩⟩
  · rw [d.pos a ha, mul_pos_iff_of_pos_left (by exact_mod_cast Nat.pos_of_ne_zero hc)]
  · rw [← isInertiaGenerator_order_pow d ha]
    refine d.int _ (pow_ne_zero _ ha) ?_
    rw [map_pow, ← div_pow, show (σ a / a) ^ c - 1 = ((σ ^ c) a / a - 1) - ((σ ^ c) a / a - (σ a / a) ^ c) by ring]
    exact O.valuation.map_sub_lt h (valuation_pow_div_sub_div_pow_lt_one d c ha)
  · obtain ⟨w, w0, w1, w2⟩ := rw c hc
    refine ⟨w, w0, ?_, w2⟩
    have : ∀ i : ℕ, (σ ^ i) w = (σ w / w) ^ i * w := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ' σ, RingAut.mul_apply, ih, map_mul, map_pow, rt c hc _ w1, pow_succ, mul_assoc, div_mul_cancel₀ _ w0]
    rw [this, w1, one_mul]
  · obtain ⟨w, w0, w1, w2⟩ := rw n hn
    refine ⟨w, w0, w1, fun l hl => ?_⟩
    obtain ⟨m, hm⟩ := d.int _ (pow_ne_zero l w0) (by rw [map_pow, ← div_pow, hl]; simp)
    rw [isInertiaGenerator_order_pow d w0] at hm
    have : (l : ℚ) = n * m := by rw [← hm, mul_left_comm, w2, mul_one]
    exact Int.natCast_dvd_natCast.1 ⟨m, by exact_mod_cast this⟩
end ProPGrothendieck.CurveFamilyReduction
