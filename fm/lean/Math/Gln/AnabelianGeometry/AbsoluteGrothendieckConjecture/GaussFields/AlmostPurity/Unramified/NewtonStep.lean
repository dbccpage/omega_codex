import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.InertiaPGroup

namespace AbsoluteGrothendieck.GaussFields.AlmostPurity₂

open Polynomial Classical

section

variable {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ))

def addValuationIntegers : Subring N where
  carrier := {z | 0 ≤ v z}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, AddValuation.map_mul] at *
    exact add_nonneg ha hb
  one_mem' := by simp [AddValuation.map_one]
  add_mem' {a b} ha hb := AddValuation.map_le_add v ha hb
  zero_mem' := by simp [AddValuation.map_zero]
  neg_mem' {a} ha := by simpa [AddValuation.map_neg] using ha

theorem mem_addValuationIntegers {z : N} : z ∈ addValuationIntegers v ↔ 0 ≤ v z := Iff.rfl

theorem natCast_mem_addValuationIntegers (n : ℕ) : (n : N) ∈ addValuationIntegers v := addValuation_natCast_nonneg v n

theorem valuation_le_of_eq_mul_integer {z w k : N} (hk : k ∈ addValuationIntegers v) (e : z = w * k) : v w ≤ v z := by
  rw [e, AddValuation.map_mul]
  exact le_add_of_nonneg_right hk

theorem exists_pow_sub_pow_eq_sub_mul_integer {a b : N} (ha : a ∈ addValuationIntegers v) (hb : b ∈ addValuationIntegers v) (i : ℕ) :
    ∃ k ∈ addValuationIntegers v, a ^ i - b ^ i = (a - b) * k := by
  induction i with
  | zero => exact ⟨0, Subring.zero_mem _, by simp⟩
  | succ i ih =>
    obtain ⟨k, hk, e⟩ := ih
    refine ⟨a * k + b ^ i, Subring.add_mem _ (Subring.mul_mem _ ha hk) (Subring.pow_mem _ hb _), ?_⟩
    calc a ^ (i + 1) - b ^ (i + 1) = a * (a ^ i - b ^ i) + b ^ i * (a - b) := by ring
      _ = _ := by rw [e]; ring

theorem exists_pow_succ_taylor_remainder_integer {a b : N} (ha : a ∈ addValuationIntegers v) (hb : b ∈ addValuationIntegers v) (j : ℕ) :
    ∃ k ∈ addValuationIntegers v, a ^ (j + 1) - b ^ (j + 1) - ((j + 1 : ℕ) : N) * b ^ j * (a - b) =
      (a - b) ^ 2 * k := by
  induction j with
  | zero => exact ⟨0, Subring.zero_mem _, by simp⟩
  | succ j ih =>
    obtain ⟨k, hk, e⟩ := ih
    refine ⟨a * k + ((j + 1 : ℕ) : N) * b ^ j, Subring.add_mem _ (Subring.mul_mem _ ha hk)
      (Subring.mul_mem _ (natCast_mem_addValuationIntegers v _) (Subring.pow_mem _ hb _)), ?_⟩
    calc a ^ (j + 1 + 1) - b ^ (j + 1 + 1) - ((j + 1 + 1 : ℕ) : N) * b ^ (j + 1) * (a - b)
        = a * (a ^ (j + 1) - b ^ (j + 1) - ((j + 1 : ℕ) : N) * b ^ j * (a - b)) +
            ((j + 1 : ℕ) : N) * b ^ j * (a - b) ^ 2 := by push_cast; ring
      _ = _ := by rw [e]; ring

theorem exists_pow_taylor_remainder_integer {a b : N} (ha : a ∈ addValuationIntegers v) (hb : b ∈ addValuationIntegers v) (i : ℕ) :
    ∃ k ∈ addValuationIntegers v, a ^ i - b ^ i - (i : N) * b ^ (i - 1) * (a - b) = (a - b) ^ 2 * k := by
  rcases i with _ | j
  · exact ⟨0, Subring.zero_mem _, by simp⟩
  · obtain ⟨k, hk, e⟩ := exists_pow_succ_taylor_remainder_integer v ha hb j
    exact ⟨k, hk, by rw [Nat.add_sub_cancel]; exact e⟩

theorem exists_eval_sub_eval_eq_sub_mul_integer {F : N[X]} (hF : ∀ i, F.coeff i ∈ addValuationIntegers v) {a b : N}
    (ha : a ∈ addValuationIntegers v) (hb : b ∈ addValuationIntegers v) :
    ∃ k ∈ addValuationIntegers v, F.eval a - F.eval b = (a - b) * k := by
  choose k hk e using fun i => exists_pow_sub_pow_eq_sub_mul_integer v ha hb i
  refine ⟨∑ i ∈ Finset.range (F.natDegree + 1), F.coeff i * k i,
    Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hF i) (hk i), ?_⟩
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc F.coeff i * a ^ i - F.coeff i * b ^ i = F.coeff i * (a ^ i - b ^ i) := by ring
    _ = _ := by rw [e i]; ring

theorem exists_eval_taylor_remainder_integer {F : N[X]} (hF : ∀ i, F.coeff i ∈ addValuationIntegers v) {a b : N}
    (ha : a ∈ addValuationIntegers v) (hb : b ∈ addValuationIntegers v) :
    ∃ k ∈ addValuationIntegers v, F.eval a - F.eval b - (a - b) * F.derivative.eval b = (a - b) ^ 2 * k := by
  have hd : F.derivative.eval b =
      ∑ i ∈ Finset.range (F.natDegree + 1), F.coeff i * ((i : N) * b ^ (i - 1)) := by
    rw [derivative_eval, sum_over_range' _ (fun n => by simp) (F.natDegree + 1) (Nat.lt_succ_self _)]
    exact Finset.sum_congr rfl fun i _ => by ring
  choose k hk e using fun i => exists_pow_taylor_remainder_integer v ha hb i
  refine ⟨∑ i ∈ Finset.range (F.natDegree + 1), F.coeff i * k i,
    Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hF i) (hk i), ?_⟩
  rw [eval_eq_sum_range, eval_eq_sum_range, hd, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc F.coeff i * a ^ i - F.coeff i * b ^ i - (a - b) * (F.coeff i * ((i : N) * b ^ (i - 1)))
      = F.coeff i * (a ^ i - b ^ i - (i : N) * b ^ (i - 1) * (a - b)) := by ring
    _ = _ := by rw [e i]; ring

theorem derivative_coeff_mem_addValuationIntegers {F : N[X]} (hF : ∀ i, F.coeff i ∈ addValuationIntegers v) (i : ℕ) :
    F.derivative.coeff i ∈ addValuationIntegers v := by
  rw [coeff_derivative]
  exact Subring.mul_mem _ (hF _) (by exact_mod_cast natCast_mem_addValuationIntegers v (i + 1))

theorem valuation_eq_zero_of_pos_valuation_sub {a b : N} (ha : v a = 0) (hab : 0 < v (b - a)) : v b = 0 := by
  have h1 : 0 ≤ v b := by
    have := AddValuation.map_add v a (b - a)
    rw [add_sub_cancel] at this
    exact le_trans (le_min (le_of_eq ha.symm) hab.le) this
  rcases h1.lt_or_eq with h | h
  · exfalso
    have := AddValuation.map_sub v b (b - a)
    rw [sub_sub_cancel, ha] at this
    exact absurd (lt_of_lt_of_le (lt_min h hab) this) (lt_irrefl _)
  · exact h.symm

theorem valuation_newton_step {F : N[X]} (hF : ∀ i, F.coeff i ∈ addValuationIntegers v) {x w : N}
    (hx : x ∈ addValuationIntegers v) (hw : w ∈ addValuationIntegers v) (hFx : F.eval x = 0)
    (hF' : v (F.derivative.eval x) = 0) (hxw : 0 < v (x - w)) :
    v (F.derivative.eval w) = 0 ∧
      v ((x - w) ^ 2) ≤ v (x - (w - F.eval w * (F.derivative.eval w)⁻¹)) := by
  obtain ⟨k2, hk2, e2⟩ := exists_eval_sub_eval_eq_sub_mul_integer v (derivative_coeff_mem_addValuationIntegers v hF) hw hx
  have hu : v (F.derivative.eval w) = 0 := by
    refine valuation_eq_zero_of_pos_valuation_sub v hF' ?_
    rw [e2, AddValuation.map_mul]
    have : v (w - x) = v (x - w) := by rw [← AddValuation.map_neg, neg_sub]
    rw [this]
    exact lt_of_lt_of_le hxw (le_add_of_nonneg_right hk2)
  refine ⟨hu, ?_⟩
  obtain ⟨k, hk, e⟩ := exists_eval_taylor_remainder_integer v hF hw hx
  set u := F.derivative.eval w
  have hu0 : u ≠ 0 := by
    intro h; rw [h, AddValuation.map_zero] at hu; exact WithTop.top_ne_zero hu
  have key : x - (w - F.eval w * u⁻¹) = (x - w) ^ 2 * ((k - k2) * u⁻¹) := by
    have hFw : F.eval w = (w - x) * F.derivative.eval x + (w - x) ^ 2 * k := by
      rw [← e, hFx]; ring
    have hu' : u = F.derivative.eval x + (w - x) * k2 := by rw [← e2]; ring
    calc x - (w - F.eval w * u⁻¹) = ((x - w) * u + F.eval w) * u⁻¹ := by
          field_simp
          ring
      _ = _ := by
          rw [hFw]
          nth_rewrite 1 [hu']
          ring
  rw [key, AddValuation.map_mul]
  refine le_add_of_nonneg_right ?_
  rw [AddValuation.map_mul, AddValuation.map_inv, hu]
  have hkk : 0 ≤ v (k - k2) := Subring.sub_mem (addValuationIntegers v) hk hk2
  simpa using hkk

end

end AbsoluteGrothendieck.GaussFields.AlmostPurity₂
