import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FiniteFibres.PowerEigenvalueRatio

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem exists_traceSqDivDet_pow_eq {E K : Type} [Field E] [Field K] [IsAlgClosed K] (f : E →+* K)
    (x : Matrix.GeneralLinearGroup (Fin 2) E) :
    ∃ ρ : K, ρ ≠ 0 ∧ ∀ n : ℕ, f (TraceSqDivDet (x ^ n)) = ρ ^ n + 2 + (ρ ^ n)⁻¹ := by
  set M : Matrix (Fin 2) (Fin 2) E := (x : Matrix (Fin 2) (Fin 2) E)
  set t := f (Matrix.trace M)
  set d := f (Matrix.det M)
  have hd0 : Matrix.det M ≠ 0 := (Matrix.isUnit_iff_isUnit_det M).1 x.isUnit |>.ne_zero
  have hd : d ≠ 0 := (map_ne_zero f).2 hd0
  have hdeg : (Polynomial.C (1 : K) * Polynomial.X ^ 2 + Polynomial.C (-t) * Polynomial.X
      + Polynomial.C d).degree ≠ 0 := by
    rw [Polynomial.degree_quadratic one_ne_zero]; decide
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg
  have hα' : α ^ 2 - t * α + d = 0 := by
    simp [Polynomial.IsRoot] at hα; linear_combination hα
  set β := t - α
  have hαβ : α * β = d := by simp only [β]; linear_combination -hα'
  have hα0 : α ≠ 0 := by rintro rfl; simp at hαβ; exact hd hαβ.symm
  have hβ0 : β ≠ 0 := by rintro h; rw [h, mul_zero] at hαβ; exact hd hαβ.symm
  have htr : ∀ n, f (Matrix.trace (M ^ n)) = α ^ n + β ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n, ih with
      | 0, _ => simp; rw [map_ofNat f 2]; norm_num
      | 1, _ => simp [t, β]
      | k + 2, ih =>
        rw [trace_pow_add_two_recurrence, map_sub, map_mul, map_mul, ih (k + 1) (by omega), ih k (by omega)]
        rw [show f (Matrix.trace M) = t from rfl, show f (Matrix.det M) = d from rfl]
        simp only [β]
        linear_combination (-(α ^ k + (t - α) ^ k)) * hα'
  refine ⟨α / β, div_ne_zero hα0 hβ0, fun n => ?_⟩
  have hpow : ((x ^ n : Matrix.GeneralLinearGroup (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) = M ^ n :=
    Units.val_pow_eq_pow_val x n
  simp only [TraceSqDivDet, hpow, Matrix.det_pow, map_div₀, map_pow, htr]
  rw [show f (Matrix.det M) = d from rfl, ← hαβ]
  have hαn : α ^ n ≠ 0 := pow_ne_zero _ hα0
  have hβn : β ^ n ≠ 0 := pow_ne_zero _ hβ0
  rw [div_pow, mul_pow]
  field_simp
  ring

section Val

variable {K : Type} [Field K] (v : Valuation K NNReal)

def maxValInv (u : K) : NNReal := max (v u) (v u⁻¹)

theorem valuation_two_le_one : v (2 : K) ≤ 1 := by
  rw [show (2 : K) = 1 + 1 by norm_num]
  exact v.map_add_le (le_of_eq v.map_one) (le_of_eq v.map_one)

theorem one_le_maxValInv {u : K} (hu : u ≠ 0) : 1 ≤ maxValInv v u := by
  unfold maxValInv
  by_contra h
  push Not at h
  have h1 : v u < 1 := lt_of_le_of_lt (le_max_left _ _) h
  have h2 : v u⁻¹ < 1 := lt_of_le_of_lt (le_max_right _ _) h
  have : v u * v u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hu, map_one]
  have h3 : v u * v u⁻¹ < 1 := mul_lt_one_of_nonneg_of_lt_one_left (by positivity) h1 h2.le
  rw [this] at h3; exact lt_irrefl _ h3

theorem valuation_add_two_add_inv_le_maxValInv {u : K} (hu : u ≠ 0) : v (u + 2 + u⁻¹) ≤ maxValInv v u := by
  have h2 := (valuation_two_le_one v).trans (one_le_maxValInv v hu)
  refine v.map_add_le (v.map_add_le (le_max_left _ _) h2) (le_max_right _ _)

theorem valuation_add_two_add_inv_eq_maxValInv {u : K} (hu : u ≠ 0) (h1 : v u ≠ 1) : v (u + 2 + u⁻¹) = maxValInv v u := by
  have hi : v u⁻¹ = (v u)⁻¹ := map_inv₀ v u
  have hvu : v u ≠ 0 := (map_ne_zero v).2 hu
  rcases lt_or_gt_of_ne h1 with h | h
  · have hb : 1 < v u⁻¹ := by rw [hi]; exact one_lt_inv₀ (pos_iff_ne_zero.2 hvu) |>.2 h
    have hM : maxValInv v u = v u⁻¹ := max_eq_right (h.le.trans hb.le)
    rw [hM]
    have hs : v (u + 2) < v u⁻¹ :=
      lt_of_le_of_lt (v.map_add_le h.le (valuation_two_le_one v)) hb
    exact v.map_add_eq_of_lt_right hs
  · have hb : v u⁻¹ < 1 := by rw [hi]; exact inv_lt_one_of_one_lt₀ h
    have hM : maxValInv v u = v u := max_eq_left (hb.le.trans h.le)
    rw [hM, add_assoc]
    have hs : v (2 + u⁻¹) < v u :=
      lt_of_le_of_lt (v.map_add_le (valuation_two_le_one v) hb.le) h
    exact v.map_add_eq_of_lt_left hs

theorem valuation_add_two_add_inv_mul_eq_one_iff {u : K} (hu : u ≠ 0) {q : NNReal} (hq : q < 1) :
    v (u + 2 + u⁻¹) * q = 1 ↔ maxValInv v u * q = 1 := by
  by_cases h1 : v u = 1
  · have hM : maxValInv v u = 1 := by
      unfold maxValInv; rw [map_inv₀, h1, inv_one, max_self]
    rw [hM, one_mul]
    have : v (u + 2 + u⁻¹) * q < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (hM ▸ valuation_add_two_add_inv_le_maxValInv v hu)) hq
    exact ⟨fun h => absurd h this.ne, fun h => absurd h hq.ne⟩
  · rw [valuation_add_two_add_inv_eq_maxValInv v hu h1]

theorem maxValInv_pow (u : K) (n : ℕ) : maxValInv v (u ^ n) = maxValInv v u ^ n := by
  unfold maxValInv
  rw [← inv_pow, map_pow, map_pow]
  exact ((pow_left_mono n).map_max).symm

theorem maxValInv_inv (u : K) : maxValInv v u⁻¹ = maxValInv v u := by
  unfold maxValInv; rw [inv_inv, max_comm]

end Val

theorem eq_or_eq_inv_of_add_inv_eq {K : Type} [Field K] {A B : K} (hA : A ≠ 0) (hB : B ≠ 0)
    (h : A + A⁻¹ = B + B⁻¹) : B = A ∨ B = A⁻¹ := by
  have key : (B - A) * (B - A⁻¹) = 0 := by
    have e : (B - A) * (B - A⁻¹) = B * B - B * (A + A⁻¹) + A * A⁻¹ := by ring
    rw [e, h, mul_inv_cancel₀ hA, mul_add, mul_inv_cancel₀ hB]; ring
  rcases mul_eq_zero.1 key with k | k
  · exact Or.inl (sub_eq_zero.1 k)
  · exact Or.inr (sub_eq_zero.1 k)

theorem ordinaryIffOfPowEq_holds : OrdinaryIffOfPowEq := by
  intro l _ v E _ _ j x y qx qy a b ha hb hxy hq hvq
  obtain ⟨ρ, hρ, hx⟩ := exists_traceSqDivDet_pow_eq (j : E →+* EllAdicAlgClosure l) x
  obtain ⟨σ, hσ, hy⟩ := exists_traceSqDivDet_pow_eq (j : E →+* EllAdicAlgClosure l) y
  have tx : j (TraceSqDivDet x) = ρ + 2 + ρ⁻¹ := by simpa using hx 1
  have ty : j (TraceSqDivDet y) = σ + 2 + σ⁻¹ := by simpa using hy 1
  have hab : ρ ^ a + 2 + (ρ ^ a)⁻¹ = σ ^ b + 2 + (σ ^ b)⁻¹ := by rw [← hx a, ← hy b, hxy]
  have hor := eq_or_eq_inv_of_add_inv_eq (pow_ne_zero a hρ) (pow_ne_zero b hσ) (by linear_combination hab)
  have hM : maxValInv v ρ ^ a = maxValInv v σ ^ b := by
    rw [← maxValInv_pow, ← maxValInv_pow]
    rcases hor with h | h
    · rw [h]
    · rw [h, maxValInv_inv]
  have hQ : v (qx : EllAdicAlgClosure l) ^ a = v (qy : EllAdicAlgClosure l) ^ b := by
    rw [← map_pow, ← map_pow]
    congr 1
    exact_mod_cast hq
  have hvq' : v (qy : EllAdicAlgClosure l) < 1 := by
    by_contra h
    push Not at h
    have h1 : 1 ≤ v (qy : EllAdicAlgClosure l) ^ b := one_le_pow₀ h
    have h2 : v (qx : EllAdicAlgClosure l) ^ a < 1 := pow_lt_one₀ (by positivity) hvq (by omega)
    rw [hQ] at h2
    exact absurd h1 (not_le.2 h2)
  rw [map_mul, map_mul, tx, ty, valuation_add_two_add_inv_mul_eq_one_iff v hρ hvq, valuation_add_two_add_inv_mul_eq_one_iff v hσ hvq']
  have key : (maxValInv v ρ * v (qx : EllAdicAlgClosure l)) ^ a = (maxValInv v σ * v (qy : EllAdicAlgClosure l)) ^ b := by
    rw [mul_pow, mul_pow, hM, hQ]
  constructor
  · intro h
    rw [h, one_pow] at key
    exact (pow_eq_one_iff_of_nonneg (by positivity) (by omega)).1 key.symm
  · intro h
    rw [h, one_pow] at key
    exact (pow_eq_one_iff_of_nonneg (by positivity) (by omega)).1 key

end FunctionFieldLFunctionRoots
end G
end PadicSections
