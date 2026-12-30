import Mathlib

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace TwoByTwoEigenvalues

theorem charpoly_fin_two_split_iff_trace_det {K L : Type} [Field K] [Field L] (f : K →+* L) (A : Matrix (Fin 2) (Fin 2) K)
    (a b : L) : A.charpoly.map f = (X - C a) * (X - C b) ↔ f A.trace = a + b ∧ f A.det = a * b := by
  rw [Matrix.charpoly_fin_two]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X]
  constructor
  · intro h
    have e : (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + C (a * b) := by
      rw [C_add, C_mul]; ring
    rw [e] at h
    have h1 := congrArg (fun p => Polynomial.coeff p 1) h
    have h0 := congrArg (fun p => Polynomial.coeff p 0) h
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C] at h1 h0
    norm_num at h1 h0
    constructor
    · first | exact h1 | linear_combination h1 | linear_combination -h1
    · first | exact h0 | linear_combination h0 | linear_combination -h0
  · rintro ⟨h1, h2⟩
    rw [h1, h2, C_add, C_mul]
    ring

theorem exists_split {K L : Type} [Field K] [Field L] [IsAlgClosed L] (f : K →+* L)
    (A : Matrix (Fin 2) (Fin 2) K) : ∃ a b : L, A.charpoly.map f = (X - C a) * (X - C b) := by
  have hd : (X ^ 2 - C (f A.trace) * X + C (f A.det) : L[X]).degree = 2 := by compute_degree!
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (X ^ 2 - C (f A.trace) * X + C (f A.det) : L[X])
    (by rw [hd]; norm_num)
  refine ⟨a, f A.trace - a, (charpoly_fin_two_split_iff_trace_det f A a _).2 ⟨by ring, ?_⟩⟩
  simp [IsRoot, eval_add, eval_sub, eval_mul, eval_pow] at ha
  linear_combination ha

theorem trace_pow_of {K L : Type} [Field K] [Field L] (f : K →+* L) (A : Matrix (Fin 2) (Fin 2) K)
    (a b : L) (h1 : f A.trace = a + b) (h2 : f A.det = a * b) :
    ∀ k : ℕ, f (A ^ k).trace = a ^ k + b ^ k := by
  have hch := Matrix.aeval_self_charpoly A
  rw [Matrix.charpoly_fin_two] at hch
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C] at hch
  have hA2 : A ^ 2 = algebraMap K (Matrix (Fin 2) (Fin 2) K) A.trace * A -
      algebraMap K (Matrix (Fin 2) (Fin 2) K) A.det := by
    rw [sub_add, sub_eq_zero] at hch
    exact hch
  have key : ∀ k : ℕ, (A ^ (k + 2)).trace = A.trace * (A ^ (k + 1)).trace - A.det * (A ^ k).trace := by
    intro k
    rw [show A ^ (k + 2) = A ^ k * A ^ 2 by rw [pow_add], hA2, ← Algebra.smul_def,
      Algebra.algebraMap_eq_smul_one, mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one,
      ← pow_succ, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · simp only [pow_zero, Matrix.trace_one, Fintype.card_fin, map_natCast]; norm_num
    · simpa using h1
    · rw [key, map_sub, map_mul, map_mul, ih (k + 1) (by omega), ih k (by omega), h1, h2]
      ring

theorem charpoly_fin_two_pow_split {K L : Type} [Field K] [Field L] (f : K →+* L) (A : Matrix (Fin 2) (Fin 2) K)
    (a b : L) (h : A.charpoly.map f = (X - C a) * (X - C b)) (k : ℕ) :
    (A ^ k).charpoly.map f = (X - C (a ^ k)) * (X - C (b ^ k)) := by
  obtain ⟨h1, h2⟩ := (charpoly_fin_two_split_iff_trace_det f A a b).1 h
  refine (charpoly_fin_two_split_iff_trace_det f _ _ _).2 ⟨trace_pow_of f A a b h1 h2 k, ?_⟩
  rw [Matrix.det_pow, map_pow, h2, mul_pow]

theorem charpoly_fin_two_inv_split {K L : Type} [Field K] [Field L] (f : K →+* L) (A : Matrix (Fin 2) (Fin 2) K)
    (hA : A.det ≠ 0) (a b : L) (h : A.charpoly.map f = (X - C a) * (X - C b)) :
    (A⁻¹).charpoly.map f = (X - C a⁻¹) * (X - C b⁻¹) := by
  obtain ⟨h1, h2⟩ := (charpoly_fin_two_split_iff_trace_det f A a b).1 h
  have hab : a * b ≠ 0 := by rw [← h2]; exact (map_ne_zero f).2 hA
  have ha : a ≠ 0 := left_ne_zero_of_mul hab
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  refine (charpoly_fin_two_split_iff_trace_det f _ _ _).2 ⟨?_, ?_⟩
  · rw [Matrix.inv_def, Matrix.trace_smul, Matrix.trace_fin_two, Matrix.adjugate_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const,
      smul_eq_mul, Ring.inverse_eq_inv', map_mul, map_inv₀]
    rw [Matrix.trace_fin_two] at h1
    rw [h2, add_comm (A 1 1), h1]
    field_simp
    ring
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, h2, mul_inv]

theorem nthRoots_psum {K : Type} [Field K] [IsAlgClosed K] [CharZero K] (d : ℕ) (e : K)
    (m : ℕ) (hm : 1 ≤ m) :
    ((nthRoots d e).map (· ^ m)).sum = if d ∣ m then (d : K) * e ^ (m / d) else 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : ¬ (0 ∣ m) := by rw [Nat.zero_dvd]; omega
    rw [if_neg this, nthRoots, pow_zero, ← C_1, ← C_sub, roots_C]
    simp
  · haveI : NeZero (d : K) := ⟨by exact_mod_cast hd.ne'⟩
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq e hd
    obtain ⟨ζ, hζr⟩ := IsAlgClosed.exists_root (cyclotomic d K)
      (by rw [degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.2 hd).ne')
    have hζ : IsPrimitiveRoot ζ d := (isRoot_cyclotomic_iff).1 hζr
    rw [hζ.nthRoots_eq hα, Multiset.map_map]
    change (∑ i ∈ Finset.range d, (fun x : K => x ^ m) (ζ ^ i * α)) = _
    have hterm : ∀ i, (fun x : K => x ^ m) (ζ ^ i * α) = (ζ ^ m) ^ i * α ^ m := by
      intro i
      simp only
      rw [mul_pow, ← pow_mul, mul_comm i m, pow_mul]
    simp only [hterm]
    rw [← Finset.sum_mul]
    split_ifs with hdm
    · have h1 : ζ ^ m = 1 := (hζ.pow_eq_one_iff_dvd m).2 hdm
      rw [h1]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [← hα, ← pow_mul, Nat.mul_div_cancel' hdm]
    · have h1 : ζ ^ m ≠ 1 := fun h => hdm ((hζ.pow_eq_one_iff_dvd m).1 h)
      rw [geom_sum_eq h1, ← pow_mul, mul_comm m d, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
        zero_div, zero_mul]

theorem trace_of_charpoly_fin_four {K L : Type} [Field K] [Field L] [IsAlgClosed L] (f : K →+* L)
    (N : Matrix (Fin 4) (Fin 4) K) (u v : L)
    (h : N.charpoly.map f = (X - C 1) ^ 2 * (X - C u) * (X - C v)) : f N.trace = 2 + u + v := by
  rw [AddMonoidHom.map_trace f N, Matrix.trace_eq_sum_roots_charpoly, Matrix.charpoly_map, h]
  have e : (X - C 1) ^ 2 * (X - C u) * (X - C v) =
      (({1, 1, u, v} : Multiset L).map fun a => X - C a).prod := by
    simp; ring
  rw [e, roots_multiset_prod_X_sub_C]
  simp
  ring

theorem eq_one_or_eq_or_eq_of_eval_quartic {L : Type} [Field L] (u v x : L)
    (h : eval x ((X - C 1) ^ 2 * (X - C u) * (X - C v)) = 0) : x = 1 ∨ x = u ∨ x = v := by
  simp [eval_mul, eval_pow, eval_sub, sub_eq_zero] at h
  tauto

theorem tau_inv {K : Type} [Field K] (A : Matrix (Fin 2) (Fin 2) K) (hA : A.det ≠ 0) :
    A⁻¹.trace ^ 2 / A⁻¹.det = A.trace ^ 2 / A.det := by
  have ht : A⁻¹.trace = A.trace / A.det := by
    rw [Matrix.inv_def, Matrix.trace_smul, Matrix.trace_fin_two, Matrix.adjugate_fin_two,
      Matrix.trace_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, Ring.inverse_eq_inv']
    rw [div_eq_inv_mul, add_comm (A 1 1)]
  rw [ht, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  field_simp

theorem tau_conj {K : Type} [Field K] (P A : Matrix.GeneralLinearGroup (Fin 2) K) :
    ((P⁻¹ * A * P : Matrix.GeneralLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).trace ^ 2 /
        ((P⁻¹ * A * P : Matrix.GeneralLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det =
      (A : Matrix (Fin 2) (Fin 2) K).trace ^ 2 / (A : Matrix (Fin 2) (Fin 2) K).det := by
  have h1 : ((P : Matrix (Fin 2) (Fin 2) K) * ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K)) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : (((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det *
      (P : Matrix (Fin 2) (Fin 2) K).det) = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, h1, one_mul, Matrix.det_mul,
    Matrix.det_mul]
  congr 1
  linear_combination (A : Matrix (Fin 2) (Fin 2) K).det * h2

end TwoByTwoEigenvalues
end G
end PadicSections
