import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.Statements

noncomputable section

namespace PadicSections
namespace G

theorem matrix_two_mul_self_eq_trace_smul_sub_det {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M * M = Matrix.trace M • M - Matrix.det M • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

theorem trace_pow_add_two_recurrence {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    Matrix.trace (M ^ (n + 2)) = Matrix.trace M * Matrix.trace (M ^ (n + 1)) -
      Matrix.det M * Matrix.trace (M ^ n) := by
  have h : M ^ (n + 2) = Matrix.trace M • M ^ (n + 1) - Matrix.det M • M ^ n := by
    rw [pow_add, sq, matrix_two_mul_self_eq_trace_smul_sub_det, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      pow_succ]
  rw [h, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]

theorem traceSqDivDet_pow_eq_eigenvalue_ratio {E : Type} [Field E] (x : Matrix.GeneralLinearGroup (Fin 2) E) :
    ∃ ρ : AlgebraicClosure E, ρ ≠ 0 ∧ ∀ n : ℕ,
      algebraMap E (AlgebraicClosure E) (TraceSqDivDet (x ^ n)) = ρ ^ n + 2 + (ρ ^ n)⁻¹ := by
  set M : Matrix (Fin 2) (Fin 2) E := (x : Matrix (Fin 2) (Fin 2) E)
  set f := algebraMap E (AlgebraicClosure E)
  set t := f (Matrix.trace M)
  set d := f (Matrix.det M)
  have hd0 : Matrix.det M ≠ 0 := (Matrix.isUnit_iff_isUnit_det M).1 x.isUnit |>.ne_zero
  have hd : d ≠ 0 := (map_ne_zero f).2 hd0
  have hdeg : (Polynomial.C (1 : AlgebraicClosure E) * Polynomial.X ^ 2 + Polynomial.C (-t) * Polynomial.X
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

end G
end PadicSections
