import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Matrix

variable {R : Type} [CommRing R]

def UpperTriangularGLTwo (a d : Rˣ) (x : R) : GL (Fin 2) R where
  val := !![(a : R), x; 0, (d : R)]
  inv := !![((a⁻¹ : Rˣ) : R), -x * (a⁻¹ : Rˣ) * (d⁻¹ : Rˣ); 0, ((d⁻¹ : Rˣ) : R)]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | ring1 | linear_combination (-(x * ((d⁻¹ : Rˣ) : R))) * a.mul_inv | linear_combination (-(x * ((a⁻¹ : Rˣ) : R))) * d.mul_inv | linear_combination (-(x * ((d⁻¹ : Rˣ) : R))) * a.inv_mul | linear_combination (-(x * ((a⁻¹ : Rˣ) : R))) * d.inv_mul | skip
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> first | ring1 | linear_combination (-(x * ((d⁻¹ : Rˣ) : R))) * a.mul_inv | linear_combination (-(x * ((a⁻¹ : Rˣ) : R))) * d.mul_inv | linear_combination (-(x * ((d⁻¹ : Rˣ) : R))) * a.inv_mul | linear_combination (-(x * ((a⁻¹ : Rˣ) : R))) * d.inv_mul | skip

theorem upperTriangularGLTwo_coe (a d : Rˣ) (x : R) :
    ((UpperTriangularGLTwo a d x : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![(a : R), x; 0, (d : R)] := rfl

theorem upperTriangularGLTwo_mul (a d a' d' : Rˣ) (x x' : R) :
    UpperTriangularGLTwo a d x * UpperTriangularGLTwo a' d' x' = UpperTriangularGLTwo (a * a') (d * d') (a * x' + x * d') := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [upperTriangularGLTwo_coe, Matrix.mul_apply, Fin.sum_univ_two, Units.val_mul]

theorem upperTriangularGLTwo_inv (a d : Rˣ) (x : R) :
    (UpperTriangularGLTwo a d x)⁻¹ = UpperTriangularGLTwo a⁻¹ d⁻¹ (-x * (a⁻¹ : Rˣ) * (d⁻¹ : Rˣ)) := by
  rw [inv_eq_iff_mul_eq_one, upperTriangularGLTwo_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperTriangularGLTwo_coe] <;> first | ring1 | linear_combination (-(x * ((d⁻¹ : Rˣ) : R))) * a.mul_inv | linear_combination (-(x * ((a⁻¹ : Rˣ) : R))) * d.mul_inv | linear_combination (-(x * ((d⁻¹ : Rˣ) : R))) * a.inv_mul | linear_combination (-(x * ((a⁻¹ : Rˣ) : R))) * d.inv_mul | skip

theorem exists_upperTriangular_of_lower_left_eq_zero (g : GL (Fin 2) R) (h : (g : Matrix (Fin 2) (Fin 2) R) 1 0 = 0) :
    ∃ (a d : Rˣ) (x : R), g = UpperTriangularGLTwo a d x ∧ (a : R) = (g : Matrix (Fin 2) (Fin 2) R) 0 0 ∧
      (d : R) = (g : Matrix (Fin 2) (Fin 2) R) 1 1 ∧ x = (g : Matrix (Fin 2) (Fin 2) R) 0 1 := by
  have hdet : IsUnit ((g : Matrix (Fin 2) (Fin 2) R).det) := by
    have := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
    exact this
  rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at hdet
  obtain ⟨a, ha⟩ := isUnit_of_mul_isUnit_left hdet
  obtain ⟨d, hd⟩ := isUnit_of_mul_isUnit_right hdet
  refine ⟨a, d, _, ?_, ha, hd, rfl⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperTriangularGLTwo_coe, ha, hd, h]

end Hzk
end G
end PadicSections
