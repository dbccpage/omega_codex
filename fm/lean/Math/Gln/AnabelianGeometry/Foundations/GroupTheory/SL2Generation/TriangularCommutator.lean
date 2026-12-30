import Gln.AnabelianGeometry.Foundations.GroupTheory.SL2Generation.AllUnipotents

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Matrix

variable {R : Type} [CommRing R]

theorem upperTriangularGLTwo_commutator (a d a' d' : Rˣ) (x y : R) :
    UpperTriangularGLTwo a d x * UpperTriangularGLTwo a' d' y * (UpperTriangularGLTwo a d x)⁻¹ * (UpperTriangularGLTwo a' d' y)⁻¹ =
      UpperTriangularGLTwo 1 1 (((a : R) * y + x * d' - a' * x - y * d) * ((d⁻¹ : Rˣ) : R) * ((d'⁻¹ : Rˣ) : R)) := by
  have e1 : UpperTriangularGLTwo a d x * UpperTriangularGLTwo a' d' y * (UpperTriangularGLTwo a d x)⁻¹ * (UpperTriangularGLTwo a' d' y)⁻¹ =
      (UpperTriangularGLTwo a d x * UpperTriangularGLTwo a' d' y) * (UpperTriangularGLTwo a' d' y * UpperTriangularGLTwo a d x)⁻¹ := by
    group
  rw [e1, upperTriangularGLTwo_mul, upperTriangularGLTwo_mul, upperTriangularGLTwo_inv, upperTriangularGLTwo_mul]
  have ha := a.mul_inv
  have hd := d.mul_inv
  have ha' := a'.mul_inv
  have hd' := d'.mul_inv
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperTriangularGLTwo_coe]
  · linear_combination (((a : R)) * (((a⁻¹ : Rˣ) : R))) * ha' + ha
  · linear_combination (-(y*((d : R))*(((d⁻¹ : Rˣ) : R))*(((d'⁻¹ : Rˣ) : R)) + ((a' : R))*x*(((d⁻¹ : Rˣ) : R))*(((d'⁻¹ : Rˣ) : R))) * (((a : R)) * (((a⁻¹ : Rˣ) : R)))) * ha' + (-(y*((d : R))*(((d⁻¹ : Rˣ) : R))*(((d'⁻¹ : Rˣ) : R)) + ((a' : R))*x*(((d⁻¹ : Rˣ) : R))*(((d'⁻¹ : Rˣ) : R)))) * ha
  · linear_combination (((d : R)) * (((d⁻¹ : Rˣ) : R))) * hd' + hd

end Hzk
end G
end PadicSections
