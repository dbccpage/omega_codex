import Gln.AnabelianGeometry.Foundations.GroupTheory.SL2Generation.UpperTriangular

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Matrix

variable {R : Type} [CommRing R]

theorem upperTriangular_conj_unipotent (a d : Rˣ) (x b : R) :
    UpperTriangularGLTwo a d x * UpperTriangularGLTwo 1 1 b * (UpperTriangularGLTwo a d x)⁻¹ =
      UpperTriangularGLTwo 1 1 ((a : R) * b * ((d⁻¹ : Rˣ) : R)) := by
  rw [upperTriangularGLTwo_inv, upperTriangularGLTwo_mul, upperTriangularGLTwo_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperTriangularGLTwo_coe]
  linear_combination (-(x * ((d⁻¹ : Rˣ) : R))) * a.mul_inv

theorem unipotent_mul_unipotent₂ (b b' : R) :
    UpperTriangularGLTwo 1 1 b * UpperTriangularGLTwo 1 1 b' = UpperTriangularGLTwo (1 : Rˣ) 1 (b + b') := by
  rw [upperTriangularGLTwo_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperTriangularGLTwo_coe]; ring

theorem unipotent_inv₂ (b : R) :
    (UpperTriangularGLTwo 1 1 b)⁻¹ = UpperTriangularGLTwo (1 : Rˣ) 1 (-b) := by
  rw [upperTriangularGLTwo_inv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperTriangularGLTwo_coe]

theorem unipotent_mem_of_closure_eq_top (H : Subgroup (GL (Fin 2) R)) (a d : Rˣ) (x : R)
    (hα : UpperTriangularGLTwo a d x ∈ H) (hρ : Subring.closure {(a : R) * ((d⁻¹ : Rˣ) : R)} = ⊤)
    (t : Rˣ) (ht : UpperTriangularGLTwo 1 1 (t : R) ∈ H) : ∀ b : R, UpperTriangularGLTwo 1 1 b ∈ H := by
  let S : Subring R :=
    { carrier := {r | ∀ y, UpperTriangularGLTwo 1 1 y ∈ H → UpperTriangularGLTwo 1 1 (r * y) ∈ H}
      mul_mem' := by
        intro r r' hr hr' y hy
        rw [mul_assoc]; exact hr _ (hr' y hy)
      one_mem' := by intro y hy; simpa using hy
      add_mem' := by
        intro r r' hr hr' y hy
        rw [add_mul, ← unipotent_mul_unipotent₂]; exact H.mul_mem (hr y hy) (hr' y hy)
      zero_mem' := by
        intro y _
        have : UpperTriangularGLTwo (1 : Rˣ) 1 (0 * y) = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [upperTriangularGLTwo_coe]
        rw [this]; exact H.one_mem
      neg_mem' := by
        intro r hr y hy
        rw [neg_mul, ← unipotent_inv₂]; exact H.inv_mem (hr y hy) }
  have hρS : (a : R) * ((d⁻¹ : Rˣ) : R) ∈ S := by
    intro y hy
    have := H.mul_mem (H.mul_mem hα hy) (H.inv_mem hα)
    rw [upperTriangular_conj_unipotent] at this
    convert this using 2; ring
  have hS : S = ⊤ := by
    rw [eq_top_iff, ← hρ, Subring.closure_le]
    simpa using hρS
  intro b
  have hb : b * ((t⁻¹ : Rˣ) : R) ∈ S := by rw [hS]; trivial
  have := hb _ ht
  rwa [mul_assoc, Units.inv_mul, mul_one] at this

end Hzk
end G
end PadicSections
