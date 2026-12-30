import Mathlib

namespace PadicSections
namespace G

open Matrix ComplexOrder

theorem trace_map_inv_eq_star_trace {Γ : Type} [Group Γ] [Fintype Γ] {n : ℕ}
    (r : Γ →* Matrix.GeneralLinearGroup (Fin n) ℂ) (g : Γ) :
    Matrix.trace (r g⁻¹ : Matrix (Fin n) (Fin n) ℂ) =
      star (Matrix.trace (r g : Matrix (Fin n) (Fin n) ℂ)) := by
  set R : Γ → Matrix (Fin n) (Fin n) ℂ := fun h => (r h : Matrix (Fin n) (Fin n) ℂ) with hR
  have hmul : ∀ a b, R (a * b) = R a * R b := fun a b => by simp [hR]
  have hunit : ∀ a, IsUnit (R a) := fun a => Units.isUnit (r a)
  set H : Matrix (Fin n) (Fin n) ℂ := ∑ h, (R h)ᴴ * R h with hH
  have hpd : H.PosDef := Matrix.posDef_sum Finset.univ_nonempty fun h _ =>
    Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_iff_isUnit.mpr (hunit h))
  have hHu : IsUnit H := hpd.isUnit
  have hinv : (R g)ᴴ * H * R g = H := by
    rw [hH, Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
    simp only [Equiv.coe_mulRight, hmul, conjTranspose_mul]
    noncomm_ring
  have hg1 : R g⁻¹ * R g = 1 := by rw [← hmul]; simp [hR]
  have key : R g⁻¹ = H⁻¹ * (R g)ᴴ * H := by
    have h2 : H⁻¹ * (R g)ᴴ * H * R g = 1 := by
      calc H⁻¹ * (R g)ᴴ * H * R g = H⁻¹ * ((R g)ᴴ * H * R g) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hinv, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hHu)]
    have hgu := hunit g
    calc R g⁻¹ = R g⁻¹ * R g * (R g)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hgu),
            Matrix.mul_one]
      _ = H⁻¹ * (R g)ᴴ * H * R g * (R g)⁻¹ := by rw [hg1, h2]
      _ = H⁻¹ * (R g)ᴴ * H := by
          rw [Matrix.mul_assoc _ (R g), Matrix.mul_nonsing_inv _
            ((Matrix.isUnit_iff_isUnit_det _).mp hgu), Matrix.mul_one]
  show Matrix.trace (R g⁻¹) = star (Matrix.trace (R g))
  rw [key, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hHu), Matrix.mul_one,
    Matrix.trace_conjTranspose]

end G
end PadicSections
