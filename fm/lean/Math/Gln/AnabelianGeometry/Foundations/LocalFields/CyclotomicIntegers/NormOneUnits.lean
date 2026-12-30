import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicIntegers.Integrality

noncomputable section

namespace PadicSections
namespace G
namespace CyclotomicIntegersUnits

open VirtualEigenvalueFunctions₂ CyclotomicIntegersNorm Polynomial

variable (l : ℕ) [Fact l.Prime]

def ONa (N : ℕ) : Subalgebra ℤ_[l] (PadicAlgCl l) :=
  { PadicCyclotomicIntegers l N with algebraMap_mem' := fun a => Subring.subset_closure (Or.inl ⟨a, rfl⟩) }

theorem mem_cyclotomicSubalgebra_iff {N : ℕ} {x : PadicAlgCl l} : x ∈ ONa l N ↔ x ∈ PadicCyclotomicIntegers l N := Iff.rfl

theorem aeval_mem {N : ℕ} {x : PadicAlgCl l} (hx : x ∈ PadicCyclotomicIntegers l N) (g : ℤ_[l][X]) :
    aeval x g ∈ PadicCyclotomicIntegers l N := by
  have := aeval_subalgebra_coe g (ONa l N) ⟨x, hx⟩
  rw [← mem_cyclotomicSubalgebra_iff, ← this]
  exact Subtype.property _

theorem norm_coeff_zero {N : ℕ} (hN : 1 ≤ N) {x : PadicAlgCl l} (hx : x ∈ PadicCyclotomicIntegers l N) :
    ‖x‖ = ‖((minpoly ℤ_[l] x).coeff 0 : ℚ_[l])‖ ^ (1 / (minpoly ℤ_[l] x).natDegree : ℝ) := by
  have hi := isIntegral l hN hx
  have hm := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[l] hi
  have h := spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow ℚ_[l] (PadicAlgCl l) x
  rw [hm, coeff_map, (minpoly.monic hi).natDegree_map] at h
  exact h

theorem inv_mem {N : ℕ} (hN : 1 ≤ N) {x : PadicAlgCl l} (hx : x ∈ PadicCyclotomicIntegers l N) (h1 : ‖x‖ = 1) :
    x⁻¹ ∈ PadicCyclotomicIntegers l N := by
  have hi := isIntegral l hN hx
  set f := minpoly ℤ_[l] x with hf
  have hd : 0 < f.natDegree := minpoly.natDegree_pos hi
  have hc : ‖(f.coeff 0 : ℚ_[l])‖ = 1 := by
    have h := norm_coeff_zero l hN hx
    rw [h1] at h
    have h0 : (0 : ℝ) ≤ ‖(f.coeff 0 : ℚ_[l])‖ := norm_nonneg _
    rw [one_div] at h
    have := Real.rpow_inv_natCast_pow h0 hd.ne'
    rw [← h, one_pow] at this
    exact this.symm
  have hu : IsUnit (f.coeff 0) := PadicInt.isUnit_iff.2 hc
  have hf0 : aeval x f = 0 := minpoly.aeval ℤ_[l] x
  have hsplit := X_mul_divX_add f
  rw [← hsplit] at hf0
  simp only [map_add, map_mul, aeval_X, aeval_C] at hf0
  set g := aeval x (divX f)
  set u := hu.unit
  have hx1 : x * (-(algebraMap ℤ_[l] (PadicAlgCl l) (↑u⁻¹ : ℤ_[l])) * g) = 1 := by
    have e : x * g = -(algebraMap ℤ_[l] (PadicAlgCl l) (f.coeff 0)) := eq_neg_of_add_eq_zero_left hf0
    calc x * (-(algebraMap ℤ_[l] (PadicAlgCl l) (↑u⁻¹ : ℤ_[l])) * g)
        = -(algebraMap ℤ_[l] (PadicAlgCl l) (↑u⁻¹ : ℤ_[l])) * (x * g) := by ring
      _ = algebraMap ℤ_[l] (PadicAlgCl l) ((↑u⁻¹ : ℤ_[l]) * f.coeff 0) := by rw [e, map_mul]; ring
      _ = 1 := by rw [show f.coeff 0 = (u : ℤ_[l]) from rfl, Units.inv_mul, map_one]
  rw [inv_eq_of_mul_eq_one_right hx1]
  refine (PadicCyclotomicIntegers l N).mul_mem ((PadicCyclotomicIntegers l N).neg_mem ?_) (aeval_mem l hx _)
  exact Subring.subset_closure (Or.inl ⟨_, rfl⟩)

end CyclotomicIntegersUnits
end G
end PadicSections
