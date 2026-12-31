import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace UnimodularBezout

theorem pick {R : Type} [CommRing R] (c0 c1 s0 s1 z : R)
    (hc : ∃ x0 x1, c0 * x1 - c1 * x0 = 1) (hs : ∃ t0 t1, s0 * t0 + s1 * t1 = 1) :
    ∃ M : Matrix (Fin 2) (Fin 2) R, M.det = 1 ∧
      s0 * (M 0 0 * c0 + M 0 1 * c1) + s1 * (M 1 0 * c0 + M 1 1 * c1) = z := by
  obtain ⟨x0, x1, hx⟩ := hc
  obtain ⟨t0, t1, ht⟩ := hs
  refine ⟨!![(z * t0 - s1) * x1 + t0 * c1, -((z * t0 - s1) * x0) - t0 * c0;
    (z * t1 + s0) * x1 + t1 * c1, -((z * t1 + s0) * x0) - t1 * c0], ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    linear_combination (c0 * x1 - c1 * x0) * ht + hx
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    linear_combination z * (c0 * x1 - c1 * x0) * ht + z * hx

theorem exists_det_eq_one_of_isUnit {R : Type} [CommRing R] (c : Fin 2 → R) (h : ∃ i, IsUnit (c i)) :
    ∃ x0 x1, c 0 * x1 - c 1 * x0 = 1 := by
  obtain ⟨i, hu⟩ := h
  fin_cases i
  · exact ⟨0, (hu.unit⁻¹ : Rˣ), by simpa using hu.mul_val_inv⟩
  · exact ⟨-((hu.unit⁻¹ : Rˣ) : R), 0, by simpa using hu.mul_val_inv⟩

theorem exists_dot_eq_one_of_isUnit {R : Type} [CommRing R] (s : Fin 2 → R) (h : ∃ i, IsUnit (s i)) :
    ∃ t0 t1, s 0 * t0 + s 1 * t1 = 1 := by
  obtain ⟨i, hu⟩ := h
  fin_cases i
  · exact ⟨(hu.unit⁻¹ : Rˣ), 0, by simpa using hu.mul_val_inv⟩
  · exact ⟨0, (hu.unit⁻¹ : Rˣ), by simpa using hu.mul_val_inv⟩

theorem unit_of_sum {R : Type} [CommRing R] [IsLocalRing R] (a b : Fin 2 → R)
    (h : IsUnit (a 0 * b 0 + a 1 * b 1)) : ∃ i, IsUnit (b i) := by
  by_contra hn
  push_neg at hn
  apply (IsLocalRing.mem_maximalIdeal _).1 _ h
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_left _ _ ?_)
  · exact (IsLocalRing.mem_maximalIdeal _).2 (hn 0)
  · exact (IsLocalRing.mem_maximalIdeal _).2 (hn 1)

end UnimodularBezout
end G
end PadicSections
