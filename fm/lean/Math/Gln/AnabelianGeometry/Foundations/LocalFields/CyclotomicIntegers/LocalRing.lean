import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicIntegers.NormOneUnits

noncomputable section

namespace PadicSections
namespace G
namespace CyclotomicIntegersLocal

open VirtualEigenvalueFunctions₂ CyclotomicIntegersNorm CyclotomicIntegersUnits

variable (l : ℕ) [Fact l.Prime]

theorem isUnit_iff {N : ℕ} (hN : 1 ≤ N) (x : PadicCyclotomicIntegers l N) : IsUnit x ↔ ‖(x : PadicAlgCl l)‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ((u : PadicCyclotomicIntegers l N) : PadicAlgCl l) * ((↑u⁻¹ : PadicCyclotomicIntegers l N) : PadicAlgCl l) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
    have ha := norm_le_one l hN (u : PadicCyclotomicIntegers l N).2
    have hb := norm_le_one l hN (↑u⁻¹ : PadicCyclotomicIntegers l N).2
    have h2 : ‖((u : PadicCyclotomicIntegers l N) : PadicAlgCl l)‖ * ‖((↑u⁻¹ : PadicCyclotomicIntegers l N) : PadicAlgCl l)‖ = 1 := by
      rw [← norm_mul, h1, norm_one]
    by_contra hne
    have hlt : ‖((u : PadicCyclotomicIntegers l N) : PadicAlgCl l)‖ < 1 := lt_of_le_of_ne ha hne
    have := mul_le_of_le_one_right (norm_nonneg ((u : PadicCyclotomicIntegers l N) : PadicAlgCl l)) hb
    linarith
  · intro h
    have hx0 : (x : PadicAlgCl l) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
    refine IsUnit.of_mul_eq_one (b := ⟨_, inv_mem l hN x.2 h⟩) ?_
    apply Subtype.ext
    simp [hx0]

theorem nonunit_iff {N : ℕ} (hN : 1 ≤ N) (x : PadicCyclotomicIntegers l N) :
    x ∈ nonunits (PadicCyclotomicIntegers l N) ↔ ‖(x : PadicAlgCl l)‖ < 1 := by
  rw [mem_nonunits_iff, isUnit_iff l hN]
  exact ⟨fun h => lt_of_le_of_ne (norm_le_one l hN x.2) h, fun h => h.ne⟩

theorem isLocalRing {N : ℕ} (hN : 1 ≤ N) : IsLocalRing (PadicCyclotomicIntegers l N) := by
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb
  rw [nonunit_iff l hN] at *
  rw [Subring.coe_add]
  exact lt_of_le_of_lt (PadicAlgCl.isNonarchimedean l _ _) (max_lt ha hb)

theorem mem_maximalIdeal {N : ℕ} (hN : 1 ≤ N) (x : PadicCyclotomicIntegers l N) :
    letI := isLocalRing l hN
    x ∈ IsLocalRing.maximalIdeal (PadicCyclotomicIntegers l N) ↔ ‖(x : PadicAlgCl l)‖ < 1 := by
  exact nonunit_iff l hN x

end CyclotomicIntegersLocal
end G
end PadicSections
