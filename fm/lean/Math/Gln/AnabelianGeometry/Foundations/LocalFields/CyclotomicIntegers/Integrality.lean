import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicIntegers.Statement

noncomputable section

namespace PadicSections
namespace G
namespace CyclotomicIntegersNorm

open VirtualEigenvalueFunctions₂

variable (l : ℕ) [Fact l.Prime]

abbrev iK : ℤ_[l] →+* PadicAlgCl l := (algebraMap ℚ_[l] (PadicAlgCl l)).comp PadicInt.Coe.ringHom

theorem norm_padicIntEmbedding₃ (a : ℤ_[l]) : ‖iK l a‖ = ‖a‖ := by
  simp only [iK, RingHom.comp_apply]
  rw [show algebraMap ℚ_[l] (PadicAlgCl l) (PadicInt.Coe.ringHom a) = ((a : ℚ_[l]) : PadicAlgCl l)
    from rfl, PadicAlgCl.norm_extends]
  rfl

def ball : Subring (PadicAlgCl l) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    exact (PadicAlgCl.isNonarchimedean l a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem norm_root {N : ℕ} (hN : 1 ≤ N) {x : PadicAlgCl l} (hx : x ^ N = 1) : ‖x‖ = 1 := by
  have h : ‖x‖ ^ N = 1 := by rw [← norm_pow, hx, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h

theorem norm_le_one {N : ℕ} (hN : 1 ≤ N) {x : PadicAlgCl l} (hx : x ∈ PadicCyclotomicIntegers l N) : ‖x‖ ≤ 1 := by
  have : PadicCyclotomicIntegers l N ≤ ball l := by
    refine Subring.closure_le.2 ?_
    rintro y (⟨a, rfl⟩ | hy)
    · show ‖iK l a‖ ≤ 1
      rw [norm_padicIntEmbedding₃]; exact PadicInt.norm_le_one a
    · show ‖y‖ ≤ 1
      rw [norm_root l hN hy]
  exact this hx

example : Algebra ℤ_[l] (PadicAlgCl l) := inferInstance

theorem algebraMap_eq (a : ℤ_[l]) : algebraMap ℤ_[l] (PadicAlgCl l) a = iK l a := rfl

example : IsScalarTower ℤ_[l] ℚ_[l] (PadicAlgCl l) := inferInstance

theorem isIntegral {N : ℕ} (hN : 1 ≤ N) {x : PadicAlgCl l} (hx : x ∈ PadicCyclotomicIntegers l N) :
    IsIntegral ℤ_[l] x := by
  have : PadicCyclotomicIntegers l N ≤ (integralClosure ℤ_[l] (PadicAlgCl l)).toSubring := by
    refine Subring.closure_le.2 ?_
    rintro y (⟨a, rfl⟩ | hy)
    · exact isIntegral_algebraMap (x := a)
    · refine ⟨Polynomial.X ^ N - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), ?_⟩
      have hy' : y ^ N = 1 := hy
      simp [hy']
  exact this hx

end CyclotomicIntegersNorm
end G
end PadicSections
