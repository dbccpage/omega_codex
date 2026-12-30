import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open scoped nonZeroDivisors

theorem exists_pow_eq_span_singleton_of_finite_classGroup {O : Type} [CommRing O] [IsDedekindDomain O] [Finite (ClassGroup O)]
    (I : Ideal O) (hI : I ≠ ⊥) : ∃ n : ℕ, 0 < n ∧ ∃ s : O, I ^ n = Ideal.span {s} := by
  let J : (Ideal O)⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
  let c := ClassGroup.mk0 J
  refine ⟨orderOf c, orderOf_pos c, ?_⟩
  have h1 : ClassGroup.mk0 (J ^ orderOf c) = 1 := by rw [map_pow]; exact pow_orderOf_eq_one c
  rw [ClassGroup.mk0_eq_one_iff] at h1
  obtain ⟨s, hs⟩ := h1
  refine ⟨s, ?_⟩
  have e : ((J ^ orderOf c : (Ideal O)⁰) : Ideal O) = I ^ orderOf c := by simp [J]
  rw [← e]
  exact hs

end Hzk
end G
end PadicSections
