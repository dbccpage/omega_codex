import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.TraceForm.Part01

noncomputable section

namespace PadicSections.G.NondegenerateForm

open PadicSections.G.RegularTraceForm

variable {A : Type} [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]

theorem regularTraceForm_nondegenerate_of_isSemisimpleRing [IsSemisimpleRing A] : (regularTraceForm₂ (A := A)).Nondegenerate := by
  have key : ∀ x : A, (∀ y, regularTrace₂ (x * y) = 0) → x = 0 := by
    intro x hx
    have hl : ∀ a : A, ∀ y, regularTrace₂ (a * x * y) = 0 := by
      intro a y
      rw [mul_assoc, regularTrace₂_comm, mul_assoc]
      exact hx _
    obtain ⟨e, he, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {x})
    have heI : e ∈ Ideal.span {x} := by rw [hI]; exact Ideal.subset_span rfl
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp heI
    have hne : IsNilpotent e := by
      rw [← ha]
      exact isNilpotent_of_regularTrace_mul_eq_zero _ (hl a)
    obtain ⟨N, hN⟩ := hne
    have he0 : e = 0 := by
      rcases N with _ | N
      · have : (1 : A) = 0 := by simpa using hN
        rw [← mul_one e, this, mul_zero]
      · rw [he.pow_succ_eq] at hN
        exact hN
    have hx0 : x ∈ Ideal.span {x} := Ideal.subset_span rfl
    rw [hI, he0, Ideal.span_singleton_eq_bot.mpr rfl] at hx0
    exact hx0
  refine ⟨fun x hx => key x fun y => hx y, fun y hy => key y fun x => ?_⟩
  rw [regularTrace₂_comm]
  exact hy x

end PadicSections.G.NondegenerateForm
