import Mathlib

noncomputable section
open Classical

namespace PadicSections.G.ZarhinThetaJacobians

namespace SeparableClosureCriteria

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem sep_of_bot {a : Ω} (h : IsSeparable (⊥ : IntermediateField K Ω) a) : IsSeparable K a := by
  haveI : Algebra.IsSeparable K (⊥ : IntermediateField K Ω) :=
    Algebra.IsSeparable.of_algHom (f := (IntermediateField.botEquiv K Ω).toAlgHom)
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable (F := K) h

theorem sep_of_pow {p : ℕ} [CharP Ω p] {r : Ω} {m : ℕ} (hm : ¬ p ∣ m)
    (h : IsSeparable K (r ^ m)) : IsSeparable K r := by
  by_cases hr : r = 0
  · subst hr
    simpa using isSeparable_algebraMap (F := K) (K := Ω) 0
  set S := separableClosure K Ω
  set s : S := ⟨r ^ m, h⟩ with hs
  have hs0 : s ≠ 0 := by
    intro h0
    have : r ^ m = 0 := congrArg (fun t : S => (t : Ω)) h0
    exact hr (pow_eq_zero_iff'.1 this).1
  have hm0 : (m : S) ≠ 0 := by
    intro h0
    have h1 : ((m : S) : Ω) = 0 := by rw [h0]; rfl
    have h2 : (m : Ω) = 0 := by simpa using h1
    exact hm ((CharP.cast_eq_zero_iff Ω p m).1 h2)
  have hP := Polynomial.separable_X_pow_sub_C s hm0 hs0
  have hroot : Polynomial.aeval r (Polynomial.X ^ m - Polynomial.C s) = 0 := by
    simp [hs]
  have hS : IsSeparable S r := hP.of_dvd (minpoly.dvd S r hroot)
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable (F := K) hS

theorem le_sepCl {F : IntermediateField K Ω} (h : ∀ a ∈ F, IsSeparable K a) :
    F ≤ separableClosure K Ω := fun a ha => (mem_separableClosure_iff).2 (h a ha)

end SeparableClosureCriteria

end PadicSections.G.ZarhinThetaJacobians
