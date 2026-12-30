import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.SquareRoots.Conjugate

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Polynomial

variable {l : ℕ} [Fact l.Prime]

theorem exists_map_eq_sqrt_of_norm_sub_one_le {E : Type} [Field E] [Algebra ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (d : E)
    (s : EllAdicAlgClosure l) (hs : s ^ 2 = j d) (hs1 : ‖s - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2) : ∃ e : E, j e = s := by
  set F : IntermediateField ℚ_[l] (EllAdicAlgClosure l) := j.fieldRange with hF
  by_cases hr : s ∈ Set.range (algebraMap F (EllAdicAlgClosure l))
  · obtain ⟨⟨x, hx⟩, rfl⟩ := hr
    obtain ⟨e, he⟩ := (AlgHom.mem_fieldRange).1 hx
    exact ⟨e, he⟩
  · have hc : j d ∈ F := (AlgHom.mem_fieldRange).2 ⟨d, rfl⟩
    have hy := aeval_neg_minpoly_eq_zero_of_sq_eq (F := F) s ⟨j d, hc⟩ hs hr
    have hK : ∀ x : EllAdicAlgClosure l, IsIntegral F x ∧ ((minpoly F x).map (algebraMap F (EllAdicAlgClosure l))).Splits :=
      fun x => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
    obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval hK hy
    have hb : Function.Bijective φ := Algebra.IsAlgebraic.algHom_bijective φ
    let ψ : EllAdicAlgClosure l ≃ₐ[ℚ_[l]] EllAdicAlgClosure l := AlgEquiv.ofBijective (φ.restrictScalars ℚ_[l]) hb
    have hψs : ψ s = -s := hφ
    have hψ : ψ (s - 1) = -s - 1 := by rw [map_sub, map_one, hψs]
    have h2 : ‖-s - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2 := by rw [← hψ, norm_algEquiv_ellAdicAlgClosure]; exact hs1
    have heq := eq_of_sq_eq_sq_of_near_one s (-s) (by ring) hs1 h2
    have hs0 : s = 0 := by
      have : (2 : EllAdicAlgClosure l) * s = 0 := by linear_combination heq
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h two_ne_zero
      · exact h
    rw [hs0] at hs1
    have h0 := norm_prime_Om_pos l
    have h1 := norm_prime_Om_lt_one l
    simp at hs1
    nlinarith

end FunctionFieldLFunctionRoots
end G
end PadicSections
