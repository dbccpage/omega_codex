import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.Statement

namespace PadicSections
namespace G

open Polynomial

theorem exists_monic_fixed_coeff_of_iterate_eq {F : Type} [Field F] (σ : F ≃+* F) (r : ℕ) (hr : 0 < r) (y : F)
    (hy : (σ : F → F)^[r] y = y) :
    ∃ p : F[X], p.Monic ∧ p.eval y = 0 ∧ ∀ n, σ (p.coeff n) = p.coeff n := by
  set f : ℕ → F[X] := fun i => X - C ((σ : F → F)^[i] y) with hf
  refine ⟨∏ i ∈ Finset.range r, f i, ?_, ?_, ?_⟩
  · exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  · rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.2 hr) (by simp [hf])
  · have hmap : (∏ i ∈ Finset.range r, f i).map (σ : F →+* F) = ∏ i ∈ Finset.range r, f i := by
      rw [Polynomial.map_prod]
      have h1 : ∀ i, (f i).map (σ : F →+* F) = f (i + 1) := by
        intro i
        simp only [hf, Polynomial.map_sub, map_X, map_C, Function.iterate_succ_apply']
        rfl
      simp_rw [h1]
      have h0 : f 0 ≠ 0 := (monic_X_sub_C _).ne_zero
      have e1 := Finset.prod_range_succ' f r
      have e2 := Finset.prod_range_succ f r
      have hfr : f r = f 0 := by simp [hf, hy]
      rw [hfr] at e2
      exact mul_right_cancel₀ h0 (e1.symm.trans e2)
    intro n
    have := congrArg (fun q => q.coeff n) hmap
    simpa [coeff_map] using this

end G
end PadicSections
