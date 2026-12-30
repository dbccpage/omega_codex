import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticUniformizers.GeneralChart

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {f : K[X]}

theorem curve_x_sub_const_ne_zero (C : KCurve K F f) (c : K) : C.x - algebraMap K F c ≠ 0 := by
  intro h; apply C.tr; rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap c

theorem curve_x_inv_sub_const_ne_zero (C : KCurve K F f) (c : K) : C.x⁻¹ - algebraMap K F c ≠ 0 := by
  intro h; apply C.tr
  have : C.x = algebraMap K F c⁻¹ := by rw [map_inv₀, ← sub_eq_zero.1 h, inv_inv]
  rw [this]; exact isAlgebraic_algebraMap _

theorem curve_x_ne_zero₃ (C : KCurve K F f) : C.x ≠ 0 := by
  have := curve_x_sub_const_ne_zero C 0; rwa [map_zero, sub_zero] at this

theorem curve_y_ne_zero₂ (C : KCurve K F f) (hf : f ≠ 0) : C.y ≠ 0 := by
  intro h; apply C.tr; exact ⟨f, hf, by rw [← C.eq, h, zero_pow two_ne_zero]⟩

theorem curve_equation_at_infinity (C : KCurve K F f) (g : ℕ) (hd : f.natDegree ≤ 2 * g + 2) :
    (C.y / C.x ^ (g + 1)) ^ 2 = aeval C.x⁻¹ (reflect (2 * g + 2) f) := by
  have hx0 := curve_x_ne_zero₃ C
  letI : Invertible C.x := invertibleOfNonzero hx0
  have h := eval₂_reflect_mul_pow (algebraMap K F) C.x (2 * g + 2) f hd
  rw [invOf_eq_inv, ← aeval_def, ← aeval_def, ← C.eq] at h
  rw [div_pow, ← pow_mul, div_eq_iff (pow_ne_zero _ hx0), show (g + 1) * 2 = 2 * g + 2 by ring]
  exact h.symm

theorem adjoin_chart_at_infinity_eq_top (C : KCurve K F f) (g : ℕ) :
    IntermediateField.adjoin K ({C.x⁻¹, C.y / C.x ^ (g + 1)} : Set F) = ⊤ := by
  have hx0 := curve_x_ne_zero₃ C
  set E := IntermediateField.adjoin K ({C.x⁻¹, C.y / C.x ^ (g + 1)} : Set F)
  have hx1 : C.x⁻¹ ∈ E := IntermediateField.subset_adjoin _ _ (by simp)
  have hw : C.y / C.x ^ (g + 1) ∈ E := IntermediateField.subset_adjoin _ _ (by simp)
  have hxE : C.x ∈ E := by simpa using E.inv_mem hx1
  have hyE : C.y ∈ E := by
    have := E.mul_mem hw (pow_mem hxE (g + 1))
    rwa [div_mul_cancel₀ _ (pow_ne_zero _ hx0)] at this
  rw [eq_top_iff, ← C.gen, IntermediateField.adjoin_le_iff]
  rintro z (rfl | rfl)
  · exact hxE
  · exact hyE

theorem reflect_simple_root_at_zero (g : ℕ) (hf : f ≠ 0)
    (hdeg : f.natDegree = 2 * g + 1 ∨ f.natDegree = 2 * g + 2) :
    (reflect (2 * g + 2) f).eval 0 = 0 → ∃ P1 : K[X],
      reflect (2 * g + 2) f = (X - C 0) * P1 ∧ P1.eval 0 ≠ 0 := by
  intro h0
  have hc0 : (reflect (2 * g + 2) f).coeff 0 = 0 := by rwa [coeff_zero_eq_eval_zero]
  have hc : f.coeff (2 * g + 2) = 0 := by
    rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero] at hc0; exact hc0
  have hd : f.natDegree = 2 * g + 1 := by
    rcases hdeg with h | h
    · exact h
    · exfalso; apply hf; rw [← leadingCoeff_eq_zero, leadingCoeff, h, hc]
  refine ⟨divX (reflect (2 * g + 2) f), ?_, ?_⟩
  · have := X_mul_divX_add (reflect (2 * g + 2) f)
    rw [hc0, C_0, add_zero] at this
    rw [C_0, sub_zero]; exact this.symm
  · rw [← coeff_zero_eq_eval_zero, coeff_divX, zero_add, coeff_reflect, revAt_le (by omega),
      show 2 * g + 2 - 1 = f.natDegree by omega]
    exact mt leadingCoeff_eq_zero.1 hf
