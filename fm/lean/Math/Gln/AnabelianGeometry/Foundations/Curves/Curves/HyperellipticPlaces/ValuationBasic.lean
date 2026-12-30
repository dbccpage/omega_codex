import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace PlaceChartPoint

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem cle (V : PadicSections.B.HPlace K F) (c : K) : V.1.valuation (algebraMap K F c) ≤ 1 :=
  (V.1.valuation_le_one_iff _).2 (V.2.1 c)

theorem cval (V : PadicSections.B.HPlace K F) (c : K) (hc : c ≠ 0) :
    V.1.valuation (algebraMap K F c) = 1 := by
  have h3 : V.1.valuation (algebraMap K F c) * V.1.valuation (algebraMap K F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm (cle V c) ?_
  calc (1 : V.1.ValueGroup) = _ := h3.symm
    _ ≤ V.1.valuation (algebraMap K F c) * 1 := mul_le_mul_right (cle V c⁻¹) _
    _ = _ := mul_one _

theorem aeval_le (V : PadicSections.B.HPlace K F) {s : F} (hs : V.1.valuation s ≤ 1) (q : K[X]) :
    V.1.valuation (aeval s q) ≤ 1 := by
  rw [V.1.valuation_le_one_iff] at hs ⊢
  induction q using Polynomial.induction_on with
  | C c => simpa using V.2.1 c
  | add p q hp hq => simpa using V.1.add_mem _ _ hp hq
  | monomial n c h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact V.1.mul_mem _ _ h hs

theorem le_of_lt_sub (V : PadicSections.B.HPlace K F) {s : F} {c : K}
    (h : V.1.valuation (s - algebraMap K F c) < 1) : V.1.valuation s ≤ 1 := by
  have : s = (s - algebraMap K F c) + algebraMap K F c := by ring
  rw [this]
  exact (V.1.valuation.map_add _ _).trans (max_le h.le (cle V c))

theorem mul_lt (V : PadicSections.B.HPlace K F) {a b : F} (ha : V.1.valuation a < 1)
    (hb : V.1.valuation b ≤ 1) : V.1.valuation (a * b) < 1 := by
  rw [map_mul]
  calc V.1.valuation a * V.1.valuation b ≤ V.1.valuation a * 1 := mul_le_mul_right hb _
    _ = V.1.valuation a := mul_one _
    _ < 1 := ha

theorem aeval_sub (V : PadicSections.B.HPlace K F) {s : F} {c : K}
    (h : V.1.valuation (s - algebraMap K F c) < 1) (q : K[X]) :
    V.1.valuation (aeval s q - algebraMap K F (q.eval c)) < 1 := by
  obtain ⟨r, hr⟩ := (X_sub_C_dvd_sub_C_eval : X - C c ∣ q - C (q.eval c))
  have e : aeval s q - algebraMap K F (q.eval c) = (s - algebraMap K F c) * aeval s r := by
    have := congrArg (aeval s) hr
    simpa [map_sub, map_mul, aeval_C, aeval_X] using this
  rw [e]
  exact mul_lt V h (aeval_le V (le_of_lt_sub V h) r)

theorem le_one_of_sq (V : PadicSections.B.HPlace K F) {z : F} (h : V.1.valuation (z ^ 2) ≤ 1) :
    V.1.valuation z ≤ 1 := by
  by_contra hh
  push Not at hh
  have : V.1.valuation z ≤ V.1.valuation (z ^ 2) := by
    rw [pow_two, map_mul]
    calc V.1.valuation z = V.1.valuation z * 1 := (mul_one _).symm
      _ ≤ V.1.valuation z * V.1.valuation z := mul_le_mul_right hh.le _
  exact absurd (hh.trans_le (this.trans h)) (lt_irrefl _)

end PlaceChartPoint
end K
end PadicSections

end
