import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Parts.Part01

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem CRdSixC2SecResValOmXi_uniq {A K : Type} [Field A] [Field K] [Algebra A K] (P : HPlace A K)
    (b : K) (c c' : A) (h : P.1.valuation (b - algebraMap A K c) < 1)
    (h' : P.1.valuation (b - algebraMap A K c') < 1) : c = c' := by
  by_contra hne
  have hsub : c' - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have h2 : P.1.valuation (algebraMap A K (c' - c)) < 1 := by
    have : algebraMap A K (c' - c) = (b - algebraMap A K c) - (b - algebraMap A K c') := by
      rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h h')
  have hu : algebraMap A K (c' - c)⁻¹ ∈ P.1 := P.2.1 _
  have hv : P.1.valuation (algebraMap A K (c' - c)⁻¹) ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr hu
  have h3 : P.1.valuation (algebraMap A K (c' - c) * algebraMap A K (c' - c)⁻¹) < 1 := by
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le h2 hv
  rw [← map_mul, mul_inv_cancel₀ hsub, map_one, map_one] at h3
  exact lt_irrefl _ h3

theorem CRdSixC2SecResValOmXi_main (A K E : Type) [Field A] [Field K] [Algebra A K] [Field E]
    [Algebra E K] (P : HPlace A K) (hdeg : P.deg = 1) (hE : ∀ a, algebraMap E K a ∈ P.1) :
    ∃ xi : E →+* A, ∀ a, P.1.valuation (algebraMap E K a - algebraMap A K (xi a)) < 1 := by
  classical
  have hex : ∀ a : E, ∃ c : A, P.1.valuation (algebraMap E K a - algebraMap A K c) < 1 :=
    fun a => TowResRd_val P hdeg (hE a)
  let g : E → A := fun a => (hex a).choose
  have hg : ∀ a, P.1.valuation (algebraMap E K a - algebraMap A K (g a)) < 1 :=
    fun a => (hex a).choose_spec
  have hval : ∀ a (c : A), P.1.valuation (algebraMap E K a - algebraMap A K c) < 1 → g a = c :=
    fun a c h => CRdSixC2SecResValOmXi_uniq P _ _ _ (hg a) h
  refine ⟨{ toFun := g, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hg⟩
  · exact hval 1 1 (by simp)
  · intro a b
    apply hval
    have e : algebraMap E K (a * b) - algebraMap A K (g a * g b) =
        algebraMap E K a * (algebraMap E K b - algebraMap A K (g b)) +
          algebraMap A K (g b) * (algebraMap E K a - algebraMap A K (g a)) := by
      rw [map_mul, map_mul]; ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul, mul_comm]
      exact mul_lt_one_of_lt_of_le (hg b) ((ValuationSubring.valuation_le_one_iff _ _).mpr (hE a))
    · rw [map_mul, mul_comm]
      exact mul_lt_one_of_lt_of_le (hg a) ((ValuationSubring.valuation_le_one_iff _ _).mpr (P.2.1 _))
  · exact hval 0 0 (by simp)
  · intro a b
    apply hval
    have e : algebraMap E K (a + b) - algebraMap A K (g a + g b) =
        (algebraMap E K a - algebraMap A K (g a)) + (algebraMap E K b - algebraMap A K (g b)) := by
      rw [map_add, map_add]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (hg a) (hg b))

end G
end PadicSections
