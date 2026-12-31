import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Poles.Part01

noncomputable section

namespace PadicSections
namespace G

open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₁₈ (A : ValuationSubring F) (x : F) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_or]
    rw [← A.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv₀ (by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hx)]

theorem exists_const_congr_of_deg_eq_one (V : HPlace k F) (hV : V.deg = 1) (x : F) (hx : x ∈ V.1) :
    ∃ c : k, V.1.valuation (x - algebraMap k F c) < 1 := by
  set Q := (V.max).comap V.ring.subtype
  have h1 : (Submodule.Quotient.mk (⟨1, V.1.one_mem⟩ : V.ring) : V.ring ⧸ Q) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    change ¬ V.1.valuation 1 < 1
    simp
  have h2 := (finrank_eq_one_iff_of_nonzero' _ h1).1 hV
    (Submodule.Quotient.mk (⟨x, hx⟩ : V.ring))
  obtain ⟨c, hc⟩ := h2
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero] at hc
  change V.1.valuation ((c • (⟨1, V.1.one_mem⟩ : V.ring) - ⟨x, hx⟩ : V.ring) : F) < 1 at hc
  rw [← Valuation.map_neg] at hc
  convert hc using 2
  simp [Algebra.smul_def]

theorem deg_eq_one_of_forall_exists_const_congr (V : HPlace k F)
    (h : ∀ x ∈ V.1, ∃ c : k, V.1.valuation (x - algebraMap k F c) < 1) : V.deg = 1 := by
  set Q := (V.max).comap V.ring.subtype
  have h1 : (Submodule.Quotient.mk (⟨1, V.1.one_mem⟩ : V.ring) : V.ring ⧸ Q) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    change ¬ V.1.valuation 1 < 1
    simp
  refine (finrank_eq_one_iff_of_nonzero' _ h1).2 fun w => ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective Q w
  obtain ⟨c, hc⟩ := h x hx
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero]
  change V.1.valuation ((c • (⟨1, V.1.one_mem⟩ : V.ring) - ⟨x, hx⟩ : V.ring) : F) < 1
  rw [← Valuation.map_neg]
  convert hc using 2
  simp [Algebra.smul_def]

theorem place_deg_eq_one_of_isAlgClosed₂ [IsAlgClosed k] (hF : IsFunField k F) (W : HPlace k F) : W.deg = 1 :=
  (PadicSections.V.CBaseT_base k F hF).2.2.2.2.2.1 W

theorem ncard_poles_le_degree [IsAlgClosed k] (hF : IsFunField k F) (x : F) :
    {W : HPlace k F | x ∉ W.1}.Finite ∧ {W : HPlace k F | x ∉ W.1}.ncard ≤ UltralimitFunctionField.functionDegree₂ k F x := by
  obtain ⟨g, hg⟩ := (PadicSections.V.CBaseT_base k F hF).1
  exact UltralimitFunctionField.poleCount_hypothesis_holds (g : ℤ) k F inferInstance hF hg x

end G
end PadicSections
