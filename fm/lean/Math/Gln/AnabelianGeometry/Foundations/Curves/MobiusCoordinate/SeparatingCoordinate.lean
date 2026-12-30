import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MobiusCoordinate.PointsOfPlaces

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem valuation_X_sub_const_of_ne (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (a b : ClosureConstantField₂ p) (hab : a ≠ b) (ha : W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - a) < 1) :
    W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - b) = 1 := by
  have h1 : W.valuation ((a : HE.Cl (RatFunc (ZMod p))) - b) = 1 := by
    refine val_L p W _ (sub_mem a.2 b.2) ?_
    intro h; exact hab (Subtype.ext (sub_eq_zero.1 h))
  have he : HE.ratFuncVariableInClosure (F := ZMod p) - b = (HE.ratFuncVariableInClosure (F := ZMod p) - a) + ((a : HE.Cl (RatFunc (ZMod p))) - b) := by
    ring
  have hlt : W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - a) < W.valuation ((a : HE.Cl (RatFunc (ZMod p))) - b) := by
    rw [h1]; exact ha
  rw [he]
  rw [Valuation.map_add_eq_of_lt_right _ hlt, h1]

theorem valuation_X_sub_const_at_infinity (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (c : ClosureConstantField₂ p) (hX : 1 < W.valuation (HE.ratFuncVariableInClosure (F := ZMod p))) :
    W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - c) = W.valuation (HE.ratFuncVariableInClosure (F := ZMod p)) := by
  have hc : W.valuation (-(c : HE.Cl (RatFunc (ZMod p)))) < W.valuation (HE.ratFuncVariableInClosure (F := ZMod p)) := by
    refine lt_of_le_of_lt ?_ hX
    rw [ValuationSubring.valuation_le_one_iff]
    exact neg_mem (mem_valuationSubring_of_mem_closureConstantField₂ p W _ c.2)
  rw [sub_eq_add_neg]
  rw [Valuation.map_add_eq_of_lt_left _ hc]

theorem valuation_X_sub_const_pos (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (c : ClosureConstantField₂ p) : 0 < W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - c) := by
  rw [zero_lt_iff]; exact (_root_.map_ne_zero _).2 (X_sub_const_ne_zero₂ p c)

theorem moebiusCoordinateSeparatesPoints_holds : MoebiusCoordinateSeparatesPoints := by
  intro p _ w₀ w₁ h0 h1 h01
  obtain ⟨Q₀, Q₁, hne, g0, g1⟩ := exists_distinct_points_of_distinct_places p w₀ w₁ h0 h1 h01
  have kS : ∀ x ∈ ClosureConstantField₂ p, x ∈ HE.kSet (K := RatFunc (ZMod p)) p :=
    fun x hx => (mem_closureConstantField_iff_mem_kSet p x).1 hx
  cases Q₀ with
  | none =>
    cases Q₁ with
    | none => exact absurd rfl hne
    | some b =>
      refine ⟨1 / (HE.ratFuncVariableInClosure (F := ZMod p) - b), ⟨0, 1, 1, -(b : HE.Cl (RatFunc (ZMod p))),
        kS _ (zero_mem _), kS _ (one_mem _), kS _ (one_mem _), kS _ (neg_mem b.2), by simp,
        by ring⟩, ?_, ?_⟩
      · intro W hW
        have hX : 1 < W.valuation (HE.ratFuncVariableInClosure (F := ZMod p)) := g0 W hW
        rw [one_div, map_inv₀, valuation_X_sub_const_at_infinity p W b hX]
        exact inv_lt_one_of_one_lt₀ hX
      · intro W hW
        have hb : W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - b) < 1 := g1 W hW
        rw [one_div, map_inv₀]
        exact (one_lt_inv₀ (valuation_X_sub_const_pos p W b)).2 hb
  | some a =>
    cases Q₁ with
    | none =>
      refine ⟨HE.ratFuncVariableInClosure (F := ZMod p) - a, ⟨1, -(a : HE.Cl (RatFunc (ZMod p))), 0, 1,
        kS _ (one_mem _), kS _ (neg_mem a.2), kS _ (zero_mem _), kS _ (one_mem _), by simp,
        by ring⟩, ?_, ?_⟩
      · intro W hW
        exact g0 W hW
      · intro W hW
        have hX : 1 < W.valuation (HE.ratFuncVariableInClosure (F := ZMod p)) := g1 W hW
        rw [valuation_X_sub_const_at_infinity p W a hX]
        exact hX
    | some b =>
      have hab : a ≠ b := fun h => hne (by rw [h])
      refine ⟨(HE.ratFuncVariableInClosure (F := ZMod p) - a) / (HE.ratFuncVariableInClosure (F := ZMod p) - b),
        ⟨1, -(a : HE.Cl (RatFunc (ZMod p))), 1, -(b : HE.Cl (RatFunc (ZMod p))),
        kS _ (one_mem _), kS _ (neg_mem a.2), kS _ (one_mem _), kS _ (neg_mem b.2), ?_,
        by ring⟩, ?_, ?_⟩
      · intro h
        apply hab
        apply Subtype.ext
        have h' : -(b : HE.Cl (RatFunc (ZMod p))) = -(a : HE.Cl (RatFunc (ZMod p))) := by
          simpa using h
        exact (neg_inj.1 h').symm
      · intro W hW
        have ha : W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - a) < 1 := g0 W hW
        rw [map_div₀, valuation_X_sub_const_of_ne p W a b hab ha, div_one]
        exact ha
      · intro W hW
        have hb : W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - b) < 1 := g1 W hW
        rw [map_div₀, valuation_X_sub_const_of_ne p W b a (Ne.symm hab) hb, one_div]
        exact (one_lt_inv₀ (valuation_X_sub_const_pos p W b)).2 hb

end G
end PadicSections
