import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MobiusCoordinate.Constants

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem aeval_constant_poly_mem_valuationSubring (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (t : HE.Cl (RatFunc (ZMod p))) (ht : t ∈ W) (q : (ClosureConstantField₂ p)[X]) : aeval t q ∈ W := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (mem_valuationSubring_of_mem_closureConstantField₂ p W _ (q.coeff i).2) (pow_mem ht _)

theorem valuation_aeval_eq_one_of_eval_ne_zero (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (t : HE.Cl (RatFunc (ZMod p))) (ht : t ∈ W) (c : ClosureConstantField₂ p)
    (htc : W.valuation (t - c) < 1) (g : (ClosureConstantField₂ p)[X]) (hg : g.eval c ≠ 0) :
    W.valuation (aeval t g) = 1 := by
  set e := g.eval c with he
  have hroot : IsRoot (g - C e) c := by simp [IsRoot, he]
  have hq := (mul_divByMonic_eq_iff_isRoot).2 hroot
  have hev := congrArg (aeval t) hq
  simp only [map_mul, map_sub, aeval_X, aeval_C, IntermediateField.algebraMap_apply] at hev
  have hsum : aeval t g = (e : HE.Cl (RatFunc (ZMod p))) +
      (t - c) * aeval t ((g - C e) /ₘ (X - C c)) := by
    linear_combination -hev
  have he1 : W.valuation (e : HE.Cl (RatFunc (ZMod p))) = 1 :=
    val_L p W _ e.2 (by simpa using hg)
  have hlt : W.valuation ((t - c) * aeval t ((g - C e) /ₘ (X - C c))) < 1 := by
    rw [map_mul]
    have h2 : W.valuation (aeval t ((g - C e) /ₘ (X - C c))) ≤ 1 :=
      (ValuationSubring.valuation_le_one_iff _ _).2 (aeval_constant_poly_mem_valuationSubring p W t ht _)
    calc W.valuation (t - c) * W.valuation (aeval t ((g - C e) /ₘ (X - C c)))
        ≤ W.valuation (t - c) := mul_le_of_le_one_right' h2
      _ < 1 := htc
  have hlt' : W.valuation ((t - c) * aeval t ((g - C e) /ₘ (X - C c))) <
      W.valuation (e : HE.Cl (RatFunc (ZMod p))) := he1 ▸ hlt
  rw [hsum]
  first
    | rw [Valuation.map_add_eq_of_lt_right _ hlt', he1]
    | rw [Valuation.map_add_eq_of_lt_left _ hlt', he1]


theorem X_mem_valuationSubring_at_point (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (a : ClosureConstantField₂ p) (ha : W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - a) < 1) : HE.ratFuncVariableInClosure (F := ZMod p) ∈ W := by
  have h1 : HE.ratFuncVariableInClosure (F := ZMod p) - a ∈ W := (ValuationSubring.valuation_le_one_iff _ _).1 ha.le
  have h2 : (a : HE.Cl (RatFunc (ZMod p))) ∈ W := mem_valuationSubring_of_mem_closureConstantField₂ p W _ a.2
  simpa using add_mem h1 h2

theorem valuation_aeval_at_point (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (a : ClosureConstantField₂ p) (ha : W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - a) < 1)
    (f : (ClosureConstantField₂ p)[X]) (hf : f ≠ 0) :
    W.valuation (aeval (HE.ratFuncVariableInClosure (F := ZMod p)) f) =
      W.valuation (HE.ratFuncVariableInClosure (F := ZMod p) - a) ^ (rootMultiplicity a f) := by
  obtain ⟨g, hfg, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf a
  have hg : g.eval a ≠ 0 := fun h => hnd (dvd_iff_isRoot.2 h)
  have hg1 := valuation_aeval_eq_one_of_eval_ne_zero p W _ (X_mem_valuationSubring_at_point p W a ha) a ha g hg
  conv_lhs => rw [hfg]
  simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C, IntermediateField.algebraMap_apply]
  rw [hg1, mul_one]

theorem valuation_aeval_at_infinity (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (hX : 1 < W.valuation (HE.ratFuncVariableInClosure (F := ZMod p))) (f : (ClosureConstantField₂ p)[X]) (hf : f ≠ 0) :
    W.valuation (aeval (HE.ratFuncVariableInClosure (F := ZMod p)) f) = W.valuation (HE.ratFuncVariableInClosure (F := ZMod p)) ^ f.natDegree := by
  have hz : HE.ratFuncVariableInClosure (F := ZMod p) ≠ 0 := by
    intro h; rw [h, map_zero] at hX; exact absurd hX (not_lt.2 zero_le)
  let _ : Invertible (HE.ratFuncVariableInClosure (F := ZMod p)) := invertibleOfNonzero hz
  have hrev := eval₂_reverse_mul_pow (algebraMap (ClosureConstantField₂ p) (HE.Cl (RatFunc (ZMod p))))
    (HE.ratFuncVariableInClosure (F := ZMod p)) f
  rw [invOf_eq_inv] at hrev
  have hinv : W.valuation (HE.ratFuncVariableInClosure (F := ZMod p))⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hX
  have hmem : (HE.ratFuncVariableInClosure (F := ZMod p))⁻¹ ∈ W := (ValuationSubring.valuation_le_one_iff _ _).1 hinv.le
  have hlead : (reverse f).eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]; exact leadingCoeff_ne_zero.2 hf
  have h1 := valuation_aeval_eq_one_of_eval_ne_zero p W _ hmem 0 (by simpa using hinv) (reverse f) hlead
  rw [aeval_def, ← hrev, Valuation.map_mul, ← aeval_def, h1, one_mul, Valuation.map_pow]

end G
end PadicSections
