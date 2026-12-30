import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PlaceAtInfinityUnique

open Polynomial

variable (p : ℕ) [Fact p.Prime]

theorem alg_eq (P : Polynomial (ZMod p)) :
    algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) P = P.eval₂ (algebraMap (ZMod p) (RatFunc (ZMod p))) RatFunc.X := by
  have : algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) =
      (eval₂RingHom (algebraMap (ZMod p) (RatFunc (ZMod p))) RatFunc.X) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [coe_eval₂RingHom, eval₂_C]
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    · simp [RatFunc.algebraMap_X]
  rw [this]; rfl

section
variable (V : ValuationSubring (RatFunc (ZMod p))) (hX : (RatFunc.X : (RatFunc (ZMod p))) ∉ V)
include hX

theorem val_X : 1 < V.valuation (RatFunc.X : (RatFunc (ZMod p))) := by
  rw [← not_le, V.valuation_le_one_iff]; exact hX

theorem const_mem (c : ZMod p) : algebraMap (ZMod p) (RatFunc (ZMod p)) c ∈ V := by
  rw [← ZMod.natCast_zmod_val c, map_natCast]; exact natCast_mem V.toSubring _

theorem val_const (c : ZMod p) (hc : c ≠ 0) : V.valuation (algebraMap (ZMod p) (RatFunc (ZMod p)) c) = 1 := by
  have h1 := (V.valuation_le_one_iff _).mpr (const_mem p V hX c)
  have h2 := (V.valuation_le_one_iff _).mpr (const_mem p V hX c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : V.valuation (algebraMap (ZMod p) (RatFunc (ZMod p)) c) ≠ 0 := by
    rw [Valuation.ne_zero_iff, map_ne_zero_iff _ (algebraMap (ZMod p) (RatFunc (ZMod p))).injective]; exact hc
  refine le_antisymm h1 ?_
  by_contra h
  push Not at h
  exact absurd h2 (not_le.mpr (one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr h0, h⟩))

theorem eval_mem (Q : Polynomial (ZMod p)) {x : (RatFunc (ZMod p))} (hx : x ∈ V) :
    Q.eval₂ (algebraMap (ZMod p) (RatFunc (ZMod p))) x ∈ V := by
  induction Q using Polynomial.induction_on with
  | C a => rw [eval₂_C]; exact const_mem p V hX a
  | add f g hf hg => rw [eval₂_add]; exact V.add_mem _ _ hf hg
  | monomial n a _ =>
    rw [eval₂_mul, eval₂_C, eval₂_X_pow]
    exact V.mul_mem _ _ (const_mem p V hX a) (V.pow_mem hx _)

theorem val_poly (P : Polynomial (ZMod p)) (hP : P ≠ 0) :
    V.valuation (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) P) = V.valuation RatFunc.X ^ P.natDegree := by
  have hX0 : (RatFunc.X : (RatFunc (ZMod p))) ≠ 0 := RatFunc.X_ne_zero
  let _ : Invertible (RatFunc.X : (RatFunc (ZMod p))) := invertibleOfNonzero hX0
  have e := Polynomial.eval₂_reverse_mul_pow (algebraMap (ZMod p) (RatFunc (ZMod p))) (RatFunc.X : (RatFunc (ZMod p))) P
  rw [alg_eq, ← e, map_mul, map_pow]
  have hXi : (RatFunc.X : (RatFunc (ZMod p)))⁻¹ ∈ V := (V.mem_or_inv_mem _).resolve_left hX
  have hXlt : V.valuation (RatFunc.X : (RatFunc (ZMod p)))⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (val_X p V hX)
  obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_sub_C (p := P.reverse)
  have hu : P.reverse.eval₂ (algebraMap (ZMod p) (RatFunc (ZMod p))) (⅟(RatFunc.X : (RatFunc (ZMod p)))) =
      algebraMap (ZMod p) (RatFunc (ZMod p)) P.leadingCoeff +
        (RatFunc.X : (RatFunc (ZMod p)))⁻¹ * Q.eval₂ (algebraMap (ZMod p) (RatFunc (ZMod p))) (RatFunc.X : (RatFunc (ZMod p)))⁻¹ := by
    have : P.reverse = C (P.reverse.coeff 0) + X * Q := by rw [← hQ]; ring
    rw [this, eval₂_add, eval₂_C, eval₂_mul, eval₂_X, Polynomial.coeff_zero_reverse, invOf_eq_inv]
  rw [hu]
  have hlead := val_const p V hX _ (Polynomial.leadingCoeff_ne_zero.mpr hP)
  have hsmall : V.valuation ((RatFunc.X : (RatFunc (ZMod p)))⁻¹ * Q.eval₂ (algebraMap (ZMod p) (RatFunc (ZMod p))) (RatFunc.X : (RatFunc (ZMod p)))⁻¹) <
      V.valuation (algebraMap (ZMod p) (RatFunc (ZMod p)) P.leadingCoeff) := by
    rw [hlead, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).mpr
      (eval_mem p V hX Q hXi))) hXlt
  rw [Valuation.map_add_eq_of_lt_left _ hsmall, hlead, one_mul]

theorem mem_iff (f : (RatFunc (ZMod p))) (hf : f ≠ 0) : f ∈ V ↔ f.num.natDegree ≤ f.denom.natDegree := by
  have hn : f.num ≠ 0 := fun h => hf (RatFunc.num_eq_zero_iff.mp h)
  rw [← V.valuation_le_one_iff]
  conv_lhs => rw [← RatFunc.num_div_denom f]
  rw [map_div₀, val_poly p V hX _ hn,
    val_poly p V hX _ (RatFunc.denom_ne_zero f)]
  have h1 := val_X p V hX
  have h0 : V.valuation (RatFunc.X : (RatFunc (ZMod p))) ^ f.denom.natDegree ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one h1))
  rw [div_le_one₀ (zero_lt_iff.mpr h0), pow_le_pow_iff_right₀ h1]

end

theorem inf_unique (V V' : ValuationSubring (RatFunc (ZMod p))) (hX : (RatFunc.X : (RatFunc (ZMod p))) ∉ V)
    (hX' : (RatFunc.X : (RatFunc (ZMod p))) ∉ V') : V = V' := by
  ext f
  by_cases hf : f = 0
  · subst hf; simp only [V.zero_mem, V'.zero_mem]
  · rw [mem_iff p V hX f hf, mem_iff p V' hX' f hf]

end PlaceAtInfinityUnique
end G
end PadicSections
