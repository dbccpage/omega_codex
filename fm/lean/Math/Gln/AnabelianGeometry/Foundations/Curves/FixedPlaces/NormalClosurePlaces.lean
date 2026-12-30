import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.NormalClosureStatements

namespace PadicSections
namespace G

open Polynomial

private theorem exists_valuationSubring_comap_eq₉ (A B : Type) [Field A] [Field B] (ι : A →+* B) (V : ValuationSubring A) :
    ∃ W : ValuationSubring B, ∀ x : A, ι x ∈ W ↔ x ∈ V := by
  obtain ⟨W, h, hl⟩ := IsLocalRing.exists_factor_valuationRing (ι.comp V.subtype)
  refine ⟨W, fun x => ⟨fun hx => ?_, fun hx => h ⟨x, hx⟩⟩⟩
  by_contra hxV
  have hx0 : x ≠ 0 := fun e => hxV (e ▸ V.zero_mem)
  have hi : x⁻¹ ∈ V := (V.mem_or_inv_mem x).resolve_left hxV
  have hu : IsUnit ((ι.comp V.subtype).codRestrict W.toSubring h ⟨x⁻¹, hi⟩) := by
    refine IsUnit.of_mul_eq_one (⟨ι x, hx⟩ : W) ?_
    apply Subtype.ext
    simp [map_inv₀, hx0]
  have hu' := hl.map_nonunit _ hu
  obtain ⟨z, hz⟩ := hu'.exists_right_inv
  apply hxV
  have h2 : x⁻¹ * (z : A) = 1 := congrArg Subtype.val hz
  have h3 : x = (z : A) := (inv_mul_eq_one₀ hx0).mp h2
  exact h3 ▸ z.2

section
variable {N N' : Type} [Field N] [Field N'] {k1 : Subfield N} (ι : N →+* N') (u : N)
  (W : ValuationSubring N') (hk : ∀ x ∈ k1, ι x ∈ W)

include hk in
private theorem map_aeval_mem_valuationSubring (hU : ι u ∈ W) (p : k1[X]) : ι (aeval u p) ∈ W := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial, map_mul, map_pow]
    exact mul_mem (hk _ a.2) (pow_mem hU n)

include hk in
private theorem valuation_aeval_eq_one_of_coeff_zero_ne (hU : W.valuation (ι u) < 1) (p : k1[X]) (hc : p.coeff 0 ≠ 0) :
    W.valuation (ι (aeval u p)) = 1 := by
  have hUW : ι u ∈ W := (W.valuation_le_one_iff _).mp hU.le
  have hcv : W.valuation (ι (algebraMap k1 N (p.coeff 0))) = 1 := by
    have hm : ι (algebraMap k1 N (p.coeff 0)) ∈ W := hk _ (p.coeff 0).2
    have hm' : ι (algebraMap k1 N (p.coeff 0)⁻¹) ∈ W := hk _ (p.coeff 0)⁻¹.2
    have := (W.valuation_eq_one_iff ⟨_, hm⟩).mp ?_
    · exact this
    · refine IsUnit.of_mul_eq_one (⟨_, hm'⟩ : W) ?_
      apply Subtype.ext
      show ι (algebraMap k1 N (p.coeff 0)) * ι (algebraMap k1 N (p.coeff 0)⁻¹) = 1
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  have e := divX_mul_X_add p
  rw [← e, map_add, map_mul, aeval_X, aeval_C, map_add, map_mul]
  have hlt : W.valuation (ι (aeval u p.divX) * ι u) < W.valuation (ι (algebraMap k1 N (p.coeff 0))) := by
    rw [hcv, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).mpr
      (map_aeval_mem_valuationSubring ι u W hk hUW _))) hU
  rw [Valuation.map_add_eq_of_lt_right _ hlt, hcv]
end

private theorem exists_valuation_aeval_eq_pow_both {N N' : Type} [Field N] [Field N'] {k1 : Subfield N} (ι : N →+* N') (u : N)
    (W W' : ValuationSubring N') (hk : ∀ x ∈ k1, ι x ∈ W ∧ ι x ∈ W')
    (hU : W.valuation (ι u) < 1) (hU' : W'.valuation (ι u) < 1) (n : ℕ) :
    ∀ p : k1[X], p.natDegree ≤ n → p ≠ 0 → ∃ m : ℕ,
      W.valuation (ι (aeval u p)) = W.valuation (ι u) ^ m ∧
      W'.valuation (ι (aeval u p)) = W'.valuation (ι u) ^ m := by
  have hk1 : ∀ x ∈ k1, ι x ∈ W := fun x hx => (hk x hx).1
  have hk2 : ∀ x ∈ k1, ι x ∈ W' := fun x hx => (hk x hx).2
  induction n with
  | zero =>
    intro p hd hp
    have hc : p.coeff 0 ≠ 0 := by
      intro h0; apply hp; rw [eq_C_of_natDegree_le_zero hd, h0, map_zero]
    exact ⟨0, by rw [pow_zero]; exact valuation_aeval_eq_one_of_coeff_zero_ne ι u W hk1 hU p hc,
      by rw [pow_zero]; exact valuation_aeval_eq_one_of_coeff_zero_ne ι u W' hk2 hU' p hc⟩
  | succ n ih =>
    intro p hd hp
    by_cases hc : p.coeff 0 = 0
    · have e : p = p.divX * X := by
        conv_lhs => rw [← divX_mul_X_add p]
        rw [hc, map_zero, add_zero]
      have hq : p.divX ≠ 0 := by intro h; apply hp; rw [e, h, zero_mul]
      have hdq : p.divX.natDegree ≤ n := by rw [natDegree_divX_eq_natDegree_tsub_one]; omega
      obtain ⟨m, h1, h2⟩ := ih _ hdq hq
      refine ⟨m + 1, ?_, ?_⟩
      · rw [e, map_mul, aeval_X, map_mul, Valuation.map_mul, h1, pow_succ]
      · rw [e, map_mul, aeval_X, map_mul, Valuation.map_mul, h2, pow_succ]
    · exact ⟨0, by rw [pow_zero]; exact valuation_aeval_eq_one_of_coeff_zero_ne ι u W hk1 hU p hc,
        by rw [pow_zero]; exact valuation_aeval_eq_one_of_coeff_zero_ne ι u W' hk2 hU' p hc⟩

private theorem pow_div_pow_le_one_iff_of_lt_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (γ : Γ) (h0 : γ ≠ 0)
    (h1 : γ < 1) (a b : ℕ) : γ ^ a / γ ^ b ≤ 1 ↔ b ≤ a := by
  have hp : 0 < γ := zero_lt_iff.mpr h0
  rw [div_le_one₀ (pow_pos hp b), pow_le_pow_iff_right_of_lt_one₀ hp h1]

theorem valuationRingExtendsAlongEmbedding_holds : ValuationRingExtendsAlongEmbedding := by
  refine ⟨exists_valuationSubring_comap_eq₉, ?_⟩
  intro N N' _ _ k1 f0 hT ι u hu W W' hk hW hW' x hx
  have hu0 : u ≠ 0 := by
    rcases hu with rfl | ⟨a, ha, rfl⟩
    · exact inv_ne_zero (fun h => hT (h ▸ isAlgebraic_zero))
    · intro h
      apply hT
      have : f0 = algebraMap k1 N ⟨a, ha⟩ := sub_eq_zero.mp h
      rw [this]; exact isAlgebraic_algebraMap _
  have hU0 : ι u ≠ 0 := (map_ne_zero ι).mpr hu0
  have hsub : Subfield.closure ((k1 : Set N) ∪ {f0}) ≤
      (IntermediateField.adjoin k1 ({u} : Set N)).toSubfield := by
    rw [Subfield.closure_le]
    refine Set.union_subset (fun y hy => ?_) ?_
    · exact IntermediateField.algebraMap_mem _ (⟨y, hy⟩ : k1)
    · rw [Set.singleton_subset_iff]
      have hm := IntermediateField.mem_adjoin_simple_self k1 u
      rcases hu with rfl | ⟨a, ha, rfl⟩
      · have := inv_mem hm
        rw [inv_inv] at this
        exact this
      · have h3 := add_mem hm (IntermediateField.algebraMap_mem
          (IntermediateField.adjoin k1 ({f0 - a} : Set N)) (⟨a, ha⟩ : k1))
        rwa [show (f0 - a) + algebraMap k1 N ⟨a, ha⟩ = f0 from sub_add_cancel f0 a] at h3
  have hx' : x ∈ IntermediateField.adjoin k1 ({u} : Set N) := hsub hx
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k1) (α := u) x).mp hx'
  by_cases hr : r = 0
  · simp [hr]
  by_cases hs : s = 0
  · simp [hs]
  obtain ⟨a, ha1, ha2⟩ := exists_valuation_aeval_eq_pow_both ι u W W' hk hW hW' _ r le_rfl hr
  obtain ⟨b, hb1, hb2⟩ := exists_valuation_aeval_eq_pow_both ι u W W' hk hW hW' _ s le_rfl hs
  rw [map_div₀, ← W.valuation_le_one_iff, ← W'.valuation_le_one_iff, map_div₀, map_div₀,
    ha1, hb1, ha2, hb2,
    pow_div_pow_le_one_iff_of_lt_one _ ((Valuation.ne_zero_iff _).mpr hU0) hW,
    pow_div_pow_le_one_iff_of_lt_one _ ((Valuation.ne_zero_iff _).mpr hU0) hW']

end G
end PadicSections
