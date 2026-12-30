import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.CoordinateStatements

noncomputable section

namespace PadicSections
namespace G

open Polynomial

abbrev ClosureConstantField₂ (p : ℕ) [Fact p.Prime] : IntermediateField (ZMod p) (HE.Cl (RatFunc (ZMod p))) :=
  algebraicClosure (ZMod p) (HE.Cl (RatFunc (ZMod p)))

theorem mem_closureConstantField_iff_mem_kSet (p : ℕ) [Fact p.Prime] (x : HE.Cl (RatFunc (ZMod p))) :
    x ∈ ClosureConstantField₂ p ↔ x ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
  rw [mem_algebraicClosure_iff]
  constructor
  · intro hx
    have hint : IsIntegral (ZMod p) x := hx.isIntegral
    have := IntermediateField.adjoin.finiteDimensional hint
    have : Finite (IntermediateField.adjoin (ZMod p) {x}) := Module.finite_of_finite (ZMod p)
    let _ := Fintype.ofFinite (IntermediateField.adjoin (ZMod p) {x})
    have : CharP (IntermediateField.adjoin (ZMod p) {x}) p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
    obtain ⟨n, -, hn⟩ := FiniteField.card (IntermediateField.adjoin (ZMod p) {x}) p
    have h := FiniteField.pow_card
      (⟨x, IntermediateField.mem_adjoin_simple_self (ZMod p) x⟩ : IntermediateField.adjoin (ZMod p) {x})
    rw [hn] at h
    refine ⟨n, n.pos, ?_⟩
    have := congrArg Subtype.val h
    simpa using this
  · rintro ⟨n, hn, hx⟩
    have h1 : 1 < p ^ n := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
    refine ⟨X ^ (p ^ n) - X, FiniteField.X_pow_card_sub_X_ne_zero (ZMod p) h1, ?_⟩
    simp [hx]

theorem valuation_eq_one_of_frobenius_fixed {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (W : ValuationSubring K)
    (c : K) (hc : ∃ n : ℕ, 1 ≤ n ∧ c ^ (p ^ n) = c) (h0 : c ≠ 0) : W.valuation c = 1 := by
  obtain ⟨n, hn, hcn⟩ := hc
  have hk : p ^ n - 1 ≠ 0 := by
    have := Nat.one_lt_pow (by omega : n ≠ 0) (Fact.out : p.Prime).one_lt
    omega
  have hv0 : W.valuation c ≠ 0 := (_root_.map_ne_zero _).2 h0
  have hpow : W.valuation c ^ (p ^ n - 1) = 1 := by
    have h2 : W.valuation c ^ (p ^ n - 1) * W.valuation c = 1 * W.valuation c := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos), ← map_pow, hcn,
        one_mul]
    exact mul_right_cancel₀ hv0 h2
  rcases lt_trichotomy (W.valuation c) 1 with h | h | h
  · exact absurd hpow (ne_of_lt (pow_lt_one₀ zero_le h hk))
  · exact h
  · exact absurd hpow (ne_of_gt (one_lt_pow₀ h hk))

theorem val_L (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (c : HE.Cl (RatFunc (ZMod p))) (hc : c ∈ ClosureConstantField₂ p) (h0 : c ≠ 0) : W.valuation c = 1 :=
  valuation_eq_one_of_frobenius_fixed p W c ((mem_closureConstantField_iff_mem_kSet p c).1 hc) h0

theorem mem_valuationSubring_of_mem_closureConstantField₂ (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
    (c : HE.Cl (RatFunc (ZMod p))) (hc : c ∈ ClosureConstantField₂ p) : c ∈ W := by
  rw [← ValuationSubring.valuation_le_one_iff]
  by_cases h0 : c = 0
  · simp [h0]
  · exact (val_L p W c hc h0).le

theorem X_not_mem (p : ℕ) [Fact p.Prime] : HE.ratFuncVariableInClosure (F := ZMod p) ∉ ClosureConstantField₂ p := by
  rw [mem_algebraicClosure_iff]
  intro h
  have ht : Transcendental (ZMod p) (RatFunc.X : RatFunc (ZMod p)) := RatFunc.transcendental_X
  have h2 := transcendental_algebraMap_iff (R := ZMod p)
    (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))).injective (a := RatFunc.X)
  exact ht (by by_contra hn; exact (h2.2 hn) h)

end G
end PadicSections
