import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReducedPlace.CompositeRings

noncomputable section

namespace PadicSections
namespace G
namespace PolynomialValueCongruence

open CompositeRingCongruentToConstant

variable {k T : Type} [Field k] [Field T] (O : ValuationSubring T) (φ : k →+* T)

theorem eval_cong (hφO : ∀ c, φ c ∈ O) (x : T) (c : k) (hx : O.valuation (x - φ c) < 1)
    (P : Polynomial k) : O.valuation (P.eval₂ φ x - φ (P.eval c)) < 1 := by
  have hxO : x ∈ O := by
    have h1 : x = (x - φ c) + φ c := by ring
    rw [h1]
    exact O.add_mem _ _ ((O.valuation_le_one_iff _).1 hx.le) (hφO c)
  let φO : k →+* O := φ.codRestrict O.toSubring hφO
  let xO : O := ⟨x, hxO⟩
  obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub xO (φO c) (P.map φO)
  have hcoe : ∀ y : O, (((P.map φO).eval y : O) : T) = P.eval₂ φ (y : T) := by
    intro y
    rw [Polynomial.eval_map]
    have := Polynomial.hom_eval₂ P φO O.subtype y
    have e : O.subtype.comp φO = φ := RingHom.ext fun _ => rfl
    rw [e] at this
    exact this
  have hq' : P.eval₂ φ x - φ (P.eval c) = (x - φ c) * (q : T) := by
    have := congrArg (fun y : O => (y : T)) hq
    simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul] at this
    rw [hcoe, hcoe] at this
    change P.eval₂ φ x - P.eval₂ φ (φ c) = (x - φ c) * (q : T) at this
    have e : P.eval₂ φ (φ c) = φ (P.eval c) := by
      rw [Polynomial.eval₂_at_apply]
    rw [e] at this
    exact this
  rw [hq', map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 q.2)) hx

variable {O φ}

theorem val_eq_one (hφ1 : ∀ c : k, c ≠ 0 → O.valuation (φ c) = 1) {x : T} {c : k} (hc : c ≠ 0)
    (hx : O.valuation (x - φ c) < 1) : O.valuation x = 1 := by
  have e : x = φ c + (x - φ c) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hφ1 c hc]; exact hx), hφ1 c hc]

theorem inv_cong (hφ1 : ∀ c : k, c ≠ 0 → O.valuation (φ c) = 1) {x : T} {c : k} (hc : c ≠ 0)
    (hx : O.valuation (x - φ c) < 1) : O.valuation (x⁻¹ - φ c⁻¹) < 1 := by
  have hx1 := val_eq_one hφ1 hc hx
  have hx0 : x ≠ 0 := fun h => by rw [h, Valuation.map_zero] at hx1; exact zero_ne_one hx1
  have hc0 : φ c ≠ 0 := fun h => by have := hφ1 c hc; rw [h, Valuation.map_zero] at this; exact zero_ne_one this
  have e : x⁻¹ - φ c⁻¹ = (φ c - x) * (x⁻¹ * (φ c)⁻¹) := by
    rw [map_inv₀]; field_simp
  rw [e, map_mul, map_mul, map_inv₀, map_inv₀, hx1, hφ1 c hc, inv_one, mul_one, mul_one,
    ← Valuation.map_neg, neg_sub]
  exact hx

theorem wu_inv_of_congruent_unit (hφ1 : ∀ c : k, c ≠ 0 → O.valuation (φ c) = 1) {u : ValuationSubring k} {x : T}
    {c : k} (hc : u.valuation c = 1) (hx : O.valuation (x - φ c) < 1) : IsCongruentToIntegralConstant O φ u x⁻¹ := by
  have hc0 : c ≠ 0 := fun h => by rw [h, Valuation.map_zero] at hc; exact zero_ne_one hc
  exact ⟨c⁻¹, by rw [map_inv₀, hc, inv_one], inv_cong hφ1 hc0 hx⟩

theorem one_lt_div (hφ1 : ∀ c : k, c ≠ 0 → O.valuation (φ c) = 1) {N Dn : T} {c : k} (hc : c ≠ 0)
    (hN : O.valuation (N - φ c) < 1) (hD : O.valuation Dn < 1) (hD0 : Dn ≠ 0) :
    1 < O.valuation (N / Dn) := by
  rw [map_div₀, val_eq_one hφ1 hc hN]
  have h0 : 0 < O.valuation Dn := lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).2 hD0))
  rw [one_lt_div₀ h0]
  exact hD

end PolynomialValueCongruence
end G
end PadicSections
