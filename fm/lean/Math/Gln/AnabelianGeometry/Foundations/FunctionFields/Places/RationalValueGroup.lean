import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.IntegralVariable

noncomputable section

namespace PadicSections
namespace H

open B Polynomial

section
variable {E FE : Type} [Field E] [Field FE] [Algebra E FE] [Algebra (RatFunc E) FE]
  [IsScalarTower E (RatFunc E) FE]

def PlacePolynomialIdeal (V : HPlace E FE)
    (hX : V.1.valuation (algebraMap (RatFunc E) FE RatFunc.X) ≤ 1) : Ideal E[X] where
  carrier := {f | V.1.valuation (PolynomialToFunField f) < 1}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact lt_of_le_of_lt (V.1.valuation.map_add _ _) (max_lt ha hb)
  smul_mem' := fun c a ha => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_polynomial_le_one V hX c)) ha

theorem mem_placePolynomialIdeal_iff (V : HPlace E FE)
    (hX : V.1.valuation (algebraMap (RatFunc E) FE RatFunc.X) ≤ 1) (f : E[X]) :
    f ∈ PlacePolynomialIdeal V hX ↔ V.1.valuation (PolynomialToFunField f) < 1 := Iff.rfl

theorem placePolynomialIdeal_isPrime (V : HPlace E FE)
    (hX : V.1.valuation (algebraMap (RatFunc E) FE RatFunc.X) ≤ 1) : (PlacePolynomialIdeal V hX).IsPrime where
  ne_top' := by
    intro h
    have h1 : (1 : E[X]) ∈ PlacePolynomialIdeal V hX := h ▸ Submodule.mem_top
    rw [mem_placePolynomialIdeal_iff, map_one, map_one] at h1
    exact lt_irrefl _ h1
  mem_or_mem' := by
    intro a b hab
    by_contra hn
    push Not at hn
    simp only [mem_placePolynomialIdeal_iff, not_lt] at hn
    have ha := le_antisymm (valuation_polynomial_le_one V hX a) hn.1
    have hb := le_antisymm (valuation_polynomial_le_one V hX b) hn.2
    rw [mem_placePolynomialIdeal_iff, map_mul, map_mul, ha, hb, one_mul] at hab
    exact lt_irrefl _ hab

theorem placePolynomialIdeal_ne_bot [FiniteDimensional (RatFunc E) FE] (V : HPlace E FE)
    (hX : V.1.valuation (algebraMap (RatFunc E) FE RatFunc.X) ≤ 1) : PlacePolynomialIdeal V hX ≠ ⊥ := by
  intro hb
  have h1 : ∀ f : E[X], f ≠ 0 → V.1.valuation (PolynomialToFunField f) = 1 := fun f hf =>
    le_antisymm (valuation_polynomial_le_one V hX f) (not_lt.1 fun h => hf (by
      have : f ∈ PlacePolynomialIdeal V hX := h
      rw [hb] at this
      exact (Submodule.mem_bot _).1 this))
  apply V.2.2
  refine eq_top_iff.2 fun a _ => (V.1.valuation_le_one_iff a).1 (all_le_one V (fun c => ?_) a)
  rw [← RatFunc.num_div_denom c, map_div₀, map_div₀]
  change V.1.valuation (PolynomialToFunField c.num) / V.1.valuation (PolynomialToFunField c.denom) ≤ 1
  rw [h1 _ c.denom_ne_zero, div_one]
  exact valuation_polynomial_le_one V hX _

theorem exists_irreducible_generating_ratFunc_values [FiniteDimensional (RatFunc E) FE] (V : HPlace E FE)
    (hX : V.1.valuation (algebraMap (RatFunc E) FE RatFunc.X) ≤ 1) :
    ∃ p : E[X], p.Monic ∧ Irreducible p ∧
      (∀ f : E[X], V.1.valuation (PolynomialToFunField f) < 1 ↔ p ∣ f) ∧
      (∀ f : E[X], f ≠ 0 → ∃ m : ℕ, V.1.valuation (PolynomialToFunField f) = V.1.valuation (PolynomialToFunField p) ^ m) ∧
      ∀ c : RatFunc E, c ≠ 0 → ∃ z : ℤ,
        V.1.valuation (algebraMap (RatFunc E) FE c) = V.1.valuation (PolynomialToFunField p) ^ z := by
  set I := PlacePolynomialIdeal V hX
  have hPI : I.IsPrime := placePolynomialIdeal_isPrime V hX
  have hg : Ideal.span {Submodule.IsPrincipal.generator I} = I :=
    Submodule.IsPrincipal.span_singleton_generator I
  set g := Submodule.IsPrincipal.generator I
  have hg0 : g ≠ 0 :=
    (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero I).not.1 (placePolynomialIdeal_ne_bot V hX)
  have hgp : Prime g := (Ideal.span_singleton_prime hg0).1 (by rw [hg]; exact hPI)
  set p := g * C g.leadingCoeff⁻¹
  have hpm : p.Monic := monic_mul_leadingCoeff_inv hg0
  have hass : Associated g p := associated_mul_unit_right g _
    (isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero (leadingCoeff_ne_zero.2 hg0))))
  have hdvd : ∀ f : E[X], V.1.valuation (PolynomialToFunField f) < 1 ↔ p ∣ f := fun f => by
    rw [← hass.dvd_iff_dvd_left, ← Ideal.mem_span_singleton, hg]
    exact Iff.rfl
  have hirr : Irreducible p := hass.irreducible hgp.irreducible
  have hvp0 : V.1.valuation (PolynomialToFunField p) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ polynomialToFunField_injective).2 hpm.ne_zero
  have hpow : ∀ f : E[X], f ≠ 0 → ∃ m : ℕ,
      V.1.valuation (PolynomialToFunField f) = V.1.valuation (PolynomialToFunField p) ^ m := by
    intro f hf
    obtain ⟨m, a, ha, rfl⟩ := WfDvdMonoid.max_power_factor hf hirr
    refine ⟨m, ?_⟩
    rw [map_mul, map_pow, map_mul, map_pow,
      le_antisymm (valuation_polynomial_le_one V hX a) (not_lt.1 fun h => ha ((hdvd a).1 h)), mul_one]
  refine ⟨p, hpm, hirr, hdvd, hpow, fun c hc => ?_⟩
  obtain ⟨m₁, h₁⟩ := hpow _ (RatFunc.num_ne_zero hc)
  obtain ⟨m₂, h₂⟩ := hpow _ c.denom_ne_zero
  refine ⟨(m₁ : ℤ) - m₂, ?_⟩
  rw [← RatFunc.num_div_denom c, map_div₀, map_div₀]
  change V.1.valuation (PolynomialToFunField c.num) / V.1.valuation (PolynomialToFunField c.denom) = _
  rw [h₁, h₂, zpow_sub₀ hvp0, zpow_natCast, zpow_natCast]

end
end H
end PadicSections
