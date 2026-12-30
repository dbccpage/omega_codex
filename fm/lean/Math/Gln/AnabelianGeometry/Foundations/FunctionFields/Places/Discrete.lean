import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Genus.Statement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesOfFiniteExtension
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.CyclicPowers
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.DiscretenessCriterion
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.FiniteDegree

noncomputable section

namespace PadicSections
namespace H

open B V Polynomial

theorem place_discrete_of_valuation_le_one {E FE : Type} [Field E] [Field FE] [Algebra E FE] (hF : IsFunField E FE)
    (V : HPlace E FE) {y : FE} (hy : Transcendental E y)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin E {y}) FE)
    (hvy : V.1.valuation y ≤ 1) :
    (∃ t : FE, IsUnif V t ∧ ∀ h : FE, h ≠ 0 → ∃ n : ℤ, V.1.valuation h = V.1.valuation t ^ n) ∧
      1 ≤ V.deg := by
  letI : Algebra (RatFunc E) FE := (CPBase_lift hy).toRingHom.toAlgebra
  have : IsScalarTower E (RatFunc E) FE :=
    IsScalarTower.of_algebraMap_eq (fun c => ((CPBase_lift hy).commutes c).symm)
  have : FiniteDimensional (RatFunc E) FE := CPBase_findim hF (CPBase_lift_X hy) halg
  have hX : V.1.valuation (algebraMap (RatFunc E) FE RatFunc.X) ≤ 1 := by
    have h : algebraMap (RatFunc E) FE RatFunc.X = y := CPBase_lift_X hy
    rw [h]; exact hvy
  obtain ⟨p, hpm, hirr, hdvd, -, hbase⟩ := exists_irreducible_generating_ratFunc_values V hX
  have hπ0 : PolynomialToFunField (FE := FE) p ≠ 0 :=
    (map_ne_zero_iff _ polynomialToFunField_injective).2 hpm.ne_zero
  have hπ1 : V.1.valuation (PolynomialToFunField (FE := FE) p) < 1 := (hdvd p).2 dvd_rfl
  have hN : (Module.finrank (RatFunc E) FE).factorial ≠ 0 := Nat.factorial_ne_zero _
  have H : ∀ b : FE, b ≠ 0 → ∃ z : ℤ, V.1.valuation b ^ (Module.finrank (RatFunc E) FE).factorial =
      V.1.valuation (PolynomialToFunField (FE := FE) p) ^ z := by
    intro b hb
    obtain ⟨m, hm0, hmn, c, hc, hbc⟩ := exists_valuation_pow_eq_valuation_algebraMap₂ (K := RatFunc E) V.1.valuation hb
    obtain ⟨z, hz⟩ := hbase c hc
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hm0 hmn
    refine ⟨z * k, ?_⟩
    rw [hk, pow_mul, hbc, hz, ← zpow_natCast, ← zpow_mul]
  obtain ⟨t, -, ht1, htu, hdisc⟩ := exists_uniformizer_of_pow_mem_cyclic V.1.valuation hπ0 hπ1 hN H
  exact ⟨⟨t, ⟨ht1, htu⟩, hdisc⟩, one_le_place_deg₄ V hX⟩

theorem placesDiscreteFiniteDegree_holds : PlacesDiscreteFiniteDegree := by
  intro E FE _ _ _ hF V
  obtain ⟨x, hx, halg⟩ := hF.2.1
  by_cases hv : V.1.valuation x ≤ 1
  · exact place_discrete_of_valuation_le_one hF V hx halg hv
  · have hx' : Transcendental E x⁻¹ := fun h => hx (IsAlgebraic.inv_iff.1 h)
    have heq : IntermediateField.adjoin E ({x⁻¹} : Set FE) = IntermediateField.adjoin E {x} := by
      apply le_antisymm
      · exact IntermediateField.adjoin_simple_le_iff.2
          (inv_mem (IntermediateField.mem_adjoin_simple_self E x))
      · have h := inv_mem (IntermediateField.mem_adjoin_simple_self E x⁻¹)
        rw [inv_inv] at h
        exact IntermediateField.adjoin_simple_le_iff.2 h
    have halg' : Algebra.IsAlgebraic (IntermediateField.adjoin E ({x⁻¹} : Set FE)) FE := by
      rw [heq]; exact halg
    have hv' : V.1.valuation x⁻¹ ≤ 1 := by
      push Not at hv
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ hv.le
    exact place_discrete_of_valuation_le_one hF V hx' halg' hv'

end H
end PadicSections
