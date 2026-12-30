import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.DiscPlacesInjective
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels.Q.DeL
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r : ℕ} {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
theorem valuation_linear_factor_at_discPlace (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) {z' : Ω} (hz' : ‖b.j z'‖ < 1) (z : Ω) :
    (X.Q j z').1.valuation (X.ta j - algebraMap Ω F z) ^ (1 : ℤ) =
      if z = z' then (X.Q j z').1.valuation (X.ta j - algebraMap Ω F z') else 1 := by
  rw [zpow_one]
  split_ifs with h
  · rw [h]
  · have hv : (X.Q j z').1.valuation (X.ta j - algebraMap Ω F z') < 1 := (((X.pt j z' hz').1 (X.Q j z')).1 rfl).2
    have hc : (X.Q j z').1.valuation (algebraMap Ω F (z' - z)) = 1 := place_valuation_algebraMap _ (sub_ne_zero.2 (Ne.symm h))
    have e : X.ta j - algebraMap Ω F z = (X.ta j - algebraMap Ω F z') + algebraMap Ω F (z' - z) := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_right]
    · exact hc
    · rw [hc]; exact hv
theorem div_disc_factors_unit_at_discPlace (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) (g : F) (E : HDiv Ω F) (hE : IsDivOf Ω F g E) (T : Finset Ω)
    (hTE : ∀ z, ‖b.j z‖ < 1 → E (X.Q j z) ≠ 0 → z ∈ T) (z' : Ω) (hz' : ‖b.j z'‖ < 1) :
    g * (∏ z ∈ T, (X.ta j - algebraMap Ω F z) ^ (E (X.Q j z)))⁻¹ ∈ (X.Q j z').1 ∧
      (g * (∏ z ∈ T, (X.ta j - algebraMap Ω F z) ^ (E (X.Q j z)))⁻¹)⁻¹ ∈ (X.Q j z').1 := by
  set P := X.Q j z'
  have hπ : IsUnif P (X.ta j - algebraMap Ω F z') := (X.pt j z' hz').2.1
  have hπ0 : P.1.valuation (X.ta j - algebraMap Ω F z') ≠ 0 := (isUnif_valuation_pos P hπ).ne'
  have hg : P.1.valuation g = P.1.valuation (X.ta j - algebraMap Ω F z') ^ (E P) := hE P _ hπ
  have hfac : ∀ z ∈ T, P.1.valuation ((X.ta j - algebraMap Ω F z) ^ (E (X.Q j z))) =
      if z = z' then P.1.valuation (X.ta j - algebraMap Ω F z') ^ (E P) else 1 := by
    intro z _
    rw [map_zpow₀]
    split_ifs with h
    · rw [h]
    · have := valuation_linear_factor_at_discPlace X j hz' z
      rw [if_neg h, zpow_one] at this
      rw [this, one_zpow]
  have hh : P.1.valuation (∏ z ∈ T, (X.ta j - algebraMap Ω F z) ^ (E (X.Q j z))) =
      P.1.valuation (X.ta j - algebraMap Ω F z') ^ (E P) := by
    rw [map_prod, Finset.prod_congr rfl hfac, Finset.prod_ite_eq']
    split_ifs with h
    · rfl
    · have h0 : E P = 0 := by
        by_contra hne; exact h (hTE z' hz' hne)
      rw [h0, zpow_zero]
  have h1 : P.1.valuation (g * (∏ z ∈ T, (X.ta j - algebraMap Ω F z) ^ (E (X.Q j z)))⁻¹) = 1 := by
    rw [map_mul, map_inv₀, hh, hg]
    exact mul_inv_cancel₀ (zpow_ne_zero _ hπ0)
  refine ⟨(P.1.valuation_le_one_iff _).1 h1.le, (P.1.valuation_le_one_iff _).1 ?_⟩
  rw [map_inv₀, h1, inv_one]
end PadicSections.G.LocalCurveModels.Q
