import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Powers
import Gln.AnabelianGeometry.Foundations.Curves.LeadingCoefficient.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem coeff_one_eq_zero_of_mem_place {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) {V : C.CurvePlace₂} {t : C.F}
    (ht : B.IsUnif V t) {w : C.F} (hw : w ∈ V.1) : C.cf V t 1 w = 0 := by
  have hcf := laurentExpansion_Cf_holds p K k Ω hp hU C hC V t ht
  exact (hcf.2.2.1 w 0).1 (by
    rw [neg_zero, zpow_zero]; exact (ValuationSubring.valuation_le_one_iff _ _).2 hw) 1 one_pos

theorem residue_mul_logDeriv_eq_order_mul_value (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {V : C.CurvePlace₂} {t : C.F}
    (ht : B.IsUnif V t) {φ γ : C.F} (hφ : φ ∈ V.1) (hγ0 : γ ≠ 0) (m : ℤ)
    (hγv : V.1.valuation γ = V.1.valuation t ^ m) :
    Δ.rs V (φ * Δ.dl γ) = (m : Ω) * C.vl V φ := by
  have ht0 : t ≠ 0 := uniformizer_ne_zero₄ ht
  have hd0 : Δ.dr t ≠ 0 := derivation_uniformizer_ne_zero₂ Δ ht
  have htv : V.1.valuation t ≠ 0 := B.Voc_unif_ne_zero V ht
  set u := γ * (t ^ m)⁻¹ with hu
  have htm : t ^ m ≠ 0 := zpow_ne_zero _ ht0
  have hu0 : u ≠ 0 := mul_ne_zero hγ0 (inv_ne_zero htm)
  have huv : V.1.valuation u = 1 := by
    rw [hu, map_mul, map_inv₀, map_zpow₀, hγv, mul_inv_cancel₀ (zpow_ne_zero _ htv)]
  have huV : u ∈ V.1 := (ValuationSubring.valuation_le_one_iff _ _).1 huv.le
  have hiV : u⁻¹ ∈ V.1 :=
    (ValuationSubring.valuation_le_one_iff _ _).1 (by rw [map_inv₀, huv, inv_one])
  have eγ : γ = t ^ m * u := by rw [hu]; field_simp
  have hdl : Δ.dl γ = (m : C.F) * Δ.dl t + Δ.dl u := by
    rw [eγ, curve_logDeriv_mul Δ htm hu0, curve_logDeriv_zpow Δ ht0]
  rw [((hCa0 p K k Ω hp hU C hC Δ).2.2.2.2.2.2 V (φ * Δ.dl γ)).2 t ht]
  have e : φ * Δ.dl γ / Δ.dr t =
      (m : Ω) • (φ / t) + φ * (Δ.dr u / Δ.dr t) * u⁻¹ := by
    rw [hdl, Algebra.smul_def, map_intCast]
    unfold CoordinateDerivation₂.dl
    field_simp
  have hcf := laurentExpansion_Cf_holds p K k Ω hp hU C hC V t ht
  rw [e, hcf.2.1 1 (m : Ω) (φ / t) _, coeff_one_eq_zero_of_mem_place hp hU hC ht
    (V.1.mul_mem _ _ (V.1.mul_mem _ _ hφ (deriv_div_deriv_uniformizer_mem_place hDe2 hp hU hC Δ ht huV)) hiV), add_zero]
  congr 1
  have hld := (placeDivisorFourthStatement_holds p K k Ω hp hU C hC V t (φ / t) 1 1 0 ht (by
    rw [map_div₀, zpow_neg, zpow_one, div_eq_mul_inv]
    exact mul_le_of_le_one_left' ((ValuationSubring.valuation_le_one_iff _ _).2 hφ))
    (by rw [map_one, neg_zero, zpow_zero])).2
  rw [hld, zpow_one, div_mul_cancel₀ _ ht0]

end PadicSections.G.Mv
