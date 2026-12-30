import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverDifferentials.CartierCompatibility

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace UniformizerUnderlyingPlace

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem unif_eq {C₁ : Cv k Ω} (W : C₁.CurvePlace₂) {u u' : C₁.F} (hu : B.IsUnif W u) (hu' : B.IsUnif W u') :
    W.1.valuation u = W.1.valuation u' :=
  le_antisymm (hu'.2 _ hu.1) (hu.2 _ hu'.1)

theorem tr {C C₁ : Cv k Ω} (j : C.F →ₐ[Ω] C₁.F) (W : C₁.CurvePlace₂) (V : C.CurvePlace₂)
    (hWV : W.1.comap (j : C.F →+* C₁.F) = V.1) {t : C.F} (htu : B.IsUnif V t) {f : C.F} {n : ℤ}
    (hf : V.1.valuation f = V.1.valuation t ^ n) : W.1.valuation (j f) = W.1.valuation (j t) ^ n := by
  have hv0 := PadicSections.B.Voc_unif_ne_zero V htu
  have ht0 : t ≠ 0 := fun h => hv0 (by rw [h, map_zero])
  set w := f / t ^ n with hwdef
  have hw : V.1.valuation w = 1 := by
    rw [hwdef, map_div₀, map_zpow₀, hf, div_self (zpow_ne_zero _ hv0)]
  have hw0 : w ≠ 0 := fun h => by rw [h, map_zero] at hw; exact zero_ne_one hw
  have hf' : f = w * t ^ n := by rw [hwdef, div_mul_cancel₀ _ (zpow_ne_zero _ ht0)]
  have hwm : w ∈ V.1 := (ValuationSubring.valuation_le_one_iff _ _).1 hw.le
  have hwm' : w⁻¹ ∈ V.1 := (ValuationSubring.valuation_le_one_iff _ _).1 (by rw [map_inv₀, hw, inv_one])
  have hjm : j w ∈ W.1 := by
    have : w ∈ W.1.comap (j : C.F →+* C₁.F) := hWV ▸ hwm
    exact this
  have hjm' : (j w)⁻¹ ∈ W.1 := by
    have : w⁻¹ ∈ W.1.comap (j : C.F →+* C₁.F) := hWV ▸ hwm'
    rw [← map_inv₀]; exact this
  have hjw0 : j w ≠ 0 := by rw [map_ne_zero]; exact hw0
  have hjw : W.1.valuation (j w) = 1 := by
    have hu : IsUnit (⟨j w, hjm⟩ : W.1) :=
      isUnit_iff_exists_inv.2 ⟨⟨(j w)⁻¹, hjm'⟩, Subtype.ext (mul_inv_cancel₀ hjw0)⟩
    exact (ValuationSubring.valuation_eq_one_iff _ _).1 hu
  rw [hf', map_mul, map_zpow₀, map_mul, map_zpow₀, hjw, one_mul]

theorem place_under_eq_of_comap_eq (hMp0 : FunctionFieldMapProperties) (p : ℕ) (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) (C C₁ : Cv k Ω) (hC : C.IsCurveModel)
    (hC₁ : C₁.IsCurveModel) (j : C.F →ₐ[Ω] C₁.F) (hj : CommutesWithGaloisLifts k C C₁ j) (W : C₁.CurvePlace₂) (V : C.CurvePlace₂)
    (hWV : W.1.comap (j : C.F →+* C₁.F) = V.1) : und j W = V := by
  apply Subtype.ext
  rw [(hMp0 p k k Ω hp hU C C₁ hC hC₁ j hj).2.1 W, hWV]

theorem p2 (hDe2 : DerivationStatementTwo) (hMp0 : FunctionFieldMapProperties) : Statements₄.P2 := by
  intro p k Ω _ _ _ hp hU C C₁ hC hC₁ Δ G _ _ hG j ρ hcov Δ₁ ht W V t u hWV htu hu
  have hV := place_under_eq_of_comap_eq hMp0 p hp hU C C₁ hC hC₁ j hcov.1 W V hWV
  have hjt : B.IsUnif W (j t) := hcov.2.1 W t (hV ▸ htu)
  have hA := tr j W V hWV htu (Δ.hK V t htu)
  have hB := Δ₁.hK W (j t) hjt
  rw [DerivationComposition.derivation_comp_eq_dr_mul hDe2 p hp hU C C₁ hC Δ j Δ₁.dr t, ← ht, Δ₁.h₁, mul_one, hA,
    zpow_neg, zpow_neg, inv_inj] at hB
  rw [hB, unif_eq W hjt hu]

end UniformizerUnderlyingPlace

end PadicSections.G.Mv
