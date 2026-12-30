import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverDifferentials.UniformizerComparison
import Gln.AnabelianGeometry.Foundations.Curves.CoverDifferentials.PlaceAbove
import Gln.AnabelianGeometry.Foundations.Curves.CoverDifferentials.RootMembership
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.SameDivisor
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ValuationBoundTransfer

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem valuation_map_le_iff₄ {C C₁ : Cv k Ω} (j : C.F →ₐ[Ω] C₁.F) (W : C₁.CurvePlace₂) (V : C.CurvePlace₂)
    (hWV : W.1.comap (j : C.F →+* C₁.F) = V.1) {t : C.F} (htu : B.IsUnif V t) (f : C.F) (m : ℤ) :
    W.1.valuation (j f) ≤ W.1.valuation (j t) ^ m ↔ V.1.valuation f ≤ V.1.valuation t ^ m := by
  have hvt := PadicSections.B.Voc_unif_ne_zero V htu
  have ht0 : t ≠ 0 := fun h => hvt (by rw [h, map_zero])
  have hjt : W.1.valuation (j t) ≠ 0 := by
    rw [Ne, Valuation.zero_iff, map_eq_zero]; exact ht0
  have e1 : W.1.valuation (j f) / W.1.valuation (j t) ^ m = W.1.valuation (j (f / t ^ m)) := by
    rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀]
  have e2 : V.1.valuation f / V.1.valuation t ^ m = V.1.valuation (f / t ^ m) := by
    rw [map_div₀, map_zpow₀]
  rw [← div_le_one₀ (zero_lt_iff.2 (zpow_ne_zero m hjt)), e1,
    ← div_le_one₀ (zero_lt_iff.2 (zpow_ne_zero m hvt)), e2, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.valuation_le_one_iff, ← hWV]
  rfl

theorem p4 (hDe2 : DerivationStatementTwo) (hMp0 : FunctionFieldMapProperties) : Statements₄.P4 := by
  intro p k Ω _ _ _ hp hU C C₁ hC hC₁ Δ G _ _ hG j ρ hcov Δ₁ ht χ y Dy hy0 hyE hyD
  have : IsAlgClosed Ω := hU.2.2.1
  have hbase := PadicSections.V.CBaseT_base Ω C.F hC.1
  have hP2 := UniformizerUnderlyingPlace.p2 hDe2 hMp0 p k Ω hp hU C C₁ hC hC₁ Δ G hG j ρ hcov Δ₁ ht
  have hund : ∀ W : C₁.CurvePlace₂, W.1.comap (j : C.F →+* C₁.F) = (und j W).1 := fun W =>
    ((hMp0 p k k Ω hp hU C C₁ hC hC₁ j hcov.1).2.1 W).symm
  have hfixr : ∀ x : C.F, ∀ g, ρ g (j x) = j x := fun x => (hcov.2.2.2.2 _).1 ⟨x, rfl⟩
  constructor
  · have hfix : ∀ g, ρ g (y ^ Fintype.card G) = y ^ Fintype.card G := by
      intro g
      have hc : ((χ g : Ωˣ) : Ω) ^ Fintype.card G = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
      rw [map_pow, hyE g, smul_pow, hc, one_smul]
    obtain ⟨f, hf⟩ := (hcov.2.2.2.2 _).2 hfix
    have hf : j f = y ^ Fintype.card G := hf
    have hf0 : f ≠ 0 := by
      rintro rfl
      rw [map_zero] at hf
      exact hy0 ((pow_eq_zero_iff Fintype.card_ne_zero).1 hf.symm)
    obtain ⟨Df, hDf⟩ := hbase.2.2.1 f hf0
    refine ⟨Finsupp.mapRange (fun z : ℤ => z / (Fintype.card G : ℤ)) (by simp) Df, ?_⟩
    intro W V t u hWV htu hu
    have hV := UniformizerUnderlyingPlace.place_under_eq_of_comap_eq hMp0 p hp hU C C₁ hC hC₁ j hcov.1 W V hWV
    have hjt : B.IsUnif W (j t) := hcov.2.1 W t (hV ▸ htu)
    have hv0 := PadicSections.B.Voc_unif_ne_zero W hjt
    have h1 := UniformizerUnderlyingPlace.tr j W V hWV htu (hDf V t htu)
    have h2 : W.1.valuation (j f) = W.1.valuation (j t) ^ ((Fintype.card G : ℤ) * Dy W) := by
      rw [hf, map_pow, hyD W (j t) hjt, ← zpow_natCast, ← zpow_mul, mul_comm]
    have h3 : Df V = (Fintype.card G : ℤ) * Dy W :=
      zpow_right_injective₀ (zero_lt_iff.2 hv0) (ne_of_lt hjt.1) (h1.symm.trans h2)
    rw [Finsupp.mapRange_apply, h3, Int.mul_ediv_cancel_left _ (by exact_mod_cast Fintype.card_ne_zero),
      UniformizerUnderlyingPlace.unif_eq W hu hjt]
  · intro D hD h
    constructor
    · rintro ⟨hh, hE⟩
      by_cases hz : h = 0
      · exact ⟨0, Submodule.zero_mem _, by rw [hz, map_zero, mul_zero]⟩
      have hq : ∀ g, ρ g (h / y) = h / y := by
        intro g
        rw [map_div₀, hE g, hyE g, Algebra.smul_def, Algebra.smul_def,
          mul_div_mul_left _ _ (by simp)]
      obtain ⟨h₀, hh₀⟩ := (hcov.2.2.2.2 _).2 hq
      have hh₀ : j h₀ = h / y := hh₀
      refine ⟨h₀, ?_, by rw [hh₀]; field_simp⟩
      rw [CoordinateDerivation₂.FormsWithBoundedPoles, PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃]
      intro V t htu
      obtain ⟨W, hWV⟩ := ExistsPlaceOver.exOver hMp0 p hp hU C C₁ hC hC₁ j ρ hcov V
      have hV := UniformizerUnderlyingPlace.place_under_eq_of_comap_eq hMp0 p hp hU C C₁ hC hC₁ j hcov.1 W V hWV
      have hjt : B.IsUnif W (j t) := hcov.2.1 W t (hV ▸ htu)
      have hv0 := PadicSections.B.Voc_unif_ne_zero W hjt
      have eK := hP2 W V t (j t) hWV htu hjt
      have eD := hD W V t (j t) hWV htu hjt
      rw [← valuation_map_le_iff₄ j W V hWV htu, hh₀, map_div₀, hyD W (j t) hjt, Finsupp.add_apply, neg_add,
        zpow_add₀ hv0, zpow_neg, zpow_neg, eK, eD, div_eq_mul_inv]
      have hb := (PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃.1 hh) W (j t) hjt
      rw [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply, add_zero, zpow_neg] at hb
      exact mul_le_mul' hb le_rfl
    · rintro ⟨h₀, hh₀, rfl⟩
      refine ⟨?_, fun g => by rw [map_mul, hyE g, hfixr h₀ g, smul_mul_assoc]⟩
      rw [CoordinateDerivation₂.FormsWithBoundedPoles, PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃]
      intro W τ hτ
      obtain ⟨t, htu⟩ := hbase.2.1 (und j W)
      have hjt : B.IsUnif W (j t) := hcov.2.1 W t htu
      have hv0 := PadicSections.B.Voc_unif_ne_zero W hjt
      have eK := hP2 W (und j W) t (j t) (hund W) htu hjt
      have eD := hD W (und j W) t (j t) (hund W) htu hjt
      have hj := (valuation_map_le_iff₄ j W (und j W) (hund W) htu h₀ _).2
        ((PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃.1 hh₀) (und j W) t htu)
      rw [Finsupp.add_apply, neg_add, zpow_add₀ hv0, zpow_neg, zpow_neg, eK, eD] at hj
      rw [UniformizerUnderlyingPlace.unif_eq W hτ hjt, map_mul, hyD W (j t) hjt, Finsupp.add_apply, Finsupp.coe_zero,
        Pi.zero_apply, add_zero, zpow_neg]
      calc W.1.valuation (j t) ^ Dy W * W.1.valuation (j h₀)
          ≤ W.1.valuation (j t) ^ Dy W * ((W.1.valuation (j t) ^ Δ₁.K₀ W)⁻¹ *
              (W.1.valuation (j t) ^ Dy W)⁻¹) := mul_le_mul' le_rfl hj
        _ = (W.1.valuation (j t) ^ Δ₁.K₀ W)⁻¹ := by
          rw [mul_left_comm, mul_inv_cancel₀ (zpow_ne_zero _ hv0), mul_one]

end ValuationBoundTransfer

theorem coverDifferentialsSecondProperty_of_cartier (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hMp0 : FunctionFieldMapProperties) : CoverDifferentialsSecondProperty :=
  Statements₄.glue (DerivationComposition.p1 hDe2 hCa0) (UniformizerUnderlyingPlace.p2 hDe2 hMp0) RootMembership₂.p3 (ValuationBoundTransfer.p4 hDe2 hMp0)

end PadicSections.G.Mv
