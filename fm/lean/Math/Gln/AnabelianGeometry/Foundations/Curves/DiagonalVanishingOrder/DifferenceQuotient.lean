import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.DifferenceQuotientForm

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ThetaVarieties.SpecializationComposition

theorem differenceQuotient_specializes_to_vl_dr {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (P₁ P₂ : C.CurvePlace₂) (s : Sp Ω) (hs : s.IsSpecializationOver (k0 K k Ω))
    (hG2 : C.IsGenericPointOver (k0 K k Ω) P₂) (hreg1 : ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), f ∈ P₁.1)
    (h12 : PlaceSpecializesTo C (k0 K k Ω) s P₁ P₂) (h22 : PlaceSpecializesTo C (k0 K k Ω) s P₂ P₂)
    (hne : C.vl P₁ Δ.t₀ ≠ C.vl P₂ Δ.t₀) (g : C.F) (hg : g ∈ C.FunctionSubfieldOver (k0 K k Ω)) :
    s.SpecializesTo₂ ((C.vl P₁ g - C.vl P₂ g) / (C.vl P₁ Δ.t₀ - C.vl P₂ Δ.t₀)) (C.vl P₂ (Δ.dr g)) := by
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hcj : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t := fun W => (PadicSections.V.CBaseT_base Ω C.F hC.1).2.1 W
  have hreg2 : ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), f ∈ P₂.1 := fun f hf => mem_place_of_genericPoint C _ P₂ hG2 f hf
  have hsub : C.vl P₁ Δ.t₀ - C.vl P₂ Δ.t₀ ≠ 0 := sub_ne_zero.2 hne
  have hdr : ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), Δ.dr f ∈ C.FunctionSubfieldOver (k0 K k Ω) := fun f hf =>
    ((derivationStatementTwo_holds p K k Ω hp hU C hC Δ).2.2.2 (k0 K k Ω)).2 f hf
  set δ := C.vl P₁ Δ.t₀ - C.vl P₂ Δ.t₀
  have hv0 : ∀ V : C.CurvePlace₂, C.vl V 0 = 0 := fun V => by
    simpa using value_algebraMap₂ C V 0
  have hconst : ∀ c : Ω, s.SpecializesTo₂ ((C.vl P₁ (algebraMap Ω C.F c) - C.vl P₂ (algebraMap Ω C.F c)) / δ)
      (C.vl P₂ (Δ.dr (algebraMap Ω C.F c))) := fun c => by
    rw [value_algebraMap₂, value_algebraMap₂, sub_self, zero_div, Derivation.map_algebraMap, hv0]
    exact ImplicitDifferentiationAtPlace.to_zero s
  induction hg using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨c, -, rfl⟩
    · exact differenceQuotient_of_mem_baseFunctionField hp hU C hC Δ P₁ P₂ s hs hG2 hreg1 h12 h22 hne x hx
    · exact hconst c
  | one => simpa using hconst 1
  | add x y hx' hy' hx hy =>
    rw [value_add_of_mem C hcj hun P₁ (hreg1 _ hx') (hreg1 _ hy'), value_add_of_mem C hcj hun P₂ (hreg2 _ hx') (hreg2 _ hy'),
      map_add, value_add_of_mem C hcj hun P₂ (hreg2 _ (hdr _ hx')) (hreg2 _ (hdr _ hy'))]
    have e : (C.vl P₁ x + C.vl P₁ y - (C.vl P₂ x + C.vl P₂ y)) / δ =
        (C.vl P₁ x - C.vl P₂ x) / δ + (C.vl P₁ y - C.vl P₂ y) / δ := by ring
    rw [e]; exact ImplicitDifferentiationAtPlace.to_add s hx hy
  | neg x hx' hx =>
    rw [value_neg_of_mem C hcj hun P₁ (hreg1 _ hx'), value_neg_of_mem C hcj hun P₂ (hreg2 _ hx'), map_neg,
      value_neg_of_mem C hcj hun P₂ (hreg2 _ (hdr _ hx'))]
    have e : (-C.vl P₁ x - -C.vl P₂ x) / δ = -((C.vl P₁ x - C.vl P₂ x) / δ) := by ring
    rw [e]; exact ImplicitDifferentiationAtPlace.to_neg s hx
  | mul x y hx' hy' hx hy =>
    rw [value_mul_of_mem C hcj hun P₁ (hreg1 _ hx') (hreg1 _ hy'), value_mul_of_mem C hcj hun P₂ (hreg2 _ hx') (hreg2 _ hy'),
      Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      value_add_of_mem C hcj hun P₂ (P₂.1.mul_mem _ _ (hreg2 _ hx') (hreg2 _ (hdr _ hy')))
        (P₂.1.mul_mem _ _ (hreg2 _ hy') (hreg2 _ (hdr _ hx'))),
      value_mul_of_mem C hcj hun P₂ (hreg2 _ hx') (hreg2 _ (hdr _ hy')),
      value_mul_of_mem C hcj hun P₂ (hreg2 _ hy') (hreg2 _ (hdr _ hx'))]
    have e : (C.vl P₁ x * C.vl P₁ y - C.vl P₂ x * C.vl P₂ y) / δ =
        C.vl P₁ x * ((C.vl P₁ y - C.vl P₂ y) / δ) + C.vl P₂ y * ((C.vl P₁ x - C.vl P₂ x) / δ) := by ring
    rw [e]
    exact ImplicitDifferentiationAtPlace.to_add s (to_mul s (h12 x hx' (hreg2 _ hx')) hy) (to_mul s (h22 y hy' (hreg2 _ hy')) hx)
  | inv x hx' hx =>
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero]; simpa using hconst 0
    have hv2 : C.vl P₂ x ≠ 0 := by
      intro h0; apply hx0
      refine eq_of_value_eq_at_generic_point C hcj hun _ P₂ hG2 hx' (zero_mem _) ?_
      rw [h0, hv0]
    have ht12 := h12 x hx' (hreg2 _ hx')
    have hv1 : C.vl P₁ x ≠ 0 := by
      intro h0; rw [h0] at ht12
      exact hv2 (to_unique s ht12 (ImplicitDifferentiationAtPlace.to_zero s))
    have i1 := value_inv_of_ne_zero C hcj hun P₁ (hreg1 _ hx') hv1
    have i2 := value_inv_of_ne_zero C hcj hun P₂ (hreg2 _ hx') hv2
    rw [i1.2, i2.2, Derivation.leibniz_inv, smul_eq_mul,
      value_mul_of_mem C hcj hun P₂ (P₂.1.neg_mem _ (pow_mem i2.1 2)) (hreg2 _ (hdr _ hx')),
      value_neg_of_mem C hcj hun P₂ (pow_mem i2.1 2), value_pow_of_mem C hcj hun P₂ i2.1, i2.2]
    have e : ((C.vl P₁ x)⁻¹ - (C.vl P₂ x)⁻¹) / δ =
        -((C.vl P₁ x)⁻¹ * (C.vl P₂ x)⁻¹) * ((C.vl P₁ x - C.vl P₂ x) / δ) := by
      field_simp; ring
    rw [e]
    have t1 : s.SpecializesTo₂ (-((C.vl P₁ x)⁻¹ * (C.vl P₂ x)⁻¹)) (-((C.vl P₂ x)⁻¹ ^ 2)) := by
      rw [sq]; exact ImplicitDifferentiationAtPlace.to_neg s (to_mul s (to_inv s ht12 hv2) (to_inv s (h22 x hx' (hreg2 _ hx')) hv2))
    exact to_mul s t1 hx

end PadicSections.G
