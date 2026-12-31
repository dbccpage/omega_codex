import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.PolynomialDerivative

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ThetaVarieties.SpecializationComposition

theorem not_exists_pow_char_of_isUnif_sub {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (C : Cv K Ω)
    (p : ℕ) (hp : p.Prime) [CharP C.F p] (V : C.CurvePlace₂) (τ : C.F) (c : Ω)
    (hu : B.IsUnif V (τ - algebraMap Ω C.F c)) : ¬ ∃ e : C.F, τ = e ^ p := by
  haveI := Fact.mk hp
  rintro ⟨e, rfl⟩
  obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq c hp.pos
  have hw : e ^ p - algebraMap Ω C.F c = (e - algebraMap Ω C.F c') ^ p := by
    rw [sub_pow_char, ← map_pow, hc']
  rw [hw] at hu
  set w := e - algebraMap Ω C.F c'
  have h0 := PadicSections.B.Voc_unif_ne_zero V hu
  obtain ⟨h1, h2⟩ := hu
  rw [map_pow] at h1 h0 h2
  have hw1 : V.1.valuation w < 1 := by
    by_contra hc
    push Not at hc
    exact absurd h1 (not_lt.2 (one_le_pow₀ hc))
  have hle := h2 w hw1
  have hw0 : V.1.valuation w ≠ 0 := fun hz => h0 (by rw [hz, zero_pow hp.ne_zero])
  have hlt : V.1.valuation w ^ p < V.1.valuation w := by
    have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
    have e1 : V.1.valuation w ^ p = V.1.valuation w * V.1.valuation w ^ (p - 1) := by
      rw [← pow_succ']; congr 1; have := hp.two_le; omega
    rw [e1]
    exact mul_lt_of_lt_one_right (zero_lt_iff.2 hw0) (pow_lt_one₀ zero_le hw1 hp1)
  exact absurd hle (not_le.2 hlt)

theorem taylorValueGenericDiagonal_of_separableRelation (hRel : SeparablePolynomialRelation) (hDe2 : Mv.DerivationStatementTwo) : TaylorValueGenericDiagonal := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hJ C hC hNH S hΔ hπ hS hO hF x x₀ hx₀ s₁ V τ φ j f hD hE hφ hw hj hL
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hC0 : C.IsCurveModel := hC.1
  have hcj : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC0
  have hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t := fun W => (PadicSections.V.CBaseT_base Ω C.F hC0.1).2.1 W
  haveI : CharP K p := hU.1
  haveI : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  obtain ⟨-, hs, hc1, hc2, -⟩ := hD
  have hG2 := hS.2.2.2.2.2.1
  have hkP : k0 K k Ω ≤ C.ptF (k0 K k Ω) S.P₂ := fun c hc => IntermediateField.subset_adjoin K _ (Or.inl hc)
  have hreg1 : ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), f ∈ S.P₁.1 := fun f hf =>
    mem_place_of_genericPoint C _ S.P₁ hG2.2 f (functionsOver_mono₃ C hkP hf)
  have hreg2 : ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), f ∈ S.P₂.1 := fun f hf => mem_place_of_genericPoint C _ S.P₂ hG2.1 f hf
  set Δ := S.Δ₁ with hΔdef
  have ht₀ : Δ.t₀ ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl Δ.h₀)
  have hne : C.vl S.P₁ Δ.t₀ ≠ C.vl S.P₂ Δ.t₀ := by
    intro heq
    have hb : algebraMap Ω C.F (C.vl S.P₂ Δ.t₀) ∈ C.FunctionSubfieldOver (C.ptF (k0 K k Ω) S.P₂) :=
      Subfield.subset_closure (Or.inr ⟨_, value_mem_pointField_of_mem_functionsOver C _ S.P₂ Δ.t₀ ht₀, rfl⟩)
    have e := eq_of_value_eq_at_generic_point C hcj hun _ S.P₁ hG2.2 (functionsOver_mono₃ C hkP ht₀) hb
      (by rw [heq, value_algebraMap₂])
    have := congrArg Δ.dr e
    rw [Δ.h₁, Derivation.map_algebraMap] at this
    exact one_ne_zero this
  have hτ : τ ∈ C.FunctionSubfieldOver (k0 K k Ω) := hE.1
  have hq := differenceQuotient_to_vl_dr hRel hDe2 hp hU C hC0 Δ S.P₁ S.P₂ s₁ hs hG2.1 hreg1 hc1 hc2 hne τ hτ
  have hdτF : Δ.dr τ ∈ C.FunctionSubfieldOver (k0 K k Ω) := ((hDe2 p K k Ω hp hU C hC0 Δ).2.2.2 (k0 K k Ω)).2 τ hτ
  have hdτ0 : Δ.dr τ ≠ 0 := fun h0 =>
    not_exists_pow_char_of_isUnif_sub C p hp V τ _ hE.2.2 (((hDe2 p K k Ω hp hU C hC0 Δ).1 τ).1 h0)
  have hd0 : C.vl S.P₂ (Δ.dr τ) ≠ 0 := by
    intro h0
    apply hdτ0
    refine eq_of_value_eq_at_generic_point C hcj hun _ S.P₂ hG2.1 hdτF (zero_mem _) ?_
    rw [h0, show (0 : C.F) = algebraMap Ω C.F 0 from (map_zero _).symm, value_algebraMap₂]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  have hL2 := hL.2
  simp only [zpow_natCast] at hL2 ⊢
  set x₁ := C.vl S.P₁ Δ.t₀
  set x₂ := C.vl S.P₂ Δ.t₀
  set q := (C.vl S.P₁ τ - C.vl S.P₂ τ) / (x₁ - x₂) with hqdef
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0] at hq
    exact hd0 (eq_of_specialization_to s₁ hq (ImplicitDifferentiationAtPlace.to_zero s₁))
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hne
  have hτsub : C.vl S.P₁ τ - C.vl S.P₂ τ ≠ 0 := by
    intro h0; apply hq0; rw [hqdef, h0, zero_div]
  have hδ : S.δ τ = C.vl S.P₁ τ - C.vl S.P₂ τ := rfl
  have hδ0 : S.δ Δ.t₀ = x₁ - x₂ := rfl
  rw [hδ0] at hL2
  have eφ : φ / S.δ τ ^ n = φ / (x₁ - x₂) ^ n * (q⁻¹) ^ n := by
    rw [hδ, hqdef, inv_div, div_pow]; field_simp
  rw [eφ]
  have hinv := value_inv_of_ne_zero C hcj hun S.P₂ (hreg2 _ hdτF) hd0
  have hval : C.vl S.P₂ (f / Δ.dr τ ^ n) = C.vl S.P₂ f * ((C.vl S.P₂ (Δ.dr τ))⁻¹) ^ n := by
    rw [div_eq_mul_inv, ← inv_pow, value_mul_of_mem C hcj hun S.P₂ (hreg2 _ hL.1) (pow_mem hinv.1 n),
      value_pow_of_mem C hcj hun S.P₂ hinv.1, hinv.2]
  rw [hval]
  exact to_mul s₁ hL2 (ImplicitDifferentiationAtPlace.to_pow s₁ (to_inv s₁ hq hd0) n)

end PadicSections.G
