import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.DerivationVanishing
import Gln.AnabelianGeometry.Foundations.Curves.DerivationExistence.Main

noncomputable section

open Classical

namespace PadicSections.G.DerivationRegularAtPlace

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem exists_everywhere_regular_derivation_lift (hKa0 : KodairaSpencerStatement) {K₁ Ω : Type} [Field K₁] [Field Ω] [Algebra K₁ Ω] (p : ℕ) (hp : p.Prime)
    (hU : IsUniversalDomain p K₁ K₁ Ω) (C₁ : Cv K₁ Ω) (hC : C₁.IsCurveModel) (L' : IntermediateField K₁ Ω) (D : Ω → Ω)
    (hD : DerOn L'.toSubfield D) :
    ∃ δ₀ : C₁.F → C₁.F, DerOn (C₁.FunctionSubfieldOver L') δ₀ ∧
      (∀ a ∈ L', δ₀ (algebraMap Ω C₁.F a) = algebraMap Ω C₁.F (D a)) ∧
      ∀ V : C₁.CurvePlace₂, ∀ f ∈ C₁.FunctionSubfieldOver L', f ∈ V.1 → δ₀ f ∈ V.1 := by
  obtain ⟨Δ⟩ := derivationStatement_holds p K₁ K₁ Ω hp hU C₁ hC
  have hK := hKa0 p K₁ K₁ Ω hp hU C₁ hC Δ L' D hD
  obtain ⟨δ, x, hx, ⟨hδS, hδL⟩, -⟩ := hK.1
  have hdr : ∀ f ∈ C₁.FunctionSubfieldOver L', Δ.dr f ∈ C₁.FunctionSubfieldOver L' := ((derivationStatementTwo_holds p K₁ K₁ Ω hp hU C₁ hC Δ).2.2.2 L').2
  have ht₀ : Δ.t₀ ∈ C₁.FunctionSubfieldOver L' := Subfield.subset_closure (Or.inl Δ.h₀)
  set c := δ Δ.t₀ with hcdef
  have hc : c ∈ C₁.FunctionSubfieldOver L' := (hδS _ ht₀ _ ht₀).1
  set δ₀ : C₁.F → C₁.F := fun f => δ f - c * Δ.dr f with hδ₀
  have hS : DerOn (C₁.FunctionSubfieldOver L') δ₀ := by
    intro a ha b hb
    obtain ⟨h1, h2, h3⟩ := hδS a ha b hb
    refine ⟨Subfield.sub_mem _ h1 (Subfield.mul_mem _ hc (hdr a ha)), ?_, ?_⟩
    · simp only [hδ₀, h2, map_add]
      ring
    · simp only [hδ₀, h3, Derivation.leibniz, smul_eq_mul]
      ring
  have hL : ∀ a ∈ L', δ₀ (algebraMap Ω C₁.F a) = algebraMap Ω C₁.F (D a) := by
    intro a ha
    simp only [hδ₀, hδL a ha, Derivation.map_algebraMap, mul_zero, sub_zero]
  have htz : δ₀ Δ.t₀ = 0 := by
    simp only [hδ₀, Δ.h₁, mul_one, hcdef, sub_self]
  have hkill := PadicSections.G.DerivationKillsSums.kill p hp hU C₁ hC Δ (C₁.FunctionSubfieldOver L')
    (fun z hz => Subfield.subset_closure (Or.inl hz)) δ₀ hS htz
  refine ⟨δ₀, hS, hL, fun V f hf hfV => ?_⟩
  obtain ⟨t, htF, htV, htu⟩ := (PadicSections.G.ThetaVarieties.gn_holds₃ p K₁ K₁ Ω hp hU C₁ hC).1 V
  refine hK.2.2.2.1 δ₀ t V _ ⟨hS, hL⟩ (Subfield.subset_closure (Or.inl htF)) htu ?_ f hf hfV
  rw [hkill t htF]
  exact V.1.zero_mem

end PadicSections.G.DerivationRegularAtPlace
