import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RepartitionIdentity.ExtendedLift
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem kp_of_lift_eq_on_FL_bot (hKa0 : KodairaSpencerStatement) (hDe2 : DerivationStatementTwo) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (E : IntermediateField K Ω)
    (D' : Ω → Ω) (hD' : DerOn E.toSubfield D') (δ Λ : C.F → C.F) (ξ : C.CurvePlace₂ →₀ C.F)
    (hξ : ∀ V, ξ V ∈ C.FunctionSubfieldOver ⊥) (hKp : Δ.IsPolarPartOfDerivation ⊥ δ ξ) (hΛ : IsDerivationLiftToFunctions C E D' Λ)
    (hΛδ : ∀ f ∈ C.FunctionSubfieldOver ⊥, Λ f = δ f) : Δ.IsPolarPartOfDerivation E Λ ξ := by
  intro V f hf hfV
  have hbE : C.FunctionSubfieldOver ⊥ ≤ C.FunctionSubfieldOver E := FL_mono₂ C bot_le
  have hdrE : ∀ f ∈ C.FunctionSubfieldOver E, Δ.dr f ∈ C.FunctionSubfieldOver E := ((hDe2 p K k Ω hp hU C hC Δ).2.2.2 E).2
  set c := ξ V
  have hcE : c ∈ C.FunctionSubfieldOver E := hbE (hξ V)
  set θ : C.F → C.F := fun g => Λ g - c * Δ.dr g with hθ
  have hLfθ : IsDerivationLiftToFunctions C E D' θ := by
    refine ⟨fun a ha b hb => ⟨?_, ?_, ?_⟩, fun a ha => ?_⟩
    · exact sub_mem (hΛ.1 a ha a ha).1 (mul_mem hcE (hdrE a ha))
    · simp only [hθ, (hΛ.1 a ha b hb).2.1, map_add]; ring
    · simp only [hθ, (hΛ.1 a ha b hb).2.2, Derivation.leibniz, smul_eq_mul]; ring
    · simp only [hθ, hΛ.2 a ha, Derivation.map_algebraMap, mul_zero, sub_zero]
  obtain ⟨t, ht0, htV, htu⟩ := (gn_holds₃ p K k Ω hp hU C hC).1 V
  have ht : t ∈ C.FunctionSubfieldOver ⊥ := Subfield.subset_closure (Or.inl ht0)
  have hθt : θ t ∈ V.1 := by
    simp only [hθ, hΛδ t ht]
    exact hKp V t ht htV
  exact (hKa0 p K k Ω hp hU C hC Δ E D' hD').2.2.2.1 θ t V (C.vl V t) hLfθ (hbE ht) htu hθt f hf hfV

end PadicSections.G.Mv
