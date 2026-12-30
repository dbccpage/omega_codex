import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RepartitionIdentity.DerivationVanishing
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.Descent

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_lift_extending_lift (hKa0 : KodairaSpencerStatement) (hDe2 : DerivationStatementTwo) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (E : IntermediateField K Ω)
    (D D' : Ω → Ω) (hD' : DerOn E.toSubfield D')
    (hDD : ∀ a ∈ (⊥ : IntermediateField K Ω), D' a = D a) (δ : C.F → C.F) (hLf : IsDerivationLiftToFunctions C ⊥ D δ) :
    ∃ Λ : C.F → C.F, IsDerivationLiftToFunctions C E D' Λ ∧ ∀ f ∈ C.FunctionSubfieldOver ⊥, Λ f = δ f := by
  obtain ⟨δ₁, x₁, -, hLf₁, -⟩ := (hKa0 p K k Ω hp hU C hC Δ E D' hD').1
  have ht₀ : Δ.t₀ ∈ C.FunctionSubfieldOver ⊥ := Subfield.subset_closure (Or.inl Δ.h₀)
  have hbE : C.FunctionSubfieldOver ⊥ ≤ C.FunctionSubfieldOver E := FL_mono₂ C bot_le
  have hδt := (hLf.1 _ ht₀ _ ht₀).1
  have hδ₁t := (hLf₁.1 _ (hbE ht₀) _ (hbE ht₀)).1
  set c := δ Δ.t₀ - δ₁ Δ.t₀ with hc
  have hcE : c ∈ C.FunctionSubfieldOver E := sub_mem (hbE hδt) hδ₁t
  have hdrE : ∀ f ∈ C.FunctionSubfieldOver E, Δ.dr f ∈ C.FunctionSubfieldOver E := ((hDe2 p K k Ω hp hU C hC Δ).2.2.2 E).2
  set Λ : C.F → C.F := fun f => δ₁ f + c * Δ.dr f with hΛ
  have hLfΛ : IsDerivationLiftToFunctions C E D' Λ := by
    refine ⟨fun a ha b hb => ⟨?_, ?_, ?_⟩, fun a ha => ?_⟩
    · exact add_mem (hLf₁.1 a ha a ha).1 (mul_mem hcE (hdrE a ha))
    · simp only [hΛ, (hLf₁.1 a ha b hb).2.1, map_add]; ring
    · simp only [hΛ, (hLf₁.1 a ha b hb).2.2, Derivation.leibniz, smul_eq_mul]; ring
    · simp only [hΛ, hLf₁.2 a ha, Derivation.map_algebraMap, mul_zero, add_zero]
  refine ⟨Λ, hLfΛ, ?_⟩
  have hε : IsLeibnizOn (C.FunctionSubfieldOver ⊥) (fun f => Λ f - δ f) := by
    intro a ha b hb
    refine ⟨?_, ?_⟩
    · simp only [(hLfΛ.1 a (hbE ha) b (hbE hb)).2.1, (hLf.1 a ha b hb).2.1]; ring
    · simp only [(hLfΛ.1 a (hbE ha) b (hbE hb)).2.2, (hLf.1 a ha b hb).2.2]; ring
  have hεK : ∀ a ∈ (⊥ : IntermediateField K Ω), (fun f => Λ f - δ f) (algebraMap Ω C.F a) = 0 := by
    intro a ha
    have ha' : a ∈ E := (bot_le : (⊥ : IntermediateField K Ω) ≤ E) ha
    show Λ (algebraMap Ω C.F a) - δ (algebraMap Ω C.F a) = 0
    rw [hLfΛ.2 a ha', hLf.2 a ha, hDD a ha, sub_self]
  have hεt : (fun f => Λ f - δ f) Δ.t₀ = 0 := by
    simp only [hΛ, hc, Δ.h₁, mul_one]; ring
  intro f hf
  have := leibnizOn_eq_zero_of_kills_parameter hp hU C hC Δ ⊥ _ hε hεK hεt f hf
  exact sub_eq_zero.1 this

end PadicSections.G.Mv
