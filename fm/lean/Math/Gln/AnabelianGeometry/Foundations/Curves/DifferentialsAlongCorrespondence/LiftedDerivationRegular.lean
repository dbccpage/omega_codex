import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialsAlongCorrespondence.DerivationAtGenericPoint

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def LiftedDerivationRegular : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (E : IntermediateField K Ω) (D : Ω → Ω) (δ : C.F → C.F), k0 K k Ω ≤ E →
    DerOn E.toSubfield D → IsDerivationLiftToFunctions C E D δ → δ Δ.t₀ = 0 → Δ.IsPolarPartOfDerivation E δ (Finsupp.single C.inf 0)

theorem differentialsRegular_of_liftedDerivationRegular (hKa0 : KodairaSpencerStatement) (hAv0 : LocalEquationProperties) (hDe2 : DerivationStatementTwo) (hRg : LiftedDerivationRegular) : SrAb := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP X hX D D' δ δ' γ γ' had had' h hh hk
  have hE : k0 K k Ω ≤ C'.ptF (k0 K k Ω) P := fun c hc =>
    IntermediateField.subset_adjoin _ _ (Or.inl hc)
  have hDD := LiftedDerivationValues.isDerivationOnValuesAt_unique_on_pointField hp hU hC' Δ' hP had.1 had'.1
  have hDer := LiftedDerivationValues.derOn_pointField_of_fl hp hU hDe2 hC' Δ' hP had.1
  have hL' : IsDerivationLiftToFunctions C (C'.ptF (k0 K k Ω) P) D δ' :=
    ⟨had'.2.1.1, fun a ha => by rw [had'.2.1.2 a ha, hDD a ha]⟩
  have h3 := (hKa0 p K k Ω hp hU C hC Δ _ D hDer).2.2.1 δ δ' had.2.1 hL'
  have hδ : ∀ f ∈ C.FunctionSubfieldOver (C'.ptF (k0 K k Ω) P), δ' f = δ f := by
    intro f hf
    have := h3 f hf
    rw [had.2.2.1, had'.2.2.1, sub_zero, zero_mul, sub_eq_zero] at this
    exact this
  have e1 : Δ.av δ' 0 X γ' h = Δ.av δ 0 X γ' h := by
    unfold CoordinateDerivation₂.av
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [hδ _ (had'.2.2.2 V).1]
  have hKp := hRg p K k Ω hp hU C hC Δ _ D δ hE hDer had.2.1 had.2.2.1
  have e2 := ((hAv0.2.1 p K k Ω hp hU C hC Δ _ D δ 0 h X hDer had.2.1 (zero_mem _) hKp hh
    hX.1).1 γ γ' had.2.2.2 had'.2.2.2)
  rw [e1, e2]

end PadicSections.G.Mv
