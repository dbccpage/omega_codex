import Mathlib
import Gln.AnabelianGeometry.Foundations.Parts.Part05
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceAdditivity.FormsStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def VanishesOnRationalForms : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ X : C.Dv, IsPointFieldDegreeZeroDivisor k C P X →
  C.fl X ≤ k0 K k Ω → ∀ (D : Ω → Ω) (δ : C.F → C.F) (γ : C.CurvePlace₂ → C.F),
    IsAdmissibleDifferentialChoice k Δ Δ' P X D δ γ → ∀ h ∈ Δ.FormsWithBoundedPoles 0, h ∈ C.FunctionSubfieldOver (k0 K k Ω) → Δ.av δ 0 X γ h = 0

open FormValueLinearity in
theorem formMapAdditive_of_vanishing (hKa0 : KodairaSpencerStatement) (hAv0 : LocalEquationProperties) (hDe2 : DerivationStatementTwo) (hRg : LiftedDerivationRegular) (hZ : VanishesOnRationalForms) :
    FormMapAdditive := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP X X' A A' hX hX' hA hA'
  have : IsAlgClosed Ω := hU.2.2.1
  have hF' := hC'.1
  have hreg := LiftedDerivationValues.reg hp hU hC' hP
  have hE : k0 K k Ω ≤ C'.ptF (k0 K k Ω) P := fun c hc =>
    IntermediateField.subset_adjoin _ _ (Or.inl hc)
  constructor
  · intro D δ γ₂ hF hL ht hLe2 h hk
    obtain ⟨γ, hγ⟩ := hAv0.1 p K k Ω hp hU C hC _ X hX.1
    obtain ⟨γ', hγ'⟩ := hAv0.1 p K k Ω hp hU C hC _ X' hX'.1
    obtain ⟨a1, a2⟩ := hA D δ γ hF hL ht hγ h hk
    obtain ⟨b1, b2⟩ := hA' D δ γ' hF hL ht hγ' h hk
    have hDer := LiftedDerivationValues.derOn_pointField_of_fl hp hU hDe2 hC' Δ' hP hF
    have hKp := hRg p K k Ω hp hU C hC Δ _ D δ hE hDer hL ht
    have hadd := (hAv0.2.1 p K k Ω hp hU C hC Δ _ D δ 0 h X hDer hL (zero_mem _) hKp h.2
      hX.1).2 X' γ γ' γ₂ hX'.1 hγ hγ' hLe2
    refine ⟨?_, ?_⟩
    · simp only [LinearMap.add_apply, Submodule.coe_add]; exact add_mem a1 b1
    · simp only [LinearMap.add_apply, Submodule.coe_add]
      rw [PlaceValueLinearity.value_add₂ C' hF' P _ _ (hreg _ a1) (hreg _ b1), a2, b2, hadd]
  · intro hfl
    obtain ⟨D, δ, γ, had⟩ := FormMapExtensionality.triple hKa0 hAv0 hDe2 hp hU hC Δ hC' Δ' hP hX
    refine FormMapExtensionality.ext_W hDe2 hp hU hC Δ 0 A fun h hk => ?_
    obtain ⟨a1, a2⟩ := hA D δ γ had.1 had.2.1 had.2.2.1 had.2.2.2 h hk
    have hz := hZ p K k Ω hp hU C hC Δ C' hC' Δ' P hP X hX hfl D δ γ had h h.2 hk
    rw [LinearMap.zero_apply]
    apply Subtype.ext
    refine inj hp hU hC' hP a1 (zero_mem _) ?_
    rw [a2, hz, ZeroMemClass.coe_zero]
    have := PlaceValueLinearity.value_algebraMap₃ C' P 0
    rw [map_zero] at this
    exact this.symm

end PadicSections.G.Mv
