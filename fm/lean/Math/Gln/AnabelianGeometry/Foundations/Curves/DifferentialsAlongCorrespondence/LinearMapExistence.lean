import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialsAlongCorrespondence.ValuesOfForms

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

open FormValueLinearity in
theorem differentialsLinearMap_exists_of_formMapExtends (hKa0 : KodairaSpencerStatement) (hAv0 : LocalEquationProperties) (hDe2 : DerivationStatementTwo) (hRg : LiftedDerivationRegular) (hOm : AdmissibleValuesAreFormValues)
    (hLx : RationalFormMapExtends) : SrAx := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP X hX
  have : IsAlgClosed Ω := hU.2.2.1
  have hF' := hC'.1
  set E := C'.ptF (k0 K k Ω) P with hEdef
  have hE : k0 K k Ω ≤ E := fun c hc => IntermediateField.subset_adjoin _ _ (Or.inl hc)
  let D : Ω → Ω := fun a => if ha : a ∈ E then
    C'.vl P (Δ'.dr (Classical.choose (LiftedDerivationValues.pre hp hU hC' hP ha))) else 0
  have hFl : IsDerivationOnValuesAt C' (k0 K k Ω) P Δ'.dr D := by
    intro f hf
    have hm : C'.vl P f ∈ E := LiftedDerivationValues.val_mem hp hU hC' hP hf
    simp only [D]
    rw [dif_pos hm]
    have hs := Classical.choose_spec (LiftedDerivationValues.pre hp hU hC' hP hm)
    rw [inj hp hU hC' hP hs.1 hf hs.2]
  have hDer := LiftedDerivationValues.derOn_pointField_of_fl hp hU hDe2 hC' Δ' hP hFl
  obtain ⟨⟨δ₁, x₁, hx₁, hL₁, _⟩, _⟩ := hKa0 p K k Ω hp hU C hC Δ E D hDer
  have ht₀ : Δ.t₀ ∈ C.FunctionSubfieldOver E := Subfield.subset_closure (Or.inl Δ.h₀)
  have hdrE : ∀ f ∈ C.FunctionSubfieldOver E, Δ.dr f ∈ C.FunctionSubfieldOver E := ((hDe2 p K k Ω hp hU C hC Δ).2.2.2 E).2
  have hc₁ : δ₁ Δ.t₀ ∈ C.FunctionSubfieldOver E := (hL₁.1 _ ht₀ _ ht₀).1
  let δ : C.F → C.F := fun f => δ₁ f - δ₁ Δ.t₀ * Δ.dr f
  have hL : IsDerivationLiftToFunctions C E D δ := by
    refine ⟨fun a ha b hb => ⟨?_, ?_, ?_⟩, fun a ha => ?_⟩
    · exact sub_mem (hL₁.1 a ha b hb).1 (mul_mem hc₁ (hdrE a ha))
    · simp only [δ]; rw [(hL₁.1 a ha b hb).2.1, map_add]; ring
    · simp only [δ]; rw [(hL₁.1 a ha b hb).2.2, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    · simp only [δ]; rw [hL₁.2 a ha, Derivation.map_algebraMap, mul_zero, sub_zero]
  have hδt : δ Δ.t₀ = 0 := by simp only [δ]; rw [Δ.h₁, mul_one, sub_self]
  obtain ⟨γ, hγ⟩ := hAv0.1 p K k Ω hp hU C hC E X hX.1
  have had : IsAdmissibleDifferentialChoice k Δ Δ' P X D δ γ := ⟨hFl, hL, hδt, hγ⟩
  have hKp := hRg p K k Ω hp hU C hC Δ E D δ hE hDer hL hδt
  have hmono : C.FunctionSubfieldOver (k0 K k Ω) ≤ C.FunctionSubfieldOver E := functionsOver_mono₅ hE
  have hav : ∀ h ∈ Δ.FormsWithBoundedPoles 0, h ∈ C.FunctionSubfieldOver (k0 K k Ω) → Δ.av δ 0 X γ h ∈ E := fun h hh hk =>
    hAv0.2.2.2 p K k Ω hp hU C hC Δ E D δ 0 h X hDer hL (zero_mem _) hKp hh hX.1 (hmono hk) γ hγ
  let φ : C.F → C'.F := fun h => if hm : Δ.av δ 0 X γ h ∈ E then
    Classical.choose (LiftedDerivationValues.pre hp hU hC' hP hm) else 0
  have hφ : ∀ h ∈ Δ.FormsWithBoundedPoles 0, h ∈ C.FunctionSubfieldOver (k0 K k Ω) →
      φ h ∈ C'.FunctionSubfieldOver (k0 K k Ω) ∧ C'.vl P (φ h) = Δ.av δ 0 X γ h := by
    intro h hh hk
    have hm := hav h hh hk
    simp only [φ, dif_pos hm]
    exact Classical.choose_spec (LiftedDerivationValues.pre hp hU hC' hP hm)
  have hreg := LiftedDerivationValues.reg hp hU hC' hP
  obtain ⟨A, hA⟩ := hLx p K k Ω hp hU C hC (Δ.FormsWithBoundedPoles 0) C' (Δ'.FormsWithBoundedPoles 0) φ
    (fun h hh hk => hOm p K k Ω hp hU C hC Δ C' hC' Δ' P hP X hX D δ γ had h hh hk _
      (hφ h hh hk).1 (hφ h hh hk).2)
    (fun h hh hk h' hh' hk' => by
      obtain ⟨a1, a2⟩ := hφ h hh hk
      obtain ⟨b1, b2⟩ := hφ h' hh' hk'
      obtain ⟨c1, c2⟩ := hφ (h + h') (add_mem hh hh') (add_mem hk hk')
      refine inj hp hU hC' hP c1 (add_mem a1 b1) ?_
      rw [c2, PlaceValueLinearity.value_add₂ C' hF' P _ _ (hreg _ a1) (hreg _ b1), a2, b2]
      have := formValue_smul_add₂ hp hU hC Δ δ 0 X γ 1 h h'
      rwa [one_smul, one_mul] at this)
    (fun c hc h hh hk => by
      obtain ⟨a1, a2⟩ := hφ h hh hk
      have hch : c • h ∈ C.FunctionSubfieldOver (k0 K k Ω) := by
        rw [Algebra.smul_def]; exact mul_mem (alg_mem hc) hk
      obtain ⟨c1, c2⟩ := hφ (c • h) (Submodule.smul_mem _ c hh) hch
      have hcf : c • φ h ∈ C'.FunctionSubfieldOver (k0 K k Ω) := by
        rw [Algebra.smul_def]; exact mul_mem (alg_mem hc) a1
      refine inj hp hU hC' hP c1 hcf ?_
      rw [c2, PlaceValueLinearity.value_smul₂ C' hF' P c _ (hreg _ a1), a2]
      have h0 : Δ.av δ 0 X γ 0 = 0 := by
        have := formValue_smul_add₂ hp hU hC Δ δ 0 X γ 1 0 0
        rw [one_smul, add_zero, one_mul] at this
        linear_combination (-1 : Ω) * this
      have := formValue_smul_add₂ hp hU hC Δ δ 0 X γ c h 0
      rwa [add_zero, h0, add_zero] at this)
  refine ⟨A, D, δ, γ, had, fun h hk => ?_⟩
  rw [hA h hk]
  exact hφ h h.2 hk

end PadicSections.G.Mv
