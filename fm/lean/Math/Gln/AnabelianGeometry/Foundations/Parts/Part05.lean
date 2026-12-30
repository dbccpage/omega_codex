import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialsAlongCorrespondence.ValuesOfForms

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace FormMapExtensionality

open FormValueLinearity

theorem triple (hKa0 : KodairaSpencerStatement) (hAv0 : LocalEquationProperties) (hDe2 : DerivationStatementTwo) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {C' : Cv K Ω} (hC' : C'.IsCurveModel)
    (Δ' : CoordinateDerivation₂ C') {P : C'.CurvePlace₂} (hP : C'.IsGenericPointOver (k0 K k Ω) P) {X : C.Dv} (hX : IsPointFieldDegreeZeroDivisor k C P X) :
    ∃ (D : Ω → Ω) (δ : C.F → C.F) (γ : C.CurvePlace₂ → C.F), IsAdmissibleDifferentialChoice k Δ Δ' P X D δ γ := by
  set E := C'.ptF (k0 K k Ω) P with hEdef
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
  exact ⟨D, δ, γ, hFl, hL, hδt, hγ⟩

theorem ext_W (hDe2 : DerivationStatementTwo) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {C' : Cv K Ω} {M' : Submodule Ω C'.F}
    (A A₂ : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] M') (key : ∀ h : Δ.FormsWithBoundedPoles 0, (h : C.F) ∈ C.FunctionSubfieldOver (k0 K k Ω) → A₂ h = A h) :
    A₂ = A := by
  have hspan : Submodule.span Ω ((Δ.FormsWithBoundedPoles 0 : Set C.F) ∩ C.FunctionSubfieldOver (k0 K k Ω)) = Δ.FormsWithBoundedPoles 0 := by
    have h0 := ((hDe2 p K k Ω hp hU C hC Δ).2.2.2 (k0 K k Ω)).1 0
    have e : Δ.K₀ + C.nInf 0 = Δ.K₀ + 0 := by simp [Cv.nInf]
    rw [e] at h0
    exact h0.symm
  have main : ∀ x (hx : x ∈ Submodule.span Ω ((Δ.FormsWithBoundedPoles 0 : Set C.F) ∩ C.FunctionSubfieldOver (k0 K k Ω)))
      (hx' : x ∈ Δ.FormsWithBoundedPoles 0), ((A₂ ⟨x, hx'⟩ : M') : C'.F) = A ⟨x, hx'⟩ := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => intro hy'; exact congrArg Subtype.val (key ⟨y, hy'⟩ hy.2)
    | zero =>
      intro h0
      have e : (⟨0, h0⟩ : Δ.FormsWithBoundedPoles 0) = 0 := rfl
      rw [e, map_zero, map_zero]
    | add y z hy hz ihy ihz =>
      intro hyz
      have hy' : y ∈ Δ.FormsWithBoundedPoles 0 := hspan ▸ hy
      have hz' : z ∈ Δ.FormsWithBoundedPoles 0 := hspan ▸ hz
      have e : (⟨y + z, hyz⟩ : Δ.FormsWithBoundedPoles 0) = ⟨y, hy'⟩ + ⟨z, hz'⟩ := rfl
      rw [e, map_add, map_add, Submodule.coe_add, Submodule.coe_add, ihy hy', ihz hz']
    | smul c y hy ihy =>
      intro hcy
      have hy' : y ∈ Δ.FormsWithBoundedPoles 0 := hspan ▸ hy
      have e : (⟨c • y, hcy⟩ : Δ.FormsWithBoundedPoles 0) = c • ⟨y, hy'⟩ := rfl
      rw [e, map_smul, map_smul, Submodule.coe_smul, Submodule.coe_smul, ihy hy']
  ext h
  exact main h (hspan.symm ▸ h.2) h.2

end FormMapExtensionality

end PadicSections.G.Mv
