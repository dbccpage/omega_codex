import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ExistsFunctionsWithPointValues : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g → ∀ a : T.M, T.Gen C.g (k0 K k Ω) a →
  ∀ (l : Ω →ₗ[↥(k0 K k Ω ⊔ T.fl (p • a))] ↥(k0 K k Ω ⊔ T.fl (p • a))) (N : ℕ) (Bt : Fin N → Fin p → T.M) (X₀ : T.M) (r : Fin N → Ω),
    T8d T p (k0 K k Ω) a Bt X₀ r → (∀ i, l (r i) = 0) →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω) (e : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)),
    C.IsJacobianData (k0 K k Ω) T Φ d e i →
  ∀ (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L → (k0 K k Ω ⊔ T.fl (p • a)) ≤ L → (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}) ≤ L →
    (∀ x ∈ L, IsAlgebraic ↥(k0 K k Ω ⊔ T.fl (p • a)) x) → ∀ P : Fin C.g → C.CurvePlace₂, C.IsIndependentGenericPoints L P → ∀ Δ : CoordinateDerivation₂ C,
    ∀ (ao : T.M) (η : Fin C.g → Ω) (h : Fin C.g → C.F) (γ ω₀ : C.F) (Y : C.Dv), ao - a ∈ T.Λ ∧ γ ≠ 0 ∧ B.IsDivOf Ω C.F γ (p • (i ao : C.Dv) - Y) ∧ Y ∈ RationallySpannedDivisors C (k0 K k Ω ⊔ T.fl (p • a)) ∧
        γ ∈ C.FunctionSubfieldOver L ∧ ω₀ ∈ C.FunctionSubfieldOver (k0 K k Ω ⊔ T.fl (p • a)) ∧ (∀ q, η q ∈ L) ∧ (∀ q, h q ∈ Δ.FormsWithBoundedPoles 0 ∧ h q ∈ C.FunctionSubfieldOver (k0 K k Ω)) ∧
        Δ.dl γ = ω₀ + ∑ q, η q • h q →
    ∀ (X : T.M) (i₀ : Fin N), (i X : C.Dv) = C.nInf (C.g : ℤ) - C.PlaceSumDivisor₂ P → T.ThetaTranslateProduct (Bt i₀) X ≠ 0 →
    ∀ j : Fin C.g,
    ∃ σt : Fin N → C.F, ∀ i', σt i' ∈ C.FunctionSubfieldOver (L ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L (P i')) ∧ C.vl (P j) (σt i') = (fun i' => (T.ThetaTranslateProduct (Bt i') X / T.ThetaTranslateProduct (Bt i') X₀) / (T.ThetaTranslateProduct (Bt i₀) X / T.ThetaTranslateProduct (Bt i₀) X₀)) i' ∧
      Δ.dr (σt i') ∈ (P j).1 ∧ C.vl (P j) (Δ.dr (σt i')) ∈ ((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j', C.ptF (k0 K k Ω) (P j')).toSubfield

def ExistsFunctionWithValueAndDlog : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g → ∀ a : T.M, T.Gen C.g (k0 K k Ω) a →
  ∀ (l : Ω →ₗ[↥(k0 K k Ω ⊔ T.fl (p • a))] ↥(k0 K k Ω ⊔ T.fl (p • a))) (N : ℕ) (Bt : Fin N → Fin p → T.M) (X₀ : T.M) (r : Fin N → Ω),
    T8d T p (k0 K k Ω) a Bt X₀ r → (∀ i, l (r i) = 0) →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω) (e : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)),
    C.IsJacobianData (k0 K k Ω) T Φ d e i →
  ∀ (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L → (k0 K k Ω ⊔ T.fl (p • a)) ≤ L → (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}) ≤ L →
    (∀ x ∈ L, IsAlgebraic ↥(k0 K k Ω ⊔ T.fl (p • a)) x) → ∀ P : Fin C.g → C.CurvePlace₂, C.IsIndependentGenericPoints L P → ∀ Δ : CoordinateDerivation₂ C,
    ∀ (ao : T.M) (η : Fin C.g → Ω) (h : Fin C.g → C.F) (γ ω₀ : C.F) (Y : C.Dv), ao - a ∈ T.Λ ∧ γ ≠ 0 ∧ B.IsDivOf Ω C.F γ (p • (i ao : C.Dv) - Y) ∧ Y ∈ RationallySpannedDivisors C (k0 K k Ω ⊔ T.fl (p • a)) ∧
        γ ∈ C.FunctionSubfieldOver L ∧ ω₀ ∈ C.FunctionSubfieldOver (k0 K k Ω ⊔ T.fl (p • a)) ∧ (∀ q, η q ∈ L) ∧ (∀ q, h q ∈ Δ.FormsWithBoundedPoles 0 ∧ h q ∈ C.FunctionSubfieldOver (k0 K k Ω)) ∧
        Δ.dl γ = ω₀ + ∑ q, η q • h q →
    ∀ (X : T.M) (i₀ : Fin N), (i X : C.Dv) = C.nInf (C.g : ℤ) - C.PlaceSumDivisor₂ P → T.ThetaTranslateProduct (Bt i₀) X ≠ 0 →
    ∀ j : Fin C.g,
    ∃ Ψ ρ : C.F, Ψ ∈ C.FunctionSubfieldOver (L ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L (P i')) ∧ C.vl (P j) Ψ = ∑ i', r i' * (fun i' => (T.ThetaTranslateProduct (Bt i') X / T.ThetaTranslateProduct (Bt i') X₀) / (T.ThetaTranslateProduct (Bt i₀) X / T.ThetaTranslateProduct (Bt i₀) X₀)) i' ∧
      Δ.dr Ψ = (Δ.dl γ + ρ) * Ψ ∧ ρ ∈ (P j).1 ∧ C.vl (P j) ρ ∈ ((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j', C.ptF (k0 K k Ω) (P j')).toSubfield

theorem value_neg_of_regular {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (C : Cv K Ω)
    (hF : B.IsFunField Ω C.F) (V : C.CurvePlace₂) (f : C.F) (hf : f ∈ V.1) : C.vl V (-f) = -C.vl V f := by
  have e : -f = (-1 : Ω) • f := by rw [neg_one_smul]
  rw [e, PlaceValueLinearity.value_smul₂ C hF V _ _ hf]; ring

theorem value_inv_of_regular {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (C : Cv K Ω)
    (hF : B.IsFunField Ω C.F) (V : C.CurvePlace₂) (f : C.F) (hf : f ∈ V.1) (hf' : f⁻¹ ∈ V.1) :
    C.vl V f⁻¹ = (C.vl V f)⁻¹ := by
  by_cases h0 : f = 0
  · subst h0
    have hz : C.vl V (0 : C.F) = 0 := by simpa using PlaceValueLinearity.value_algebraMap₃ C V 0
    rw [inv_zero, hz, inv_zero]
  · have h1 : C.vl V f * C.vl V f⁻¹ = 1 := by
      rw [← PlaceValueLinearity.value_mul₃ C hF V _ _ hf hf', mul_inv_cancel₀ h0]
      simpa using PlaceValueLinearity.value_algebraMap₃ C V 1
    exact (eq_inv_of_mul_eq_one_right h1)

theorem value_mem_sup_pointField_of_regular {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (C : Cv K Ω)
    (hF : B.IsFunField Ω C.F) (V : C.CurvePlace₂) (k₀ L : IntermediateField K Ω) (hk : k₀ ≤ L)
    (hreg : ∀ f ∈ C.FunctionSubfieldOver L, f ∈ V.1) : ∀ f ∈ C.FunctionSubfieldOver L, C.vl V f ∈ L ⊔ C.ptF k₀ V := by
  intro f hf
  have h0 : ∀ f ∈ C.FunctionSubfieldOver k₀, f ∈ V.1 := fun f hf => hreg f (FL_monotone C hk hf)
  induction hf using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨c, hc, rfl⟩
    · have hxk : x ∈ C.FunctionSubfieldOver k₀ := Subfield.subset_closure (Or.inl hx)
      exact le_sup_right (a := L)
        (IntermediateField.subset_adjoin K _ (Or.inr ⟨x, hxk, h0 x hxk, rfl⟩))
    · rw [PlaceValueLinearity.value_algebraMap₃]; exact le_sup_left (b := C.ptF k₀ V) hc
  | one => have := PlaceValueLinearity.value_algebraMap₃ C V 1; rw [map_one] at this; rw [this]; exact one_mem _
  | add x y hx hy ihx ihy =>
    rw [PlaceValueLinearity.value_add₂ C hF V _ _ (hreg x hx) (hreg y hy)]; exact add_mem ihx ihy
  | neg x hx ihx => rw [value_neg_of_regular C hF V _ (hreg x hx)]; exact neg_mem ihx
  | inv x hx ihx =>
    rw [value_inv_of_regular C hF V _ (hreg x hx) (hreg _ (inv_mem hx))]; exact inv_mem ihx
  | mul x y hx hy ihx ihy =>
    rw [PlaceValueLinearity.value_mul₃ C hF V _ _ (hreg x hx) (hreg y hy)]; exact mul_mem ihx ihy

theorem eq_zero_of_value_eq_zero_of_generic {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (C : Cv K Ω)
    (hF : B.IsFunField Ω C.F) (V : C.CurvePlace₂) (L : IntermediateField K Ω) (hV : C.IsGenericPointOver L V)
    (f : C.F) (hfL : f ∈ C.FunctionSubfieldOver L) (hfV : f ∈ V.1) (h0 : C.vl V f = 0) : f = 0 := by
  have hcst : f ∈ algebraMap Ω C.F '' (L : Set Ω) := by
    by_contra hn
    refine hV f hfL hn ⟨hfV, 0, zero_mem _, ?_⟩
    have := C.valuation_sub_placeValue_lt_one_of_mem hF inferInstance V hfV
    rwa [h0] at this
  obtain ⟨c, -, hc⟩ := hcst
  have hc0 : c = 0 := by
    have := C.placeValue_algebraMap₂ hF inferInstance V c
    rw [hc, h0] at this; exact this.symm
  rw [← hc, hc0, map_zero]

theorem shiftedLiftedRelation_of_pointValues_dlog (hGv : GenericValuesStatement) (h1 : ExistsFunctionsWithPointValues) (h2 : ExistsFunctionWithValueAndDlog) : ShiftedLiftedDependenceRelation := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd L hCl hL0 hL1 halg P hP Δ
    ao η h γ ω₀ Y hcv X i₀ hX hDn j
  obtain ⟨σt, hσ⟩ := h1 p K k Ω hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd L hCl hL0 hL1 halg P hP Δ
    ao η h γ ω₀ Y hcv X i₀ hX hDn j
  obtain ⟨Ψ, ρ, hΨL, hΨv, hΨd, hρ, hρM⟩ := h2 p K k Ω hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd L
    hCl hL0 hL1 halg P hP Δ ao η h γ ω₀ Y hcv X i₀ hX hDn j
  obtain ⟨hao, hγ, hdiv, hY, hγL, hω, hηL, hh, hdl⟩ := hcv
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1.1
  have hLj : L ≤ (L ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L (P i')) := le_sup_left
  have hL₀ : (k0 K k Ω ⊔ T.fl (p • a)) ≤ (L ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L (P i')) := hL0.trans hLj
  have hreg : ∀ f ∈ C.FunctionSubfieldOver (L ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L (P i')), f ∈ (P j).1 := fun f hf =>
    ((hGv p K k Ω hp hU C hC.1 (L ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L (P i'))).2 (P j)).1.1 (hP j) f hf
  have hσP : ∀ i', σt i' ∈ (P j).1 := fun i' => hreg _ (hσ i').1
  have hsm : ∀ (c : Ω) (f : C.F), c ∈ (L ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L (P i')) → f ∈ C.FunctionSubfieldOver (L ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L (P i')) → c • f ∈ C.FunctionSubfieldOver (L ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L (P i')) := by
    intro c f hc hf
    rw [Algebra.smul_def]
    exact Subfield.mul_mem _ (Subfield.subset_closure (Or.inr ⟨c, hc, rfl⟩)) hf
  have hrL : ∀ i', r i' ∈ L := fun i' => hL1 ((hd.2.2.1 i').2.2.2)
  refine ⟨σt, ρ, fun i' => ⟨hσP i', (hσ i').2.1⟩, fun i' => (hσ i').2.2, ?_, ?_, hρ, hρM, ?_, ?_, ?_⟩
  · intro c hc
    have hmem : (∑ i', (c i' : Ω) • σt i') ∈ C.FunctionSubfieldOver (L ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L (P i')) :=
      Subfield.sum_mem _ fun i' _ => hsm _ _ (hL₀ (c i').2) (hσ i').1
    obtain ⟨hV, hv⟩ := mem_and_placeValue_sum_smul C hF (P j) (fun i' => (c i' : Ω)) σt hσP
    refine eq_zero_of_value_eq_zero_of_generic C hF (P j) _ (hP j) _ hmem hV ?_
    rw [hv, ← hc]
    exact Finset.sum_congr rfl fun i' _ => by rw [(hσ i').2.1, mul_comm]
  · have hmem : (∑ i', r i' • σt i') ∈ C.FunctionSubfieldOver (L ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L (P i')) :=
      Subfield.sum_mem _ fun i' _ => hsm _ _ (hLj (hrL i')) (hσ i').1
    obtain ⟨hV, hv⟩ := mem_and_placeValue_sum_smul C hF (P j) r σt hσP
    have hΨP : Ψ ∈ (P j).1 := hreg _ hΨL
    have heq : ∑ i', r i' • σt i' = Ψ := by
      refine sub_eq_zero.1 (eq_zero_of_value_eq_zero_of_generic C hF (P j) _ (hP j) _ (Subfield.sub_mem _ hmem hΨL)
        (sub_mem hV hΨP) ?_)
      rw [sub_eq_add_neg, PlaceValueLinearity.value_add₂ C hF (P j) _ _ hV (neg_mem hΨP),
        value_neg_of_regular C hF (P j) _ hΨP, hv, hΨv, ← sub_eq_add_neg, sub_eq_zero]
      exact Finset.sum_congr rfl fun i' _ => by rw [(hσ i').2.1]
    rw [heq]; exact hΨd
  · exact hreg _ (FL_monotone C hL₀ hω)
  · have h3 := value_mem_sup_pointField_of_regular C hF (P j) (k0 K k Ω) (k0 K k Ω ⊔ T.fl (p • a)) le_sup_left
      (fun f hf => hreg f (FL_monotone C hL₀ hf)) ω₀ hω
    have h4 : (k0 K k Ω ⊔ T.fl (p • a)) ⊔ C.ptF (k0 K k Ω) (P j) ≤
        (k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j', C.ptF (k0 K k Ω) (P j') :=
      sup_le_sup_left (le_iSup (fun j' => C.ptF (k0 K k Ω) (P j')) j) _
    exact h4 h3
  · intro q
    exact hreg _ (FL_monotone C ((le_sup_left : k0 K k Ω ≤ k0 K k Ω ⊔ T.fl (p • a)).trans hL₀) (hh q).2)

end PadicSections.G.Mv
