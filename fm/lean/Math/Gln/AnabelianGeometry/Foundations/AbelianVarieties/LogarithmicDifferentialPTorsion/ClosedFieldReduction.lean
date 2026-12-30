import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.FunctionUpToPthPower
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaValues.ValuesOfFunctions

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ExistsClosedFieldOneGenericPoint : Prop :=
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
    ∃ E : IntermediateField K Ω, IsAlgClosedFiniteTrdeg E ∧ (L ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L (P i')) ≤ E ∧ C.IsGenericPointOver E (P j) ∧ ∀ i', i' ≠ j → C.IsRationalPointOver E (P i')

def ExistsPowerQuotientOverClosedField : Prop :=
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
    ∀ E : IntermediateField K Ω, IsAlgClosedFiniteTrdeg E → (L ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L (P i')) ≤ E → C.IsGenericPointOver E (P j) → (∀ i', i' ≠ j → C.IsRationalPointOver E (P i')) →
    ∃ (Ψ φ f : C.F) (c : Ω), Ψ ∈ C.FunctionSubfieldOver E ∧ C.vl (P j) Ψ = ∑ i', r i' * (fun i' => (T.ThetaTranslateProduct (Bt i') X / T.ThetaTranslateProduct (Bt i') X₀) / (T.ThetaTranslateProduct (Bt i₀) X / T.ThetaTranslateProduct (Bt i₀) X₀)) i' ∧
      Ψ * f = c • (γ * φ ^ p) ∧ f ∈ C.FunctionSubfieldOver ((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF (k0 K k Ω) (P i')) ∧ f ≠ 0

theorem s2T_of (hGv : GenericValuesStatement) (hDe2 : DerivationStatementTwo) (hJ6 : J6) (hJp : RationalSpanStatement) (hPv : PlaceDivisorSecondStatement)
    (hEx : ExistsClosedFieldOneGenericPoint) (hE : ExistsPowerQuotientOverClosedField) : ExistsPowerQuotientFunction := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd L hCl hL0 hL1 halg P hP Δ
    ao η h γ ω₀ Y hcv X i₀ hX hDn j
  obtain ⟨E, hEcl, hLE, hGpE, hPtE⟩ := hEx p K k Ω hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd L hCl
    hL0 hL1 halg P hP Δ ao η h γ ω₀ Y hcv X i₀ hX hDn j
  obtain ⟨Ψ, φ, f, c, hΨE, hΨv, hΨf, hfM, hf0⟩ := hE p K k Ω hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i
    hJd L hCl hL0 hL1 halg P hP Δ ao η h γ ω₀ Y hcv X i₀ hX hDn j E hEcl hLE hGpE hPtE
  have hs1 := exists_functions_with_pointValues hGv hDe2 hJ6 hJp hPv p K k Ω hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i
    hJd L hCl hL0 hL1 halg P hP Δ ao η h γ ω₀ Y hcv X i₀ hX hDn j
  obtain ⟨σt, hσt⟩ := hs1
  have : IsAlgClosed Ω := hU.2.2.1
  have hMd := hC.1
  have hF : B.IsFunField Ω C.F := hMd.1
  have hregE : ∀ g ∈ C.FunctionSubfieldOver E, g ∈ (P j).1 := fun g hg =>
    ((hGv p K k Ω hp hU C hMd E).2 (P j)).1.1 hGpE g hg
  have hregL : ∀ g ∈ C.FunctionSubfieldOver (L ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L (P i')), g ∈ (P j).1 := fun g hg =>
    ((hGv p K k Ω hp hU C hMd (L ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L (P i'))).2 (P j)).1.1 (hP j) g hg
  have hrL : ∀ i', r i' ∈ (L ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L (P i')) := fun i' => (le_sup_left : L ≤ _) (hL1 (hd.2.2.1 i').2.2.2)
  let Ψ' : C.F := ∑ i', r i' • σt i'
  have hΨ'L : Ψ' ∈ C.FunctionSubfieldOver (L ⊔ ⨆ (i' : Fin C.g) (_ : i' ≠ j), C.ptF L (P i')) := (C.FunctionSubfieldOver _).sum_mem fun i' _ => by
    rw [Algebra.smul_def]
    exact (C.FunctionSubfieldOver _).mul_mem (Subfield.subset_closure (Or.inr ⟨r i', hrL i', rfl⟩)) (hσt i').1
  have hΨ'v : C.vl (P j) Ψ' = ∑ i', r i' * (fun i' => (T.ThetaTranslateProduct (Bt i') X / T.ThetaTranslateProduct (Bt i') X₀) / (T.ThetaTranslateProduct (Bt i₀) X / T.ThetaTranslateProduct (Bt i₀) X₀)) i' := by
    rw [PlaceValueLinearity.value_sum₂ C hF (P j) _ _ (fun i' _ => smul_mem_place_of_mem C (P j) _ (hregL _ (hσt i').1))]
    exact Finset.sum_congr rfl fun i' _ => by
      rw [PlaceValueLinearity.value_smul₂ C hF (P j) _ _ (hregL _ (hσt i').1), (hσt i').2.1]
  have hΨ'E : Ψ' ∈ C.FunctionSubfieldOver E := FL_monotone C hLE hΨ'L
  have heq : Ψ' - Ψ = 0 := by
    refine eq_zero_of_value_eq_zero_of_generic C hF (P j) E hGpE _ ((C.FunctionSubfieldOver E).sub_mem hΨ'E hΨE)
      (sub_mem (hregE _ hΨ'E) (hregE _ hΨE)) ?_
    have e : Ψ' - Ψ = Ψ' + (-1 : Ω) • Ψ := by rw [neg_one_smul]; ring
    rw [e, PlaceValueLinearity.value_add₂ C hF (P j) _ _ (hregE _ hΨ'E) (smul_mem_place_of_mem C (P j) _ (hregE _ hΨE)),
      PlaceValueLinearity.value_smul₂ C hF (P j) _ _ (hregE _ hΨE), hΨ'v, hΨv]
    ring
  have hΨΨ : Ψ' = Ψ := sub_eq_zero.1 heq
  exact ⟨Ψ', φ, f, c, hΨ'L, hΨ'v, by rw [hΨΨ]; exact hΨf, hfM, hf0⟩

end PadicSections.G.Mv
