import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ThetaRatioRationality
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaNetRationality.AlgebraicDescent

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ExistsCurveDataDetNeZero : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g → ∀ a : T.M, T.Gen C.g (k0 K k Ω) a →
  ∀ (l : Ω →ₗ[↥(k0 K k Ω ⊔ T.fl (p • a))] ↥(k0 K k Ω ⊔ T.fl (p • a))) (N : ℕ) (Bt : Fin N → Fin p → T.M) (X₀ : T.M) (r : Fin N → Ω),
    T8d T p (k0 K k Ω) a Bt X₀ r → (∀ i, l (r i) = 0) →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω) (e : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)),
    C.IsJacobianData (k0 K k Ω) T Φ d e i →
  ∀ (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L → (k0 K k Ω ⊔ T.fl (p • a)) ≤ L → (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}) ≤ L →
    (∀ x ∈ L, IsAlgebraic ↥(k0 K k Ω ⊔ T.fl (p • a)) x) → ∀ P : Fin C.g → C.CurvePlace₂, C.IsIndependentGenericPoints L P → ∀ Δ : CoordinateDerivation₂ C,
    ∃ (η : Fin C.g → Ω) (h : Fin C.g → C.F) (γ ω₀ : C.F) (Y : C.Dv),
      γ ≠ 0 ∧ B.IsDivOf Ω C.F γ (p • (i a : C.Dv) - Y) ∧ Y ∈ RationallySpannedDivisors C (k0 K k Ω ⊔ T.fl (p • a)) ∧ γ ∈ C.FunctionSubfieldOver L ∧
        ω₀ ∈ C.FunctionSubfieldOver (k0 K k Ω ⊔ T.fl (p • a)) ∧ (∀ q, η q ∈ L) ∧ (∀ q, h q ∈ Δ.FormsWithBoundedPoles 0 ∧ h q ∈ C.FunctionSubfieldOver (k0 K k Ω)) ∧
        Δ.dl γ = ω₀ + ∑ q, η q • h q ∧
      (∀ q j, C.vl (P j) (h q) ∈ ((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j, C.ptF (k0 K k Ω) (P j)).toSubfield) ∧
      (Matrix.of fun q j => C.vl (P j) (h q)).det ≠ 0

theorem rationallySpannedDivisors_mono {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    {L L' : IntermediateField K Ω} (h : L ≤ L') {Y : C.Dv} (hY : Y ∈ RationallySpannedDivisors C L) : Y ∈ RationallySpannedDivisors C L' := by
  intro M
  have e := hY M
  unfold Cv.IsSpannedOverSubfield at e ⊢
  refine le_antisymm ?_ (Submodule.span_le.2 Set.inter_subset_left)
  conv_lhs => rw [e]
  exact Submodule.span_mono (Set.inter_subset_inter_right _ (FL_monotone C h))

theorem existsDlogDecomposition_of_curveDataDetNeZero (hCd : CurveDerivationStatementB) (hWC1 : ExistsCurveDataDetNeZero) : ExistsDlogDecomposition := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd L hCl hL0 hL1 halg P hP Δ
  obtain ⟨η, h, γ, ω₀, Y, hγ, hdiv, hY, hγL, hω, hηL, hh, hdl, hHM, hdet⟩ :=
    hWC1 p K k Ω hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd L hCl hL0 hL1 halg P hP Δ
  let L₀ : IntermediateField K Ω := (k0 K k Ω ⊔ T.fl (p • a))
  let M : IntermediateField K Ω := (k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j, C.ptF (k0 K k Ω) (P j)
  have hL₀M : L₀ ≤ M := le_sup_left
  let E : IntermediateField K Ω := (IntermediateField.adjoin L₀ (Set.range η)).restrictScalars K
  have hL₀E : L₀ ≤ E := fun x hx => (IntermediateField.adjoin L₀ (Set.range η)).algebraMap_mem ⟨x, hx⟩
  have hηE : ∀ q, η q ∈ E := fun q => IntermediateField.subset_adjoin L₀ _ ⟨q, rfl⟩
  have hk0 : k0 K k Ω ≤ L₀ := le_sup_left
  have hdlE : Δ.dl γ ∈ C.FunctionSubfieldOver E := by
    rw [hdl]
    refine (C.FunctionSubfieldOver E).add_mem (FL_monotone C hL₀E hω) ((C.FunctionSubfieldOver E).sum_mem fun q _ => ?_)
    rw [Algebra.smul_def]
    refine (C.FunctionSubfieldOver E).mul_mem (Subfield.subset_closure (Or.inr ⟨η q, hηE q, rfl⟩)) ?_
    exact FL_monotone C (hk0.trans hL₀E) (hh q).2
  have hfl : ∀ Y, T.fl Y = C.fl (i Y : C.Dv) := hJd.2.2.2.2.2.2.1
  have hpow : ∀ c ∈ T.fl a, c ^ p ∈ E := by
    intro c hc
    rw [hfl a] at hc
    exact hCd p K k Ω hp hU C hC.1 Δ E γ Y (i a : C.Dv) hdiv hγ (rationallySpannedDivisors_mono C hL₀E hY) (i a).2 hdlE c hc
  let A := IntermediateField.adjoin (↥((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j, C.ptF (k0 K k Ω) (P j)).toSubfield) (Set.range η)
  have hMA : ∀ x ∈ M, x ∈ A := fun x hx => A.algebraMap_mem (⟨x, hx⟩ : ↥((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j, C.ptF (k0 K k Ω) (P j)).toSubfield)
  have hEA : ∀ x ∈ E, x ∈ A := by
    intro x hx
    have hx' : x ∈ (IntermediateField.adjoin L₀ (Set.range η)).toSubfield := hx
    rw [IntermediateField.adjoin_toSubfield] at hx'
    have : Subfield.closure (Set.range (algebraMap L₀ Ω) ∪ Set.range η) ≤ A.toSubfield := by
      rw [Subfield.closure_le]
      rintro y (⟨z, rfl⟩ | ⟨q, rfl⟩)
      · exact hMA _ (hL₀M z.2)
      · exact IntermediateField.subset_adjoin _ _ ⟨q, rfl⟩
    exact this hx'
  let A' : IntermediateField K Ω := A.toSubfield.toIntermediateField fun x =>
    hMA _ (hL₀M (hk0 ((k0 K k Ω).algebraMap_mem x)))
  have hL1A : (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}) ≤ A' := by
    refine sup_le (fun x hx => hMA x (hL₀M (hk0 hx))) ?_
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨c, hc, rfl⟩
    exact hEA _ (hpow c hc)
  refine ⟨η, h, γ, ω₀, Y, hγ, hdiv, hY, hγL, hω, hηL, hh, hdl, ?_, fun c hc => hL1A hc, hHM, hdet⟩
  intro q
  have halgq : IsAlgebraic L₀ (η q) := halg _ (hηL q)
  have halgM : IsAlgebraic M (η q) := isAlgebraic_of_intermediateField_le₃ hL₀M halgq
  exact halgM.isIntegral

end PadicSections.G.Mv
