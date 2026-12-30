import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.FromParts
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.InvertibleValueMatrix

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ExistsLatticeShiftedCurveData : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g → ∀ a : T.M, T.Gen C.g (k0 K k Ω) a →
  ∀ (l : Ω →ₗ[↥(k0 K k Ω ⊔ T.fl (p • a))] ↥(k0 K k Ω ⊔ T.fl (p • a))) (N : ℕ) (Bt : Fin N → Fin p → T.M) (X₀ : T.M) (r : Fin N → Ω),
    T8d T p (k0 K k Ω) a Bt X₀ r → (∀ i, l (r i) = 0) →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω) (e : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)),
    C.IsJacobianData (k0 K k Ω) T Φ d e i →
  ∀ (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L → (k0 K k Ω ⊔ T.fl (p • a)) ≤ L → (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}) ≤ L →
    (∀ x ∈ L, IsAlgebraic ↥(k0 K k Ω ⊔ T.fl (p • a)) x) → ∀ P : Fin C.g → C.CurvePlace₂, C.IsIndependentGenericPoints L P → ∀ Δ : CoordinateDerivation₂ C,
    ∃ (ao : T.M) (η : Fin C.g → Ω) (h : Fin C.g → C.F) (γ ω₀ : C.F) (Y : C.Dv),
      ao - a ∈ T.Λ ∧ γ ≠ 0 ∧ B.IsDivOf Ω C.F γ (p • (i ao : C.Dv) - Y) ∧ Y ∈ RationallySpannedDivisors C (k0 K k Ω ⊔ T.fl (p • a)) ∧
        γ ∈ C.FunctionSubfieldOver L ∧ ω₀ ∈ C.FunctionSubfieldOver (k0 K k Ω ⊔ T.fl (p • a)) ∧ (∀ q, η q ∈ L) ∧ (∀ q, h q ∈ Δ.FormsWithBoundedPoles 0 ∧ h q ∈ C.FunctionSubfieldOver (k0 K k Ω)) ∧
        Δ.dl γ = ω₀ + ∑ q, η q • h q ∧ LinearIndependent Ω h

def ShiftedLiftedDependenceRelation : Prop :=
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
    ∀ j : Fin C.g, ∃ (σt : Fin N → C.F) (ρ : C.F),
      (∀ i', σt i' ∈ (P j).1 ∧ C.vl (P j) (σt i') = (fun i' => (T.ThetaTranslateProduct (Bt i') X / T.ThetaTranslateProduct (Bt i') X₀) / (T.ThetaTranslateProduct (Bt i₀) X / T.ThetaTranslateProduct (Bt i₀) X₀)) i') ∧
      (∀ i', Δ.dr (σt i') ∈ (P j).1 ∧ C.vl (P j) (Δ.dr (σt i')) ∈ ((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j, C.ptF (k0 K k Ω) (P j)).toSubfield) ∧
      (∀ c : Fin N → ↥(k0 K k Ω ⊔ T.fl (p • a)), ∑ i', (fun i' => (T.ThetaTranslateProduct (Bt i') X / T.ThetaTranslateProduct (Bt i') X₀) / (T.ThetaTranslateProduct (Bt i₀) X / T.ThetaTranslateProduct (Bt i₀) X₀)) i' * (c i' : Ω) = 0 → ∑ i', (c i' : Ω) • σt i' = 0) ∧
      Δ.dr (∑ i', r i' • σt i') = (Δ.dl γ + ρ) * ∑ i', r i' • σt i' ∧
      ρ ∈ (P j).1 ∧ C.vl (P j) ρ ∈ ((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j, C.ptF (k0 K k Ω) (P j)).toSubfield ∧ ω₀ ∈ (P j).1 ∧ C.vl (P j) ω₀ ∈ ((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j, C.ptF (k0 K k Ω) (P j)).toSubfield ∧
      ∀ q, h q ∈ (P j).1

theorem existsMatrixDataAtGenericPoints_of_shiftedCurveData (hDe : DerivationStatement) (hCd : CurveDerivationStatementB) (hJ6 : J6) (hJp : RationalSpanStatement) (hPv : PlaceDivisorSecondStatement) (hGv : GenericValuesStatement)
    (hA : ExistsLatticeShiftedCurveData) (hE0 : ShiftedLiftedDependenceRelation) : ExistsMatrixDataAtGenericPoints := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl L hCl hL0 hL1 halg P hP
  obtain ⟨Φ, d, e, i, hJd⟩ := hJ
  obtain ⟨Δ⟩ := hDe p K k Ω hp hU C hC.1
  obtain ⟨ao, η, h, γ, ω₀, Y, hao, hγ, hdiv, hY, hγL, hω, hηL, hh, hdl, hli⟩ :=
    hA p K k Ω hp hU C hC T ⟨Φ, d, e, i, hJd⟩ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd L hCl hL0 hL1 halg P hP Δ
  obtain ⟨hHM, hdet⟩ := independentForms_valueMatrix_invertible_of hGv p K k Ω hp hU C hC T ⟨Φ, d, e, i, hJd⟩ hOK a hG l N Bt X₀ r
    hd hl Φ d e i hJd L hCl hL0 hL1 halg P hP Δ h hh hli
  obtain ⟨X, i₀, hX, hDn, hσ, hυ⟩ := WD_of (WD0_of hJ6) (WD3_of hJp hPv)
    p K k Ω hp hU C hC T ⟨Φ, d, e, i, hJd⟩ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd L hCl hL0 hL1 halg P hP Δ
  have HE := hE0 p K k Ω hp hU C hC T ⟨Φ, d, e, i, hJd⟩ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd L hCl hL0 hL1
    halg P hP Δ ao η h γ ω₀ Y ⟨hao, hγ, hdiv, hY, hγL, hω, hηL, hh, hdl⟩ X i₀ hX hDn
  choose σt ρ hσt hdr hlin hrel hρ hρM hωP hωM hhP using HE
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
  have hflao : T.fl a ≤ T.fl ao := by
    have h1 := hOK.o5d ao (ao - a)
    rw [hOK.o5c _ hao, sup_bot_eq] at h1
    simpa using h1
  have hpow : ∀ c ∈ T.fl a, c ^ p ∈ E := by
    intro c hc
    have hc' := hflao hc
    rw [hfl ao] at hc'
    exact hCd p K k Ω hp hU C hC.1 Δ E γ Y (i ao : C.Dv) hdiv hγ (rationallySpannedDivisors_mono C hL₀E hY) (i ao).2 hdlE c hc'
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
  have hint : ∀ q, IsIntegral ↥((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j, C.ptF (k0 K k Ω) (P j)).toSubfield (η q) := by
    intro q
    have halgq : IsAlgebraic L₀ (η q) := halg _ (hηL q)
    have halgM : IsAlgebraic M (η q) := isAlgebraic_of_intermediateField_le₃ hL₀M halgq
    exact halgM.isIntegral
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1.1
  set s := (fun i' => (T.ThetaTranslateProduct (Bt i') X / T.ThetaTranslateProduct (Bt i') X₀) / (T.ThetaTranslateProduct (Bt i₀) X / T.ThetaTranslateProduct (Bt i₀) X₀)) with hs
  refine ⟨C.g, η, s, Matrix.of fun q j => C.vl (P j) (h q), fun j i' => C.vl (P j) (Δ.dr (σt j i')),
    fun j => C.vl (P j) ω₀ + C.vl (P j) (ρ j), fun q => ⟨hηL q, hint q⟩, fun c hc => hL1A hc, hσ, hυ,
    hHM, hdet, fun j i' => (hdr j i').2, fun j => Subfield.add_mem _ (hωM j) (hρM j), ?_, ?_⟩
  · intro c hc j
    have h0 := hlin j c hc
    have h1 : ∑ i', (c i' : Ω) • Δ.dr (σt j i') = 0 := by
      have := congrArg Δ.dr h0
      simpa [map_sum] using this
    have h2 := congrArg (C.vl (P j)) h1
    rw [PlaceValueLinearity.value_sum₂ C hF (P j) _ _ (fun i' _ => smul_mem_place_of_mem C (P j) (c i' : Ω) (hdr j i').1)] at h2
    simp only [fun i' => PlaceValueLinearity.value_smul₂ C hF (P j) (c i' : Ω) _ (hdr j i').1] at h2
    have hz : C.vl (P j) 0 = 0 := by simpa using PlaceValueLinearity.value_algebraMap₃ C (P j) 0
    rw [hz] at h2
    show ∑ i', C.vl (P j) (Δ.dr (σt j i')) * (c i' : Ω) = 0
    rw [← h2]
    exact Finset.sum_congr rfl fun i' _ => mul_comm _ _
  · intro j
    have sm := fun (c : Ω) {f : C.F} (hf : f ∈ (P j).1) => smul_mem_place_of_mem C (P j) c hf
    have hυm : ∑ i', r i' • σt j i' ∈ (P j).1 := (P j).1.sum_mem fun i' _ => sm _ (hσt j i').1
    have hdlm : Δ.dl γ ∈ (P j).1 := by
      rw [hdl]; exact add_mem (hωP j) ((P j).1.sum_mem fun q _ => sm _ (hhP j q))
    have e1 : ∑ i', r i' • Δ.dr (σt j i') = Δ.dr (∑ i', r i' • σt j i') := by simp [map_sum]
    have e2 : C.vl (P j) (∑ i', r i' • Δ.dr (σt j i')) = ∑ i', C.vl (P j) (Δ.dr (σt j i')) * r i' := by
      rw [PlaceValueLinearity.value_sum₂ C hF (P j) _ _ (fun i' _ => sm _ (hdr j i').1)]
      exact Finset.sum_congr rfl fun i' _ => by
        rw [PlaceValueLinearity.value_smul₂ C hF (P j) _ _ (hdr j i').1, mul_comm]
    have e3 : C.vl (P j) (∑ i', r i' • σt j i') = ∑ i', s i' * r i' := by
      rw [PlaceValueLinearity.value_sum₂ C hF (P j) _ _ (fun i' _ => sm _ (hσt j i').1)]
      exact Finset.sum_congr rfl fun i' _ => by
        rw [PlaceValueLinearity.value_smul₂ C hF (P j) _ _ (hσt j i').1, (hσt j i').2, mul_comm]
    have e4 : C.vl (P j) (Δ.dl γ) = C.vl (P j) ω₀ + ∑ q, η q * C.vl (P j) (h q) := by
      rw [hdl, PlaceValueLinearity.value_add₂ C hF (P j) _ _ (hωP j) ((P j).1.sum_mem fun q _ => sm _ (hhP j q)),
        PlaceValueLinearity.value_sum₂ C hF (P j) _ _ (fun q _ => sm _ (hhP j q))]
      congr 1
      exact Finset.sum_congr rfl fun q _ => PlaceValueLinearity.value_smul₂ C hF (P j) _ _ (hhP j q)
    show ∑ i', C.vl (P j) (Δ.dr (σt j i')) * r i' =
      (∑ q, η q * C.vl (P j) (h q) + (C.vl (P j) ω₀ + C.vl (P j) (ρ j))) * ∑ i', s i' * r i'
    rw [← e2, e1, hrel j, PlaceValueLinearity.value_mul₃ C hF (P j) _ _ (add_mem hdlm (hρ j)) hυm,
      PlaceValueLinearity.value_add₂ C hF (P j) _ _ hdlm (hρ j), e3, e4]
    ring

theorem logDifferentialPTorsion_of_shiftedCurveData (hDe : DerivationStatement) (hCd : CurveDerivationStatementB) (hJ6 : J6) (hJp : RationalSpanStatement) (hPv : PlaceDivisorSecondStatement) (hGv : GenericValuesStatement)
    (hL : ExistsClosedFieldGenericPoints) (hWB : PointFieldsLinearlyDisjoint) (hA : ExistsLatticeShiftedCurveData) (hE0 : ShiftedLiftedDependenceRelation) : T8a :=
  t8a_of hL hWB (existsMatrixDataAtGenericPoints_of_shiftedCurveData hDe hCd hJ6 hJp hPv hGv hA hE0)

end PadicSections.G.Mv
