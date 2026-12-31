import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ValuesLinear

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ExistsLiftedDependenceRelation : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g → ∀ a : T.M, T.Gen C.g (k0 K k Ω) a →
  ∀ (l : Ω →ₗ[↥(k0 K k Ω ⊔ T.fl (p • a))] ↥(k0 K k Ω ⊔ T.fl (p • a))) (N : ℕ) (Bt : Fin N → Fin p → T.M) (X₀ : T.M) (r : Fin N → Ω),
    T8d T p (k0 K k Ω) a Bt X₀ r → (∀ i, l (r i) = 0) →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω) (e : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)),
    C.IsJacobianData (k0 K k Ω) T Φ d e i →
  ∀ (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L → (k0 K k Ω ⊔ T.fl (p • a)) ≤ L → (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}) ≤ L →
    (∀ x ∈ L, IsAlgebraic ↥(k0 K k Ω ⊔ T.fl (p • a)) x) → ∀ P : Fin C.g → C.CurvePlace₂, C.IsIndependentGenericPoints L P → ∀ Δ : CoordinateDerivation₂ C,
    ∀ (η : Fin C.g → Ω) (h : Fin C.g → C.F) (γ ω₀ : C.F) (Y : C.Dv), γ ≠ 0 ∧ B.IsDivOf Ω C.F γ (p • (i a : C.Dv) - Y) ∧ Y ∈ RationallySpannedDivisors C (k0 K k Ω ⊔ T.fl (p • a)) ∧ γ ∈ C.FunctionSubfieldOver L ∧
        ω₀ ∈ C.FunctionSubfieldOver (k0 K k Ω ⊔ T.fl (p • a)) ∧ (∀ q, η q ∈ L) ∧ (∀ q, h q ∈ Δ.FormsWithBoundedPoles 0 ∧ h q ∈ C.FunctionSubfieldOver (k0 K k Ω)) ∧
        Δ.dl γ = ω₀ + ∑ q, η q • h q →
    ∀ (X : T.M) (i₀ : Fin N), (i X : C.Dv) = C.nInf (C.g : ℤ) - C.PlaceSumDivisor₂ P → T.ThetaTranslateProduct (Bt i₀) X ≠ 0 →
    ∀ j : Fin C.g, ∃ (σt : Fin N → C.F) (ρ : C.F),
      (∀ i', σt i' ∈ (P j).1 ∧ C.vl (P j) (σt i') = (fun i' => (T.ThetaTranslateProduct (Bt i') X / T.ThetaTranslateProduct (Bt i') X₀) / (T.ThetaTranslateProduct (Bt i₀) X / T.ThetaTranslateProduct (Bt i₀) X₀)) i') ∧
      (∀ i', Δ.dr (σt i') ∈ (P j).1 ∧ C.vl (P j) (Δ.dr (σt i')) ∈ ((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j, C.ptF (k0 K k Ω) (P j)).toSubfield) ∧
      (∀ c : Fin N → ↥(k0 K k Ω ⊔ T.fl (p • a)), ∑ i', (fun i' => (T.ThetaTranslateProduct (Bt i') X / T.ThetaTranslateProduct (Bt i') X₀) / (T.ThetaTranslateProduct (Bt i₀) X / T.ThetaTranslateProduct (Bt i₀) X₀)) i' * (c i' : Ω) = 0 → ∑ i', (c i' : Ω) • σt i' = 0) ∧
      Δ.dr (∑ i', r i' • σt i') = (Δ.dl γ + ρ) * ∑ i', r i' • σt i' ∧
      ρ ∈ (P j).1 ∧ C.vl (P j) ρ ∈ ((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j, C.ptF (k0 K k Ω) (P j)).toSubfield ∧ ω₀ ∈ (P j).1 ∧ C.vl (P j) ω₀ ∈ ((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j, C.ptF (k0 K k Ω) (P j)).toSubfield ∧
      ∀ q, h q ∈ (P j).1

theorem smul_mem_place_of_mem {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (V : C.CurvePlace₂)
    (c : Ω) {f : C.F} (hf : f ∈ V.1) : c • f ∈ V.1 := by
  rw [Algebra.smul_def]; exact mul_mem (V.2.1 c) hf

theorem existsDerivedRelationCoefficients_of_liftedRelation (hE0 : ExistsLiftedDependenceRelation) : ExistsDerivedRelationCoefficients := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd L hCl hL0 hL1 halg P hP Δ
    η h γ ω₀ Y hcv X i₀ hX hDn
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1.1
  have hdl : Δ.dl γ = ω₀ + ∑ q, η q • h q := hcv.2.2.2.2.2.2.2
  have H := hE0 p K k Ω hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd L hCl hL0 hL1 halg P hP Δ
    η h γ ω₀ Y hcv X i₀ hX hDn
  choose σt ρ hσt hdr hlin hrel hρ hρM hω hωM hh using H
  set s := (fun i' => (T.ThetaTranslateProduct (Bt i') X / T.ThetaTranslateProduct (Bt i') X₀) / (T.ThetaTranslateProduct (Bt i₀) X / T.ThetaTranslateProduct (Bt i₀) X₀)) with hs
  refine ⟨fun j i' => C.vl (P j) (Δ.dr (σt j i')), fun j => C.vl (P j) ω₀ + C.vl (P j) (ρ j),
    fun j i' => (hdr j i').2, fun j => ?_, ?_, ?_⟩
  · exact Subfield.add_mem _ (hωM j) (hρM j)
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
    have hυ : ∑ i', r i' • σt j i' ∈ (P j).1 := (P j).1.sum_mem fun i' _ => sm _ (hσt j i').1
    have hdlm : Δ.dl γ ∈ (P j).1 := by
      rw [hdl]; exact add_mem (hω j) ((P j).1.sum_mem fun q _ => sm _ (hh j q))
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
      rw [hdl, PlaceValueLinearity.value_add₂ C hF (P j) _ _ (hω j) ((P j).1.sum_mem fun q _ => sm _ (hh j q)),
        PlaceValueLinearity.value_sum₂ C hF (P j) _ _ (fun q _ => sm _ (hh j q))]
      congr 1
      exact Finset.sum_congr rfl fun q _ => PlaceValueLinearity.value_smul₂ C hF (P j) _ _ (hh j q)
    rw [← e2, e1, hrel j, PlaceValueLinearity.value_mul₃ C hF (P j) _ _ (add_mem hdlm (hρ j)) hυ,
      PlaceValueLinearity.value_add₂ C hF (P j) _ _ hdlm (hρ j), e3, e4]
    ring

end PadicSections.G.Mv
