import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ExistsLatticeShiftFunctionWithDivisor : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g → ∀ a : T.M, T.Gen C.g (k0 K k Ω) a →
  ∀ (l : Ω →ₗ[↥(k0 K k Ω ⊔ T.fl (p • a))] ↥(k0 K k Ω ⊔ T.fl (p • a))) (N : ℕ) (Bt : Fin N → Fin p → T.M) (X₀ : T.M) (r : Fin N → Ω),
    T8d T p (k0 K k Ω) a Bt X₀ r → (∀ i, l (r i) = 0) →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω) (e : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)),
    C.IsJacobianData (k0 K k Ω) T Φ d e i →
  ∀ (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L → (k0 K k Ω ⊔ T.fl (p • a)) ≤ L → (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}) ≤ L →
    (∀ x ∈ L, IsAlgebraic ↥(k0 K k Ω ⊔ T.fl (p • a)) x) → ∀ P : Fin C.g → C.CurvePlace₂, C.IsIndependentGenericPoints L P → ∀ Δ : CoordinateDerivation₂ C,
    ∃ (ao : T.M) (γ : C.F) (Y : C.Dv), ao - a ∈ T.Λ ∧ γ ≠ 0 ∧ B.IsDivOf Ω C.F γ (p • (i ao : C.Dv) - Y) ∧ Y ∈ RationallySpannedDivisors C (k0 K k Ω ⊔ T.fl (p • a)) ∧ γ ∈ C.FunctionSubfieldOver L

def DlogExpansionInRegularForms : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g → ∀ a : T.M, T.Gen C.g (k0 K k Ω) a →
  ∀ (l : Ω →ₗ[↥(k0 K k Ω ⊔ T.fl (p • a))] ↥(k0 K k Ω ⊔ T.fl (p • a))) (N : ℕ) (Bt : Fin N → Fin p → T.M) (X₀ : T.M) (r : Fin N → Ω),
    T8d T p (k0 K k Ω) a Bt X₀ r → (∀ i, l (r i) = 0) →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω) (e : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)),
    C.IsJacobianData (k0 K k Ω) T Φ d e i →
  ∀ (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L → (k0 K k Ω ⊔ T.fl (p • a)) ≤ L → (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}) ≤ L →
    (∀ x ∈ L, IsAlgebraic ↥(k0 K k Ω ⊔ T.fl (p • a)) x) → ∀ P : Fin C.g → C.CurvePlace₂, C.IsIndependentGenericPoints L P → ∀ Δ : CoordinateDerivation₂ C,
    ∀ (ao : T.M) (γ : C.F) (Y : C.Dv), ao - a ∈ T.Λ ∧ γ ≠ 0 ∧ B.IsDivOf Ω C.F γ (p • (i ao : C.Dv) - Y) ∧ Y ∈ RationallySpannedDivisors C (k0 K k Ω ⊔ T.fl (p • a)) ∧ γ ∈ C.FunctionSubfieldOver L →
    ∃ (η : Fin C.g → Ω) (h : Fin C.g → C.F) (ω₀ : C.F),
      ω₀ ∈ C.FunctionSubfieldOver (k0 K k Ω ⊔ T.fl (p • a)) ∧ (∀ q, η q ∈ L) ∧ (∀ q, h q ∈ Δ.FormsWithBoundedPoles 0 ∧ h q ∈ C.FunctionSubfieldOver (k0 K k Ω)) ∧
      Δ.dl γ = ω₀ + ∑ q, η q • h q ∧ LinearIndependent Ω h

theorem exists_latticeShiftedCurveData_of_dlog_expansion (hG' : ExistsLatticeShiftFunctionWithDivisor) (hO : DlogExpansionInRegularForms) : ExistsLatticeShiftedCurveData := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd L hCl hL0 hL1 halg P hP Δ
  obtain ⟨ao, γ, Y, hao, hγ, hdiv, hY, hγL⟩ :=
    hG' p K k Ω hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd L hCl hL0 hL1 halg P hP Δ
  obtain ⟨η, h, ω₀, hω, hηL, hh, hdl, hli⟩ :=
    hO p K k Ω hp hU C hC T hJ hOK a hG l N Bt X₀ r hd hl Φ d e i hJd L hCl hL0 hL1 halg P hP Δ
      ao γ Y ⟨hao, hγ, hdiv, hY, hγL⟩
  exact ⟨ao, η, h, γ, ω₀, Y, hao, hγ, hdiv, hY, hγL, hω, hηL, hh, hdl, hli⟩

end PadicSections.G.Mv
