import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.MatrixForm

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ExistsClosedFieldGenericPoints : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g → ∀ a : T.M, T.Gen C.g (k0 K k Ω) a →
  ∀ (l : Ω →ₗ[↥(k0 K k Ω ⊔ T.fl (p • a))] ↥(k0 K k Ω ⊔ T.fl (p • a))) (N : ℕ) (B : Fin N → Fin p → T.M) (X₀ : T.M) (r : Fin N → Ω),
    T8d T p (k0 K k Ω) a B X₀ r → (∀ i, l (r i) = 0) →
    ∃ (L : IntermediateField K Ω) (P : Fin C.g → C.CurvePlace₂), IsAlgClosedFiniteTrdeg L ∧ (k0 K k Ω ⊔ T.fl (p • a)) ≤ L ∧ (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}) ≤ L ∧
      (∀ x ∈ L, IsAlgebraic ↥(k0 K k Ω ⊔ T.fl (p • a)) x) ∧ C.IsIndependentGenericPoints L P

def PointFieldsLinearlyDisjoint : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g → ∀ a : T.M, T.Gen C.g (k0 K k Ω) a →
  ∀ (l : Ω →ₗ[↥(k0 K k Ω ⊔ T.fl (p • a))] ↥(k0 K k Ω ⊔ T.fl (p • a))) (N : ℕ) (B : Fin N → Fin p → T.M) (X₀ : T.M) (r : Fin N → Ω),
    T8d T p (k0 K k Ω) a B X₀ r → (∀ i, l (r i) = 0) →
  ∀ (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L → (k0 K k Ω ⊔ T.fl (p • a)) ≤ L → (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}) ≤ L →
    (∀ x ∈ L, IsAlgebraic ↥(k0 K k Ω ⊔ T.fl (p • a)) x) → ∀ P : Fin C.g → C.CurvePlace₂, C.IsIndependentGenericPoints L P →
    ∀ (ι : Type) (v : ι → Ω), (∀ i, v i ∈ L) →
      LinearIndependent (k0 K k Ω ⊔ T.fl (p • a)).toSubfield v → LinearIndependent ((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j, C.ptF (k0 K k Ω) (P j)).toSubfield v

def ExistsMatrixDataAtGenericPoints : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g → ∀ a : T.M, T.Gen C.g (k0 K k Ω) a →
  ∀ (l : Ω →ₗ[↥(k0 K k Ω ⊔ T.fl (p • a))] ↥(k0 K k Ω ⊔ T.fl (p • a))) (N : ℕ) (B : Fin N → Fin p → T.M) (X₀ : T.M) (r : Fin N → Ω),
    T8d T p (k0 K k Ω) a B X₀ r → (∀ i, l (r i) = 0) →
  ∀ (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L → (k0 K k Ω ⊔ T.fl (p • a)) ≤ L → (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}) ≤ L →
    (∀ x ∈ L, IsAlgebraic ↥(k0 K k Ω ⊔ T.fl (p • a)) x) → ∀ P : Fin C.g → C.CurvePlace₂, C.IsIndependentGenericPoints L P →
    ∃ (n : ℕ) (η : Fin n → Ω) (σ : Fin N → Ω) (H : Matrix (Fin n) (Fin n) Ω)
      (σ' : Fin n → Fin N → Ω) (β : Fin n → Ω),
      (∀ j, η j ∈ L ∧ IsIntegral ((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j, C.ptF (k0 K k Ω) (P j)).toSubfield (η j)) ∧
      (∀ c ∈ (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}), c ∈ IntermediateField.adjoin ((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j, C.ptF (k0 K k Ω) (P j)).toSubfield (Set.range η)) ∧
      (∀ i, σ i ∈ ((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j, C.ptF (k0 K k Ω) (P j)).toSubfield) ∧ ∑ i, σ i * r i ≠ 0 ∧
      (∀ q j, H q j ∈ ((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j, C.ptF (k0 K k Ω) (P j)).toSubfield) ∧ H.det ≠ 0 ∧ (∀ j i, σ' j i ∈ ((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j, C.ptF (k0 K k Ω) (P j)).toSubfield) ∧ (∀ j, β j ∈ ((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j, C.ptF (k0 K k Ω) (P j)).toSubfield) ∧
      (∀ c : Fin N → ↥(k0 K k Ω ⊔ T.fl (p • a)), ∑ i, σ i * (c i : Ω) = 0 → ∀ j, ∑ i, σ' j i * (c i : Ω) = 0) ∧
      ∀ j, ∑ i, σ' j i * r i = (∑ q, η q * H q j + β j) * ∑ i, σ i * r i

theorem existsInvertibleMatrixRelationData_of_parts (hL : ExistsClosedFieldGenericPoints) (hB : PointFieldsLinearlyDisjoint) (hN : ExistsMatrixDataAtGenericPoints) :
    ExistsInvertibleMatrixRelationData := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hJ hOK a hG l N B X₀ r hd hl
  obtain ⟨L, P, hCl, h0, h1, halg, hP⟩ := hL p K k Ω hp hU C hC T hJ hOK a hG l N B X₀ r hd hl
  obtain ⟨n, η, σ, H, σ', β, hη, hη1, hσ, hυ, hH, hdet, hσ', hβ, hA, hBB⟩ :=
    hN p K k Ω hp hU C hC T hJ hOK a hG l N B X₀ r hd hl L hCl h0 h1 halg P hP
  refine ⟨((k0 K k Ω ⊔ T.fl (p • a)) ⊔ ⨆ j, C.ptF (k0 K k Ω) (P j)).toSubfield, L.toSubfield, n, η, σ, H, σ', β, ?_, ?_,
    hB p K k Ω hp hU C hC T hJ hOK a hG l N B X₀ r hd hl L hCl h0 h1 halg P hP,
    hη, hη1, hσ, hυ, hH, hdet, hσ', hβ, hA, hBB⟩
  · intro x hx
    exact ⟨(le_sup_left : (k0 K k Ω ⊔ T.fl (p • a)) ≤ _) hx, h0 hx⟩
  · intro c hc
    exact h1 hc

theorem t8a_of (hL : ExistsClosedFieldGenericPoints) (hB : PointFieldsLinearlyDisjoint) (hN : ExistsMatrixDataAtGenericPoints) : T8a :=
  t8a_of_existsInvertibleMatrixRelationData (existsInvertibleMatrixRelationData_of_parts hL hB hN)

end PadicSections.G.Mv
