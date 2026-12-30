import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.MonomialForm
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.DerivationInduction

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ExistsInvertibleMatrixRelationData : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g → ∀ a : T.M, T.Gen C.g (k0 K k Ω) a →
  ∀ (l : Ω →ₗ[↥(k0 K k Ω ⊔ T.fl (p • a))] ↥(k0 K k Ω ⊔ T.fl (p • a))) (N : ℕ) (B : Fin N → Fin p → T.M) (X₀ : T.M) (r : Fin N → Ω),
    T8d T p (k0 K k Ω) a B X₀ r → (∀ i, l (r i) = 0) →
    ∃ (M₀ L : Subfield Ω) (n : ℕ) (η : Fin n → Ω) (σ : Fin N → Ω) (H : Matrix (Fin n) (Fin n) Ω)
      (σ' : Fin n → Fin N → Ω) (β : Fin n → Ω),
      (∀ x ∈ (k0 K k Ω ⊔ T.fl (p • a)), x ∈ M₀ ∧ x ∈ L) ∧
      (∀ c ∈ (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}), c ∈ L) ∧
      (∀ (ι : Type) (v : ι → Ω), (∀ i, v i ∈ L) →
        LinearIndependent (k0 K k Ω ⊔ T.fl (p • a)).toSubfield v → LinearIndependent M₀ v) ∧
      (∀ j, η j ∈ L ∧ IsIntegral M₀ (η j)) ∧
      (∀ c ∈ (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}),
        c ∈ IntermediateField.adjoin M₀ (Set.range η)) ∧
      (∀ i, σ i ∈ M₀) ∧ ∑ i, σ i * r i ≠ 0 ∧
      (∀ k j, H k j ∈ M₀) ∧ H.det ≠ 0 ∧ (∀ j i, σ' j i ∈ M₀) ∧ (∀ j, β j ∈ M₀) ∧
      (∀ c : Fin N → ↥(k0 K k Ω ⊔ T.fl (p • a)), ∑ i, σ i * (c i : Ω) = 0 →
        ∀ j, ∑ i, σ' j i * (c i : Ω) = 0) ∧
      ∀ j, ∑ i, σ' j i * r i = (∑ k, η k * H k j + β j) * ∑ i, σ i * r i

theorem integralGeneratorWitness_of_invertibleMatrixRelationData (hWX : ExistsInvertibleMatrixRelationData) : IntegralGeneratorWitness := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hJ hOK a hG l N B X₀ r hd hl
  obtain ⟨M₀, L, n, η, σ, H, σ', β, hF, hL1, hLD, hη, hL1η, hσ, hυ, hH, hdet, hσ', hβ, hA, hB⟩ :=
    hWX p K k Ω hp hU C hC T hJ hOK a hG l N B X₀ r hd hl
  have hrL : ∀ i, r i ∈ L := fun i => hL1 _ (hd.2.2.1 i).2.2.2
  have hcl : Submonoid.closure (Set.range η) ≤ L.toSubmonoid := by
    rw [Submonoid.closure_le]
    rintro _ ⟨j, rfl⟩
    exact (hη j).1
  refine ⟨M₀, L, n, η, σ, hF, hL1, hLD, hη, hL1η, hσ, hυ, ?_⟩
  intro s hs
  induction hs using Submonoid.closure_induction_left with
  | one => simp [hl]
  | mul_left x hx y hy ih =>
      obtain ⟨k', rfl⟩ := hx
      have := derivation_induction_step_linear_extension _ M₀ L hF hLD l r η σ H σ' β hrL (fun k => (hη k).1) hσ hH hdet hσ' hβ
        hA hB y (hcl hy) ih k'
      simpa [mul_assoc] using this

theorem t8a_of_existsInvertibleMatrixRelationData (hWX : ExistsInvertibleMatrixRelationData) : T8a :=
  t8a_of_W3 (integralGeneratorWitness_of_invertibleMatrixRelationData hWX)

end PadicSections.G.Mv
