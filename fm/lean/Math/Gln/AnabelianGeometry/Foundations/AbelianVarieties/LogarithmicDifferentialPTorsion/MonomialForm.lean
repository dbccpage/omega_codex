import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.LinearlyDisjointForm

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def IntegralGeneratorWitness : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g → ∀ a : T.M, T.Gen C.g (k0 K k Ω) a →
  ∀ (l : Ω →ₗ[↥(k0 K k Ω ⊔ T.fl (p • a))] ↥(k0 K k Ω ⊔ T.fl (p • a))) (N : ℕ) (B : Fin N → Fin p → T.M) (X₀ : T.M) (r : Fin N → Ω),
    T8d T p (k0 K k Ω) a B X₀ r → (∀ i, l (r i) = 0) →
    ∃ (M₀ L : Subfield Ω) (n : ℕ) (η : Fin n → Ω) (σ : Fin N → Ω),
      (∀ x ∈ (k0 K k Ω ⊔ T.fl (p • a)), x ∈ M₀ ∧ x ∈ L) ∧
      (∀ c ∈ (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}), c ∈ L) ∧
      (∀ (ι : Type) (v : ι → Ω), (∀ i, v i ∈ L) →
        LinearIndependent (k0 K k Ω ⊔ T.fl (p • a)).toSubfield v → LinearIndependent M₀ v) ∧
      (∀ j, η j ∈ L ∧ IsIntegral M₀ (η j)) ∧
      (∀ c ∈ (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}),
        c ∈ IntermediateField.adjoin M₀ (Set.range η)) ∧
      (∀ i, σ i ∈ M₀) ∧ ∑ i, σ i * r i ≠ 0 ∧
      ∀ s ∈ Submonoid.closure (Set.range η), ∑ i, σ i * (l (s * r i) : Ω) = 0

theorem W2_of_W3 (hW3 : IntegralGeneratorWitness) : LinearDisjointWitness := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hJ hOK a hG l N B X₀ r hd hl
  obtain ⟨M₀, L, n, η, σ, hF, hL1, hLD, hη, hL1η, hσ, hυ, hvan⟩ :=
    hW3 p K k Ω hp hU C hC T hJ hOK a hG l N B X₀ r hd hl
  have hr1 : ∀ i, r i ∈ (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}) :=
    fun i => (hd.2.2.1 i).2.2.2
  have hrL : ∀ i, r i ∈ L := fun i => hL1 _ (hr1 i)
  have hsL : ∀ s ∈ Submonoid.closure (Set.range η), s ∈ L := by
    intro s hs
    have : Submonoid.closure (Set.range η) ≤ L.toSubmonoid := by
      rw [Submonoid.closure_le]
      rintro _ ⟨j, rfl⟩
      exact (hη j).1
    exact this hs
  refine ⟨M₀, L, ∑ i, σ i * r i, Submonoid.closure (Set.range η), hF, hL1, hLD, hυ, ?_, ?_⟩
  · intro s hs
    refine ⟨N, σ, fun i => s * r i, fun j => ⟨hσ j, L.mul_mem (hsL s hs) (hrL j)⟩, ?_, hvan s hs⟩
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro c hc
    let E := IntermediateField.adjoin M₀ (Set.range η)
    have hυE : ∑ i, σ i * r i ∈ E := by
      refine E.sum_mem fun i _ => E.mul_mem ?_ (hL1η _ (hr1 i))
      exact E.algebraMap_mem (⟨σ i, hσ i⟩ : M₀)
    have hcE : c / ∑ i, σ i * r i ∈ E := E.div_mem (hL1η c hc) hυE
    have hE : E.toSubalgebra = Algebra.adjoin M₀ (Set.range η) := by
      apply IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      rintro _ ⟨j, rfl⟩
      exact (hη j).2.isAlgebraic
    have h2 : c / ∑ i, σ i * r i ∈ Algebra.adjoin M₀ (Set.range η) := by
      rw [← hE]; exact hcE
    have h3 := Algebra.adjoin_eq_span M₀ (Set.range η)
    have : c / ∑ i, σ i * r i ∈ Subalgebra.toSubmodule (Algebra.adjoin M₀ (Set.range η)) := h2
    rw [h3] at this
    exact this

theorem t8a_of_W3 (hW3 : IntegralGeneratorWitness) : T8a :=
  t8a_of_W2 (W2_of_W3 hW3)

end PadicSections.G.Mv
