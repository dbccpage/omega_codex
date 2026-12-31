import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.Product

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def SpecialGeneratorInLevelSpan : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  T8 T p h (k0 K k Ω) → ∀ n : ℕ, 1 ≤ n → ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω),
    IsSpecialGenerator S p h (k0 K k Ω) U n L Ψ →
    Ψ ∈ Submodule.span L (S.NN h (k0 K k Ω) U (p * n) : Set (S.X → Ω))

def SpanElementSumOfPowers : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  T8 T p h (k0 K k Ω) → ∀ n : ℕ, 1 ≤ n → ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω),
    IsSpecialGenerator S p h (k0 K k Ω) U n L Ψ →
    Ψ ∈ Submodule.span L (S.NN h (k0 K k Ω) U (p * n) : Set (S.X → Ω)) →
    ∃ (r : ℕ) (β : Fin r → Ω) (γ : Fin r → S.X → Ω), (∀ j, β j ∈ L) ∧ LinearIndependent (k0 K k Ω) β ∧
      (∀ j, γ j ∈ S.NN h (k0 K k Ω) U (p * n)) ∧ ∀ x, Ψ x = ∑ j, β j ^ p * γ j x

def PowerSumCoeffsDescend : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  T8 T p h (k0 K k Ω) → ∀ n : ℕ, 1 ≤ n → ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω),
    IsSpecialGenerator S p h (k0 K k Ω) U n L Ψ →
    ∀ (r : ℕ) (β : Fin r → Ω) (γ : Fin r → S.X → Ω), (∀ j, β j ∈ L) → LinearIndependent (k0 K k Ω) β →
      (∀ j, γ j ∈ S.NN h (k0 K k Ω) U (p * n)) → (∀ x, Ψ x = ∑ j, β j ^ p * γ j x) →
      ∀ j, ∀ γ', S.C p (k0 K k Ω) (γ j) γ' → γ' ∈ S.NN h (k0 K k Ω) U n

theorem specialGeneratorInSpanDescending_of_parts (hP : PadicSections.G.PBasisExpansionStatement.P) (h0 : N0a) (hLv : SpecialGeneratorInLevelSpan) (hRg : SpanElementSumOfPowers)
    (hDn : PowerSumCoeffsDescend) : SpecialGeneratorInSpanDescending := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ S U hS hGd h8 n hn L Ψ hΨ
  have hspan := hLv p K k Ω hp hU h T hT C₁ C₂ S U hS hGd h8 n hn L Ψ hΨ
  obtain ⟨r, β, γ, hβL, hli, hγ, hΨe⟩ := hRg p K k Ω hp hU h T hT C₁ C₂ S U hS hGd h8 n hn L Ψ hΨ hspan
  have hD := hDn p K k Ω hp hU h T hT C₁ C₂ S U hS hGd h8 n hn L Ψ hΨ r β γ hβL hli hγ hΨe
  have hpn : 1 ≤ p * n := Nat.mul_pos hp.pos hn
  have hEx : ∀ j x, γ j x ∈ S.E (k0 K k Ω) x := fun j x =>
    ((h0 p K k Ω hp hU h T hT C₁ C₂ S U hS hGd (p * n) hpn).1.1 (γ j) (hγ j)).1 x
  have hmem : ∀ j, γ j ∈ MembersWithDescendingCoeffs S p h (k0 K k Ω) U n := by
    intro j
    refine ⟨hγ j, ?_, hD j⟩
    choose a ha hsum using fun x => hP p K k Ω hp hU h T hT C₁ C₂ S hS x (γ j x) (hEx j x)
    exact ⟨fun x => a x (p - 1) (p - 1), fun x => ⟨a x, ha x, hsum x, rfl⟩⟩
  have hfun : Ψ = ∑ j, (⟨β j ^ p, pow_mem (hβL j) p⟩ : L) • γ j := by
    funext x
    rw [hΨe x, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, intermediateField_smul_eq_mul]
  rw [hfun]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (hmem j))

end PadicSections.G.Mv
