import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.CoefficientImage

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section B

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem exists_cartier_preimage_of_span {p h : ℕ} {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂) (L0 : IntermediateField K Ω)
    (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)) (n : ℕ) (hp : p.Prime) [CharP Ω p]
    (hk : ∀ c ∈ L0, ∀ x, c ∈ S.E L0 x)
    (hHd : S.IsAdmissibleFunctionSubspace h L0 U n (S.NN h L0 U n))
    (hgen : ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω), S.IsGenericFamilyDatum h L0 U n L Ψ →
      Ψ ∈ Submodule.span L {γ' | γ' ∈ S.NN h L0 U n ∧ ∃ γ ∈ S.NN h L0 U (p * n), S.C p L0 γ γ'}) :
    ∀ γ' ∈ S.NN h L0 U n, ∃ γ ∈ S.NN h L0 U (p * n), S.C p L0 γ γ' := by
  intro γ' hγ'
  have hle : S.NN h L0 U n ≤ S.NN h L0 U n ⊓ CartierCoeffImage p S L0 (S.NN h L0 U (p * n)) hp hk :=
    sInf_le ⟨fun γ hγ => hHd.1 γ (Submodule.mem_inf.1 hγ).1, fun L Ψ hΨ => hgen L Ψ hΨ⟩
  exact (Submodule.mem_inf.1 (hle hγ')).2

theorem baseConstant_mem_pointField {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω} (S : Sf T C₁ C₂) :
    ∀ c ∈ k0 K k Ω, ∀ x, c ∈ S.E (k0 K k Ω) x := by
  intro c hc x
  have h1 : c ∈ C₁.ptF (k0 K k Ω) S.P₁ := IntermediateField.subset_adjoin K _ (Or.inl hc)
  exact (le_sup_left : S.E₀ (k0 K k Ω) ≤ S.E₀ (k0 K k Ω) ⊔ T.fl (S.rep x))
    ((le_sup_left : C₁.ptF (k0 K k Ω) S.P₁ ≤ C₁.ptF (k0 K k Ω) S.P₁ ⊔ C₂.ptF (k0 K k Ω) S.P₂) h1)

end B

def GeneratorsSpannedByLiftable : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  T8 T p h (k0 K k Ω) → ∀ n : ℕ, 1 ≤ n → ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω),
    S.IsGenericFamilyDatum h (k0 K k Ω) U n L Ψ →
    Ψ ∈ Submodule.span L {γ' | γ' ∈ S.NN h (k0 K k Ω) U n ∧
      ∃ γ ∈ S.NN h (k0 K k Ω) U (p * n), S.C p (k0 K k Ω) γ γ'}

def CartierCoeffsDescendLevel : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  T8 T p h (k0 K k Ω) → ∀ n : ℕ, 1 ≤ n → ∀ γ ∈ S.NN h (k0 K k Ω) U (p * n), ∀ γ' : S.X → Ω,
    S.C p (k0 K k Ω) γ γ' → γ' ∈ S.NN h (k0 K k Ω) U n

theorem sb_of_cartierCoeffsDescendLevel (h0 : N0a) (hU : GeneratorsSpannedByLiftable) (hD : CartierCoeffsDescendLevel) : TensorSubspaceFourthProperty := by
  intro p K k Ω _ _ _ _ _ _ _ hp hum h T hT C₁ C₂ S U hS hG h8 n hn
  have : CharP K p := hum.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  refine ⟨fun γ hγ γ' hc => hD p K k Ω hp hum h T hT C₁ C₂ S U hS hG h8 n hn γ hγ γ' hc, ?_⟩
  exact exists_cartier_preimage_of_span S (k0 K k Ω) U n hp (baseConstant_mem_pointField S)
    (h0 p K k Ω hp hum h T hT C₁ C₂ S U hS hG n hn).1
    (fun L Ψ hΨ => hU p K k Ω hp hum h T hT C₁ C₂ S U hS hG h8 n hn L Ψ hΨ)

end PadicSections.G.Mv
