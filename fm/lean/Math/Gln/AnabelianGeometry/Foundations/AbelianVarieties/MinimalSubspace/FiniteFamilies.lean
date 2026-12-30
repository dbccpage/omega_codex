import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.BoundedSpaceFromFamily

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace SpanningFamilyExistsBound

def FmE : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  ∀ n : ℕ, 1 ≤ n → ∃ (r : ℕ) (γ : Fin r → S.X → Ω), (∀ i, S.IsEquivariantFamily₃ (k0 K k Ω) (γ i)) ∧
    ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω), S.IsGenericFamilyDatum h (k0 K k Ω) U n L Ψ →
      Ψ ∈ Submodule.span L (Set.range γ)

def FmB : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂), Gd p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
  ∃ c : ℕ, ∀ S : Sf T C₁ C₂, S.Δ₁ = Δ₁ → S.Δ₂ = Δ₂ → S.π₁ = π₁ → S.π₂ = π₂ → S.IsAdmissible₂ k p → 2 ≤ S.m →
    ∀ (a : T.M) (D : C₁.Dv × C₂.Dv), T.Gen h (k0 K k Ω) a → K2 T π₁ π₂ a D →
      ∃ (r : ℕ) (γ : Fin r → S.X → Ω), r ≤ Module.finrank Ω (U a D) * (S.m ^ 2 + c) ^ h ∧
        (∀ i, S.IsEquivariantFamily₃ (k0 K k Ω) (γ i)) ∧
        ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω), S.IsGenericFamilyDatum h (k0 K k Ω) U 1 L Ψ →
          Ψ ∈ Submodule.span L (Set.range γ)

theorem span_range_finite_and_finrank_le {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω}
    (S : Sf T C₁ C₂) (h : ℕ) (L0 : IntermediateField K Ω)
    (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)) (n : ℕ) {r : ℕ} (γ : Fin r → S.X → Ω)
    (hγ : ∀ i, S.IsEquivariantFamily₃ L0 (γ i))
    (hsp : ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω), S.IsGenericFamilyDatum h L0 U n L Ψ →
      Ψ ∈ Submodule.span L (Set.range γ)) :
    S.IsAdmissibleFunctionSubspace h L0 U n (Submodule.span L0 (Set.range γ)) ∧
      Module.Finite L0 (Submodule.span L0 (Set.range γ)) ∧
      Module.finrank L0 (Submodule.span L0 (Set.range γ)) ≤ r := by
  refine ⟨⟨SpanningFamily.eq_span S L0 γ hγ, fun L Ψ hΨ => ?_⟩,
    FiniteDimensional.span_of_finite _ (Set.finite_range _), ?_⟩
  · exact Submodule.span_mono (Submodule.subset_span (R := L0)) (hsp L Ψ hΨ)
  · exact (finrank_range_le_card γ).trans (by simp)

theorem existence_of_spanningFamily (hF : FmE) : MinimalSubspaceStatements.AdmissibleSubspaceExists := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ S U hS hG n hn
  obtain ⟨r, γ, hγ, hsp⟩ := hF p K k Ω hp hU h T hT C₁ C₂ S U hS hG n hn
  obtain ⟨h1, h2, -⟩ := span_range_finite_and_finrank_le S h _ U n γ hγ hsp
  exact ⟨_, h1, h2⟩

theorem bounded_of_spanningFamily (hF : FmB) : BoundedSpace₂.Bd := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ hM1 hM2 U hG
  obtain ⟨c, hc⟩ := hF p K k Ω hp hU h T hT C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ hM1 hM2 U hG
  refine ⟨c, fun S e1 e2 e3 e4 hS hm a D ha hK => ?_⟩
  obtain ⟨r, γ, hr, hγ, hsp⟩ := hc S e1 e2 e3 e4 hS hm a D ha hK
  obtain ⟨g1, g2, g3⟩ := span_range_finite_and_finrank_le S h _ U 1 γ hγ hsp
  exact ⟨_, g1, g2, g3.trans hr⟩

end SpanningFamilyExistsBound

end PadicSections.G.Mv
