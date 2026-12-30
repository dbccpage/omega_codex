import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.BoundedSpace

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace SpanningFamily

def BoundedSpaceFamily : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂), Gd p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
  ∀ n : ℕ, 1 ≤ n → ∃ c : ℕ, ∀ S : Sf T C₁ C₂, S.Δ₁ = Δ₁ → S.Δ₂ = Δ₂ → S.π₁ = π₁ → S.π₂ = π₂ →
    S.IsAdmissible₂ k p → ∀ (a : T.M) (D : C₁.Dv × C₂.Dv), T.Gen h (k0 K k Ω) a → K2 T π₁ π₂ a D →
      ∃ (r : ℕ) (γ : Fin r → S.X → Ω), r ≤ Module.finrank Ω (U a D) * (S.m ^ 2 + c) ^ h ∧
        (∀ i, S.IsEquivariantFamily₃ (k0 K k Ω) (γ i)) ∧
        ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω), S.IsGenericFamilyDatum h (k0 K k Ω) U n L Ψ →
          Ψ ∈ Submodule.span L (Set.range γ)

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω}

theorem le_E (S : Sf T C₁ C₂) (L0 : IntermediateField K Ω) (x : S.X) : L0 ≤ S.E L0 x := by
  refine le_trans ?_ (le_sup_left : S.E₀ L0 ≤ S.E L0 x)
  refine le_trans ?_ (le_sup_left : C₁.ptF L0 S.P₁ ≤ S.E₀ L0)
  intro a ha
  exact IntermediateField.subset_adjoin K _ (Or.inl ha)

theorem le_E₀ (S : Sf T C₁ C₂) (L0 : IntermediateField K Ω) : L0 ≤ S.E₀ L0 := by
  refine le_trans ?_ (le_sup_left : C₁.ptF L0 S.P₁ ≤ S.E₀ L0)
  intro a ha
  exact IntermediateField.subset_adjoin K _ (Or.inl ha)

theorem eq_span (S : Sf T C₁ C₂) (L0 : IntermediateField K Ω) {r : ℕ} (γ : Fin r → S.X → Ω)
    (hγ : ∀ i, S.IsEquivariantFamily₃ L0 (γ i)) : ∀ g ∈ Submodule.span L0 (Set.range γ), S.IsEquivariantFamily₃ L0 g := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem g hg => obtain ⟨i, rfl⟩ := hg; exact hγ i
  | zero => exact ⟨fun x => (S.E L0 x).zero_mem, fun σ x x' _ _ => by simp⟩
  | add f g _ _ hf hg =>
    refine ⟨fun x => (S.E L0 x).add_mem (hf.1 x) (hg.1 x), fun σ x x' hσ hx => ?_⟩
    simp only [Pi.add_apply, map_add]
    rw [hf.2 σ x x' hσ hx, hg.2 σ x x' hσ hx]
  | smul c f _ hf =>
    have hc : ∀ x, (c : Ω) ∈ S.E L0 x := fun x => le_E S L0 x c.2
    refine ⟨fun x => ?_, fun σ x x' hσ hx => ?_⟩
    · show (c : Ω) * f x ∈ S.E L0 x
      exact (S.E L0 x).mul_mem (hc x) (hf.1 x)
    · show (c : Ω) * f x' = σ ((c : Ω) * f x)
      rw [map_mul, hσ _ (le_E₀ S L0 c.2), hf.2 σ x x' hσ hx]

theorem definitionField_bound_of_boundedSpaceFamily (hF : BoundedSpaceFamily) : BoundedSubspaceExistence.Core := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ hM1 hM2 U hG n hn
  obtain ⟨c, hc⟩ := hF p K k Ω hp hU h T hT C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ hM1 hM2 U hG n hn
  refine ⟨c, fun S e1 e2 e3 e4 hS a D ha hK => ?_⟩
  obtain ⟨r, γ, hr, hγ, hsp⟩ := hc S e1 e2 e3 e4 hS a D ha hK
  let N : Submodule (k0 K k Ω) (S.X → Ω) := Submodule.span (k0 K k Ω) (Set.range γ)
  refine ⟨N, ⟨eq_span S _ γ hγ, fun L Ψ hΨ => ?_⟩, FiniteDimensional.span_of_finite _ (Set.finite_range _), ?_⟩
  · exact Submodule.span_mono (Submodule.subset_span (R := k0 K k Ω)) (hsp L Ψ hΨ)
  · exact (finrank_range_le_card γ).trans (by simpa using hr)

end SpanningFamily

end PadicSections.G.Mv
