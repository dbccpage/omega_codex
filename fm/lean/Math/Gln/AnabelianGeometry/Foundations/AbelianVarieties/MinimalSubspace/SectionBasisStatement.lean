import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.FromInterpolation

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaSectionForm

def ExistsSpanningSectionFamily : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (N : ℕ) (A₀ : T.M), 2 ≤ N → T.IsFixedOverSubfield (k0 K k Ω) A₀ →
  ∃ (d : ℕ) (φ : Fin d → T.M → Ω) (α : Fin d → T.M), d ≤ N ^ h ∧ (∀ j, T.IsFixedOverSubfield (k0 K k Ω) (α j)) ∧
    (Matrix.of fun i j => φ i (α j)).det ≠ 0 ∧ (∀ i j, φ i (α j) ∈ k0 K k Ω) ∧
    (∀ (L : IntermediateField K Ω) (a : T.M), IsAlgClosedFiniteTrdeg L → T.IsFixedOverSubfield L a → ∀ i, φ i a ∈ L) ∧
    ∀ L' : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L' → T.Sec L' N A₀ ⊆ Submodule.span Ω (Set.range φ)

def FinitelyManySectionFamilies : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  ∀ n : ℕ, 1 ≤ n → ∃ (N : ℕ) (A₀ : T.M) (r : ℕ) (G : Fin r → S.X → T.M → Ω), 2 ≤ N ∧ T.IsFixedOverSubfield (k0 K k Ω) A₀ ∧
    (∀ i x, ∃ L' : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L' ∧ G i x ∈ T.Sec L' N A₀) ∧
    (∀ i (β : T.M), T.IsFixedOverSubfield (k0 K k Ω) β → S.IsEquivariantFamily₃ (k0 K k Ω) (fun x => G i x β)) ∧
    ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω), S.IsGenericFamilyDatum h (k0 K k Ω) U n L Ψ →
      ∃ (a : T.M) (c : Fin r → Ω), (∀ i, c i ∈ L) ∧ T.IsFixedOverSubfield L a ∧ ∀ x, Ψ x = ∑ i, c i * G i x a

def FoB : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂), Gd p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
  ∃ c : ℕ, ∀ S : Sf T C₁ C₂, S.Δ₁ = Δ₁ → S.Δ₂ = Δ₂ → S.π₁ = π₁ → S.π₂ = π₂ → S.IsAdmissible₂ k p → 2 ≤ S.m →
    ∀ (a : T.M) (D : C₁.Dv × C₂.Dv), T.Gen h (k0 K k Ω) a → K2 T π₁ π₂ a D →
    ∃ (A₀ : T.M) (r : ℕ) (G : Fin r → S.X → T.M → Ω), r ≤ Module.finrank Ω (U a D) ∧ T.IsFixedOverSubfield (k0 K k Ω) A₀ ∧
      (∀ i x, ∃ L' : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L' ∧ G i x ∈ T.Sec L' (S.m ^ 2 + c + 2) A₀) ∧
      (∀ i (β : T.M), T.IsFixedOverSubfield (k0 K k Ω) β → S.IsEquivariantFamily₃ (k0 K k Ω) (fun x => G i x β)) ∧
      ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω), S.IsGenericFamilyDatum h (k0 K k Ω) U 1 L Ψ →
        ∃ (a' : T.M) (c' : Fin r → Ω), (∀ i, c' i ∈ L) ∧ T.IsFixedOverSubfield L a' ∧ ∀ x, Ψ x = ∑ i, c' i * G i x a'

theorem interpolation_exists_of_formula_of_basis (hF : FinitelyManySectionFamilies) (hB : ExistsSpanningSectionFamily) : SpanOfInterpolation.RpE := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ S U hS hG n hn
  obtain ⟨N, A₀, r, G, hN, hA, hsec, hEq, hrep⟩ := hF p K k Ω hp hU h T hT C₁ C₂ S U hS hG n hn
  obtain ⟨d, φ, α, -, hαk, hdet, hα, hval, hsp⟩ := hB p K k Ω hp hU h T hT N A₀ hN hA
  refine ⟨T.M, r, d, G, φ, α, hdet, hα, ?_, ?_, ?_⟩
  · intro i j
    exact hEq i (α j) (hαk j)
  · intro i x
    obtain ⟨L', hL', hmem⟩ := hsec i x
    exact hsp L' hL' hmem
  · intro L Ψ hΨ
    obtain ⟨a, c, hc, ha, hx⟩ := hrep L Ψ hΨ
    exact ⟨a, c, hc, hval L a hΨ.1 ha, hx⟩

theorem interpolation_bound_of_formula_of_basis (hF : FoB) (hB : ExistsSpanningSectionFamily) : SpanOfInterpolation.RpB := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ hM1 hM2 U hG
  obtain ⟨c, hc⟩ := hF p K k Ω hp hU h T hT C₁ C₂ h1 h2 Δ₁ Δ₂ π₁ π₂ hM1 hM2 U hG
  refine ⟨c + 2, fun S e1 e2 e3 e4 hS hm a D ha hK => ?_⟩
  obtain ⟨A₀, r, G, hr, hA, hsec, hEq, hrep⟩ := hc S e1 e2 e3 e4 hS hm a D ha hK
  obtain ⟨d, φ, α, hd, hαk, hdet, hα, hval, hsp⟩ :=
    hB p K k Ω hp hU h T hT (S.m ^ 2 + c + 2) A₀ (by omega) hA
  refine ⟨T.M, r, d, G, φ, α, hr, by simpa [add_assoc] using hd, hdet, hα,
    fun i j => hEq i (α j) (hαk j), fun i x => ?_, fun L Ψ hΨ => ?_⟩
  · obtain ⟨L', hL', hmem⟩ := hsec i x
    exact hsp L' hL' hmem
  · obtain ⟨a', c', hc', ha', hx⟩ := hrep L Ψ hΨ
    exact ⟨a', c', hc', hval L a' hΨ.1 ha', hx⟩

theorem minimalSubspace_of_formula_of_basis (hL2 : L2) (hF : FinitelyManySectionFamilies) (hB : ExistsSpanningSectionFamily) : N0a :=
  FamilyOfInterpolation.minimalSubspace_of_interpolation hL2 (interpolation_exists_of_formula_of_basis hF hB)

theorem tensorSubspaceSecondProperty_of_formula_of_basis (hF : FoB) (hB : ExistsSpanningSectionFamily) : TensorSubspaceSecondProperty :=
  FamilyOfInterpolation.tensorSubspaceSecondProperty_of_interpolation (interpolation_bound_of_formula_of_basis hF hB)

end ThetaSectionForm

end PadicSections.G.Mv
