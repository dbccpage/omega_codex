import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part12

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def DescentFromDiagonalOrder : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (x₀ : T.M) (s₀ s₁ : Sp Ω) (N : Submodule (k0 K k Ω) Ω), x₀ ∈ T.TorsionPreimageSubgroup S.m →
    S.SpecializesIntoBaseField (k0 K k Ω) x s₀ → (∀ s : Sp Ω, S.SpecializationExtends (k0 K k Ω) x s s₀ ↔ ∃ V : C.CurvePlace₂, S.SpecializesToDiagonalPoint (k0 K k Ω) x s V x₀) →
    S.Dvx (k0 K k Ω) x s₁ x₀ → S.IsStableNonzeroSubmodule p (k0 K k Ω) x N → ∀ n₀ : ℕ,
    (∀ φ ∈ S.om (k0 K k Ω) x, φ / S.δ S.Δ₁.t₀ ^ n₀ ∈ s₁.w → S.MemLocalizedSubmodule (k0 K k Ω) x s₀ N φ) →
    ∀ φ ∈ S.om (k0 K k Ω) x, S.MemLocalizedSubmodule (k0 K k Ω) x s₀ N φ

theorem fq_of_find_of_eq_neg₂ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (T : ThetaVarietyData K Ω)
    (π₁ π₂ : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (hπ : π₂ = -π₁) (hF : Find C T π₁ π₂) : HasFiniteSumFibresAwayFromZero C C T π₁ π₂ := by
  intro y
  by_cases hy : y = 0
  · exact Or.inr hy
  · refine Or.inl ((hF 1 one_ne_zero y).subset ?_)
    rintro ⟨V₁, V₂⟩ hV
    simp only [Set.mem_ofPred_eq] at hV ⊢
    refine ⟨?_, by rw [one_smul]; exact hV⟩
    rintro rfl
    apply hy
    rw [← hV, hπ, Pi.neg_apply, add_neg_cancel]

theorem diagonalDescent_glue (hG0 : G0) (hC2p : C2p) (hD0a : D0a) (hD0b : D0b) (hD3 : D3)
    (hDs : DescentFromDiagonalOrder) : Scd := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hJ C hC hNH S N hΔ hπ hS hOn hFd hMd γ hEq hRg
  have hFq := fq_of_find_of_eq_neg₂ C T S.π₁ S.π₂ hπ hFd
  refine hG0 p K k Ω hp hU h T hT C C S hS hFq hOn ?_ N hMd γ hEq hRg
  intro x N' s₀ φ hMd1 hPn hφ
  rcases hD0b p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS hOn hFd x s₀ hPn with hfin | ⟨x₀, hx₀, hiff⟩
  · exact hC2p p K k Ω hp hU h T hT C C S hS hFq hOn x N' s₀ φ hMd1 hPn hfin hφ
  · have hAb : S.SpecializationExtends (k0 K k Ω) x s₀ s₀ := ⟨hPn.1, fun _ _ _ hc => hc⟩
    obtain ⟨V, hAt⟩ := (hiff s₀).1 hAb
    obtain ⟨s₁, hDv⟩ := ((hD0a p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS hOn hFd x x₀ hx₀).1 s₀ V hAt).1
    obtain ⟨n₀, hn⟩ := hD3 p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS hOn hFd x x₀ s₀ s₁ N' hx₀ hPn hiff hDv hMd1
    exact hDs p K k Ω hp hU h T hT hJ C hC hNH S hΔ hπ hS hOn hFd x x₀ s₀ s₁ N' hx₀ hPn hiff hDv hMd1 n₀ hn φ hφ

end PadicSections.G.Mv
