import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

open Classical

namespace PadicSections.G.Statements₃

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians

def I1 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (n : Type) [Fintype n] [DecidableEq n]
    (E : Subalgebra ℚ (Matrix n n F)) (W : Submodule F (n → F)) (𝒜 : Set (Matrix n n F)),
    FiniteDimensional ℚ E → IsSemisimpleRing E →
    𝒜 ⊆ (Submodule.span F (E : Set (Matrix n n F)) : Set (Matrix n n F)) →
    (⨆ a ∈ 𝒜, LinearMap.range a.mulVecLin) = W →
    ∃ e ∈ Submodule.span F (E : Set (Matrix n n F)), e * e = e ∧ LinearMap.range (Matrix.toLin' e) = W

def I2 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ (l : ℕ) [Fact l.Prime] (ζ : ℕ → Ω) (n : Type) [Fintype n] (ι₀ : (n → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T)
    (Ψ : Matrix n n ℤ_[l]), l ≠ p → ZarhinThetaJacobians.IsCompatibleRootsOfUnity₄ l ζ → ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l T ζ ι₀ Ψ →
  ∀ F₁ ≤ (k0 K k Ω), F₁.FG → ∀ W : Submodule ℚ_[l] (n → ℚ_[l]),
    (∀ (σ : Ω ≃ₐ[K] Ω) (g : Matrix n n ℚ_[l]), Fix F₁ σ → ZarhinThetaJacobians.GlS ι₀ σ g → W.map (Matrix.toLin' g) ≤ W) →
    ∃ 𝒜 ⊆ (Submodule.span ℚ_[l] (ZarhinThetaJacobians.MatricesOfMapsWithAdjoint k ι₀ ι₀) : Set (Matrix n n ℚ_[l])),
      (⨆ a ∈ 𝒜, LinearMap.range a.mulVecLin) = W

theorem endomorphismIdempotent_of_clauses (h1 : I1) (h2 : I2) (hSm : ZarhinThetaJacobians.AdjointMatrixSpanSemisimple) : EndomorphismIdempotentProperty := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hfg l _ ζ n _ ι₀ Ψ hl hζ hTl r E z hGc F₁ hF₁ hFG W hW
  obtain ⟨𝒜, h𝒜, hsup⟩ := h2 p K k Ω hp hU h T hT hfg l ζ n ι₀ Ψ hl hζ hTl F₁ hF₁ hFG W hW
  obtain ⟨A, hA, hfin, hss⟩ := hSm p K k Ω hp hU h T hT l ζ n ι₀ Ψ r E z hl hGc hTl
  have hspan : Submodule.span ℚ_[l] (A : Set (Matrix n n ℚ_[l])) = Submodule.span ℚ_[l] (ZarhinThetaJacobians.MatricesOfMapsWithAdjoint k ι₀ ι₀) := by
    rw [hA, Submodule.span_span_of_tower]
  obtain ⟨e, he, hee, hrange⟩ := h1 ℚ_[l] n A W 𝒜 hfin hss (by rw [hspan]; exact h𝒜) hsup
  exact ⟨e, hspan ▸ he, hee, hrange⟩

end PadicSections.G.Statements₃
