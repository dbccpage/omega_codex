import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

open Classical

namespace PadicSections.G.Statements₂

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians Matrix

def FxC : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (l : ℕ) [Fact l.Prime] (ζ : ℕ → Ω) (n : Type) [Fintype n] (ι₀ : (n → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T)
    (Ψ : Matrix n n ℤ_[l]), l ≠ p → ZarhinThetaJacobians.IsCompatibleRootsOfUnity₄ l ζ → ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l T ζ ι₀ Ψ →
  ∀ (r : ℕ) (E : Fin r → IntermediateField k Ω) (z : Fin r → T.M), ZarhinThetaJacobians.PointsGenerateAfterReduction k T E z →
  ∀ e ∈ Submodule.span ℚ_[l] (ZarhinThetaJacobians.MatricesOfMapsWithAdjoint k ι₀ ι₀), ∃ F₃ : IntermediateField K Ω, F₃.FG ∧
    ∀ (σ : Ω ≃ₐ[K] Ω) (g : Matrix n n ℚ_[l]), Fix F₃ σ → ZarhinThetaJacobians.GlS ι₀ σ g → e * g = g * e

def FxG : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (l : ℕ) [Fact l.Prime] (n : Type) [Fintype n] (ι₀ : (n → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T)
    (σ : Ω ≃ₐ[K] Ω) (g : Matrix n n ℚ_[l]), ZarhinThetaJacobians.GlS ι₀ σ g → ∀ x, act T σ (ι₀ x) = ι₀ (g *ᵥ x)

def FxM : Prop :=
  EndomorphismIdempotentProperty → FxC → FxG → ZarhinThetaJacobians.AutomorphismMatrixIsSimilitude → JacobianGaloisAuxiliaryB → PadicSections.G.ThetaVarieties.Dv → JacobianGaloisAuxiliaryC

theorem galoisCommutant_of_clauses (hM : FxM) (hId0 : EndomorphismIdempotentProperty) (hC : FxC) (hG : FxG) (hGs : ZarhinThetaJacobians.AutomorphismMatrixIsSimilitude) (hTf : JacobianGaloisAuxiliaryB)
    (hDv : PadicSections.G.ThetaVarieties.Dv) : JacobianGaloisAuxiliaryC :=
  hM hId0 hC hG hGs hTf hDv

end PadicSections.G.Statements₂
