import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankTwoFiltrationStatements

namespace PadicSections
namespace MagnusFiltration

open Matrix

def SurfaceSymbolProperties : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ), 1 ≤ g →
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F),
    IsPresented p F x {surfaceWord g} →
  ∀ (ab : F → (SL g → ℤ_[p])), Continuous ab →
    (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) →
  ∀ (w : ℕ), 2 ≤ w →
  ∀ (A : Type) [Ring A] [Algebra (ZMod p) A] (ψ : FreeAlgebra (ZMod p) (SL g) →ₐ[ZMod p] A),
    IsUniversalSymplecticQuotient p g ψ →
    (∀ m, ∀ f ∈ SurfaceMagnusStep p g w x m, ∀ f' ∈ SurfaceMagnusStep p g w x m,
      SurfaceMagnusSymbol p g w x ψ m (f * f') = SurfaceMagnusSymbol p g w x ψ m f + SurfaceMagnusSymbol p g w x ψ m f') ∧
    (∀ m, ∀ f ∈ SurfaceMagnusStep p g w x m, SurfaceMagnusSymbol p g w x ψ m f = 0 ↔ f ∈ SurfaceMagnusStep p g w x (m + 1)) ∧
    (∀ m, ∀ f ∈ SurfaceMagnusStep p g w x m, SurfaceMagnusSymbol p g w x ψ (m + 1) (f ^ p) = SurfaceMagnusSymbol p g w x ψ m f) ∧
    (∀ m, ∀ f ∈ SurfaceMagnusStep p g w x m, ∃ (v : SL g → ℤ_[p]) (c : ℕ → FreeAlgebra ℤ (SL g)),
      (w ≤ m → ab f = (p : ℤ_[p]) ^ (m - w) • v) ∧ (∀ n, SHomog n (c n) ∧ SAddSqR p g (c n)) ∧
      c 0 = 0 ∧ (w ≤ m → freeAlgebraReduction p (c 1) = letterCombination p v) ∧
      SurfaceMagnusSymbol p g w x ψ m f = ∑ n ∈ Finset.range (m / w + 1), ψ (freeAlgebraReduction p (c n))) ∧
    (∀ m m', w ≤ m → w ≤ m' → ∀ f ∈ SurfaceMagnusStep p g w x m, ∀ f' ∈ SurfaceMagnusStep p g w x m',
      SurfaceMagnusSymbol p g w x ψ (m + m') (f * f' * f⁻¹ * f'⁻¹) =
        SurfaceMagnusSymbol p g w x ψ m f * SurfaceMagnusSymbol p g w x ψ m' f' - SurfaceMagnusSymbol p g w x ψ m' f' * SurfaceMagnusSymbol p g w x ψ m f) ∧
    (∀ v : SL g → ℤ_[p], ∃ f, SurfaceMagnusSymbol p g w x ψ w f = ψ (letterCombination p v))

def AutLeadingDerivation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ), 1 ≤ g →
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F),
    IsPresented p F x {surfaceWord g} →
  ∀ (w : ℕ), 2 ≤ w →
  ∀ (A : Type) [Ring A] [Algebra (ZMod p) A] (ψ : FreeAlgebra (ZMod p) (SL g) →ₐ[ZMod p] A),
    IsUniversalSymplecticQuotient p g ψ →
    (∀ φ : MulAut F, Continuous φ → ∀ v, 1 ≤ v →
      (∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, f⁻¹ * φ f ∈ SurfaceMagnusStep p g w x (m + v)) →
      ∃ Δ : A →ₗ[ZMod p] A, (∀ a b, Δ (a * b) = Δ a * b + a * Δ b) ∧
        ∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m,
          SurfaceMagnusSymbol p g w x ψ (m + v) (f⁻¹ * φ f) = Δ (SurfaceMagnusSymbol p g w x ψ m f)) ∧
    (∀ φ : MulAut F, Continuous φ →
      (∀ m, w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, f⁻¹ * φ f ∈ SurfaceMagnusStep p g w x (m + 1)) →
      ∀ (n : ℕ) (f : F), f⁻¹ * (φ ^ p ^ n) f ∈ SurfaceMagnusStep p g w x (w + n + 1) ∧
        ∃ v : SL g → ℤ_[p], SurfaceMagnusSymbol p g w x ψ (w + n + 1) (f⁻¹ * (φ ^ p ^ n) f) = ψ (letterCombination p v))

end MagnusFiltration
end PadicSections
