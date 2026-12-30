import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankTwoAutomorphismStatements

namespace PadicSections
namespace MagnusFiltration

def SurfaceSymbolAdditive : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ), 1 ≤ g →
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F),
    IsPresented p F x {surfaceWord g} →
  ∀ (ab : F → (SL g → ℤ_[p])), Continuous ab →
    (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) →
  ∀ (w : ℕ), 2 ≤ w →
  ∀ (A : Type) [Ring A] [Algebra (ZMod p) A] (ψ : FreeAlgebra (ZMod p) (SL g) →ₐ[ZMod p] A),
    IsUniversalSymplecticQuotient p g ψ →
    (∀ m, ∀ f ∈ SurfaceMagnusStep p g w x m, ∀ f' ∈ SurfaceMagnusStep p g w x m,
      SurfaceMagnusSymbol p g w x ψ m (f * f') = SurfaceMagnusSymbol p g w x ψ m f + SurfaceMagnusSymbol p g w x ψ m f')

def SurfaceSymbolKernel : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ), 1 ≤ g →
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F),
    IsPresented p F x {surfaceWord g} →
  ∀ (ab : F → (SL g → ℤ_[p])), Continuous ab →
    (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) →
  ∀ (w : ℕ), 2 ≤ w →
  ∀ (A : Type) [Ring A] [Algebra (ZMod p) A] (ψ : FreeAlgebra (ZMod p) (SL g) →ₐ[ZMod p] A),
    IsUniversalSymplecticQuotient p g ψ →
    (∀ m, ∀ f ∈ SurfaceMagnusStep p g w x m, SurfaceMagnusSymbol p g w x ψ m f = 0 ↔ f ∈ SurfaceMagnusStep p g w x (m + 1))

def SurfaceSymbolPow : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ), 1 ≤ g →
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F),
    IsPresented p F x {surfaceWord g} →
  ∀ (ab : F → (SL g → ℤ_[p])), Continuous ab →
    (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) →
  ∀ (w : ℕ), 2 ≤ w →
  ∀ (A : Type) [Ring A] [Algebra (ZMod p) A] (ψ : FreeAlgebra (ZMod p) (SL g) →ₐ[ZMod p] A),
    IsUniversalSymplecticQuotient p g ψ →
    (∀ m, ∀ f ∈ SurfaceMagnusStep p g w x m, SurfaceMagnusSymbol p g w x ψ (m + 1) (f ^ p) = SurfaceMagnusSymbol p g w x ψ m f)

def SurfaceSymbolShape : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ), 1 ≤ g →
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F),
    IsPresented p F x {surfaceWord g} →
  ∀ (ab : F → (SL g → ℤ_[p])), Continuous ab →
    (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) →
  ∀ (w : ℕ), 2 ≤ w →
  ∀ (A : Type) [Ring A] [Algebra (ZMod p) A] (ψ : FreeAlgebra (ZMod p) (SL g) →ₐ[ZMod p] A),
    IsUniversalSymplecticQuotient p g ψ →
    (∀ m, ∀ f ∈ SurfaceMagnusStep p g w x m, ∃ (v : SL g → ℤ_[p]) (c : ℕ → FreeAlgebra ℤ (SL g)),
      (w ≤ m → ab f = (p : ℤ_[p]) ^ (m - w) • v) ∧ (∀ n, SHomog n (c n) ∧ SAddSqR p g (c n)) ∧
      c 0 = 0 ∧ (w ≤ m → freeAlgebraReduction p (c 1) = letterCombination p v) ∧
      SurfaceMagnusSymbol p g w x ψ m f = ∑ n ∈ Finset.range (m / w + 1), ψ (freeAlgebraReduction p (c n)))

def SurfaceSymbolCommutator : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ), 1 ≤ g →
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F),
    IsPresented p F x {surfaceWord g} →
  ∀ (ab : F → (SL g → ℤ_[p])), Continuous ab →
    (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) →
  ∀ (w : ℕ), 2 ≤ w →
  ∀ (A : Type) [Ring A] [Algebra (ZMod p) A] (ψ : FreeAlgebra (ZMod p) (SL g) →ₐ[ZMod p] A),
    IsUniversalSymplecticQuotient p g ψ →
    (∀ m m', w ≤ m → w ≤ m' → ∀ f ∈ SurfaceMagnusStep p g w x m, ∀ f' ∈ SurfaceMagnusStep p g w x m',
      SurfaceMagnusSymbol p g w x ψ (m + m') (f * f' * f⁻¹ * f'⁻¹) =
        SurfaceMagnusSymbol p g w x ψ m f * SurfaceMagnusSymbol p g w x ψ m' f' - SurfaceMagnusSymbol p g w x ψ m' f' * SurfaceMagnusSymbol p g w x ψ m f)

def SurfaceSymbolLinearSurjective : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ), 1 ≤ g →
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F),
    IsPresented p F x {surfaceWord g} →
  ∀ (ab : F → (SL g → ℤ_[p])), Continuous ab →
    (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) →
  ∀ (w : ℕ), 2 ≤ w →
  ∀ (A : Type) [Ring A] [Algebra (ZMod p) A] (ψ : FreeAlgebra (ZMod p) (SL g) →ₐ[ZMod p] A),
    IsUniversalSymplecticQuotient p g ψ →
    (∀ v : SL g → ℤ_[p], ∃ f, SurfaceMagnusSymbol p g w x ψ w f = ψ (letterCombination p v))

theorem surfaceSymbolProperties_of_clauses (h1 : SurfaceSymbolAdditive) (h2 : SurfaceSymbolKernel) (h3 : SurfaceSymbolPow)
    (h4 : SurfaceSymbolShape) (h5 : SurfaceSymbolCommutator) (h6 : SurfaceSymbolLinearSurjective) : SurfaceSymbolProperties := by
  intro p _ hp g hg F _ _ x hx ab hab hab1 hab2 w hw A _ _ ψ hψ
  exact ⟨h1 p hp g hg F x hx ab hab hab1 hab2 w hw A ψ hψ, h2 p hp g hg F x hx ab hab hab1 hab2 w hw A ψ hψ,
    h3 p hp g hg F x hx ab hab hab1 hab2 w hw A ψ hψ, h4 p hp g hg F x hx ab hab hab1 hab2 w hw A ψ hψ,
    h5 p hp g hg F x hx ab hab hab1 hab2 w hw A ψ hψ, h6 p hp g hg F x hx ab hab hab1 hab2 w hw A ψ hψ⟩

end MagnusFiltration
end PadicSections
