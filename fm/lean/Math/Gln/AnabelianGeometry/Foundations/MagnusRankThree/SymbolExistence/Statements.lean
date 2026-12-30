import Gln.AnabelianGeometry.Foundations.MagnusExpansion.RankThreeSymbolDigitStatements
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.SurfaceMagnusMap

namespace PadicSections
namespace MagnusRankThree

open PadicSections.MagnusFiltration

def StepAbelianizationDvd : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ),
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F),
    IsPresented p F x {surfaceWord g} →
  ∀ (ab : F → (SL g → ℤ_[p])), Continuous ab →
    (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) →
  ∀ (w m : ℕ), 1 ≤ w → w ≤ m → ∀ f ∈ SurfaceMagnusStep p g w x m, ∀ i,
    ∃ z : ℤ_[p], ab f i = (p : ℤ_[p]) ^ (m - w) * z

def StepSymbolCoeff : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ),
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : SL g → F),
    IsPresented p F x {surfaceWord g} →
  ∀ (ab : F → (SL g → ℤ_[p])), Continuous ab →
    (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) →
  ∀ (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])),
  ∀ (w r m : ℕ), r + 1 ≤ w → w ≤ m →
  ∀ (φ : F →* (SurfaceWordRing p g w (m + r))ˣ), SurfaceMagnusMaps.Good p g w x (m + r) φ →
  ∀ f : F, (∀ i, ∃ z : ℤ_[p], ab f i = (p : ℤ_[p]) ^ (m - w) * z) →
  ∀ s : IntWordComb (SL g),
    SurfaceWordRing.mk p g w (m + r) (s3back p (m + r) g κ (wordCombToFreeAlgebra s)) = ((φ f : (SurfaceWordRing p g w (m + r))ˣ) : SurfaceWordRing p g w (m + r)) - 1 →
  ∀ μ : Multiset (SL g), Multiset.card μ ≠ 1 →
    (p : ℤ) ^ (m + r - w * Multiset.card μ) ∣
      Finsupp.mapDomain (fun l : List (SL g) => (l : Multiset (SL g))) s μ

end MagnusRankThree
end PadicSections
