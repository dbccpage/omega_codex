import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.SurfaceProPGroup.DeviationSymbols

open Matrix

namespace PadicSections
namespace B

def ConjugationGeneratorCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (w r j : ℕ) (Λ : WeightedWordData p w) (F : Type) [Group F] [TopologicalSpace F]
    (Φ : WordSymbolFiltration Λ r F) (ι : Type) (κ : (ι → ℤ_[p]) ≃ₗ[ℤ_[p]] (Λ.E → ℤ_[p]))
    (ab : F → (ι → ℤ_[p])) (gen : Λ.E → F) (mulN : WordCombination₃ Λ.E →+ WordCombination₃ Λ.E →+ WordCombination₃ Λ.E)
    (der : Matrix Λ.E Λ.E ℤ → WordCombination₃ Λ.E →+ WordCombination₃ Λ.E),
    1 ≤ r → j ≤ r → r + j + 1 ≤ w → (∀ a, Λ.wt a = w) → (∀ m, IsClosed (Φ.S m : Set F)) →
    (∀ a b, ab (a * b) = ab a + ab b) →
    (∀ m m', w ≤ m → w ≤ m' → ⁅Φ.S m, Φ.S m'⁆ ≤ Φ.S (m + m')) →
    (∀ a, Φ.sg w (gen a) = Finsupp.single [a] 1) →
    (∀ m, w ≤ m → ∀ f ∈ Φ.S m, ∀ a, ∃ z : ℤ_[p],
      ((Φ.sg m f [a] : ℤ) : ℤ_[p]) - κ (ab f) a = (p : ℤ_[p]) ^ (m - w + r) * z) →
    (∀ m m', ∀ f ∈ Fil p Λ.wt m, ∀ f' ∈ Fil p Λ.wt m', mulN f f' ∈ Fil p Λ.wt (m + m')) →
    (∀ (k : Fin 3) a,
      mulN (Finsupp.single [Λ.x k] 1) (Finsupp.single [a] 1) = Finsupp.single [Λ.x k, a] 1 ∧
      mulN (Finsupp.single [a] 1) (Finsupp.single [Λ.x k] 1) = Finsupp.single [a, Λ.x k] 1) →
    (∀ m m', w ≤ m → w ≤ m' → ∀ f ∈ Φ.S m, ∀ f' ∈ Φ.S m',
      Φ.sg (m + m') (f * f' * f⁻¹ * f'⁻¹) -
        (mulN (Φ.sg m f) (Φ.sg m' f') - mulN (Φ.sg m' f') (Φ.sg m f)) ∈
        Fil p Λ.wt (m + m' + r)) →
    (∀ (c : ℤ) M f, der (c • M) f = c • der M f) →
    ∀ (φ : MulAut F) (t : F) (u₀ : Fin 3 → ℤ),
      κ (ab t) = (p : ℤ_[p]) ^ j • ∑ k, (u₀ k : ℤ_[p]) • (Pi.single (Λ.x k) (1 : ℤ_[p]) : Λ.E → ℤ_[p]) →
      (∀ f, (t * f * t⁻¹)⁻¹ * φ f ∈ closure (((⊤ : Subgroup F).lowerCentralSeries 2) : Set F)) →
      DeviationSymbols.HasLeadingPart Φ gen der (w + j) j φ u₀ 0

end B
end PadicSections
