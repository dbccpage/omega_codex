import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.Objects
set_option autoImplicit false
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF
def TypeDimensionLowerBound : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ), 1 ≤ n → ∃ c : ℝ, 0 < c ∧ ∀ (e : ℕ) (ϖ : x.Kˣ)
  (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ) (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (L : Lam x n), 2 ≤ e → RamanujanSelberg.Unif x.v ϖ → ψ₀ ≠ 1 →
    Irreducible β.charpoly → L.Has e ϖ ψ₀ β → c * (x.q : ℝ) ^ (e * n * (n - 1) / 2 : ℝ) ≤ Module.finrank ℂ L.V
def TypeDimensionUpperBound : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ), 1 ≤ n → ∃ C : ℝ, 0 < C ∧ ∀ (e : ℕ) (ϖ : x.Kˣ)
  (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ) (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (L : Lam x n), 2 ≤ e → RamanujanSelberg.Unif x.v ϖ → ψ₀ ≠ 1 →
    Irreducible β.charpoly → L.Has e ϖ ψ₀ β → (Module.finrank ℂ L.V : ℝ) ≤ C * (x.q : ℝ) ^ (e * n * (n - 1) / 2 : ℝ)
def TypeDimensionLowerBoundClaim : Prop := TypeDimensionLowerBound
def TypeDimensionUpperBoundClaim : Prop := TypeDimensionUpperBound
def TypeDimensionOfBounds : Prop := TypeDimensionLowerBound → TypeDimensionUpperBound → CliffordInducingTypeDimensionBound
end ArtinGalois.EllipticWhittakerLocal
