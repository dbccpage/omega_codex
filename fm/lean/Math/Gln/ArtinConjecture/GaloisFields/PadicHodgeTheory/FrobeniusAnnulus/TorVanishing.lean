import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.Strictness
set_option autoImplicit false
open ArtinSoluble.P PadicHodge
open scoped TensorProduct
namespace ArtinGalois.TorVanishingStrictness

def TorVanishingRegularCokernel : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [CommRing Q] [Algebra (Polynomial ℤ_[p]) Q],
    Function.Injective (algebraMap (Polynomial ℤ_[p]) Q) →
    (∀ q : Q, (p : Q) * q ∈ Set.range (algebraMap (Polynomial ℤ_[p]) Q) →
      q ∈ Set.range (algebraMap (Polynomial ℤ_[p]) Q)) →
    (∀ q : Q, (∃ (a : Q) (r : Polynomial ℤ_[p]),
        algebraMap (Polynomial ℤ_[p]) Q Polynomial.X * q = (p : Q) * a + algebraMap _ Q r) →
      ∃ (a : Q) (r : Polynomial ℤ_[p]), q = (p : Q) * a + algebraMap _ Q r) →
    ∀ (M : Type) [AddCommGroup M] [Module (Polynomial ℤ_[p]) M] (k : ℕ),
      (∀ m : M, (p : Polynomial ℤ_[p]) ^ k • m = 0) → (∀ m : M, (Polynomial.X : Polynomial ℤ_[p]) ^ k • m = 0) →
      ∀ m : M, m ⊗ₜ[Polynomial ℤ_[p]] (1 : Q) = 0 → m = 0

def QFactsC : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 7 ≤ p →
    Function.Injective (algebraMap (Polynomial ℤ_[p]) (ArtinGalois.AinfAnnulus.Q p)) ∧ ∃ z : Fl p, ArtinGalois.FrobeniusAnnulusCircle.IsZeta z

def StrictJ : Prop := TorVanishingRegularCokernel → QFactsC → ArtinGalois.PadicHodgeTateDualityStatements.StrictC

end ArtinGalois.TorVanishingStrictness
