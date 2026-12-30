import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.ConvolutionOperators
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open ArtinGalois.BlockPermutationLemmas MvPolynomial
def IsBlockWeylInvariant {P : Type} {b : ℕ} {R : Type} [CommRing R] (y : MvPolynomial (P × Fin (2 * b + 1)) R) : Prop :=
  ∀ σ : P → Equiv.Perm (Fin (2 * b + 1)), (∀ w, σ w ∈ BlockPermutationGroup (2 * b + 1) (b + 1)) → rename (placewisePermutation σ) y = y
def LocPosEx : Prop := ∀ (B : Base) (D : Datum B) (n : ℕ) (w : AuxiliaryLevelPlace D n) (k : ℕ), k ≤ D.N → ∃ t, LocPos D w.1 k t
def HeckeFaithfulPolynomialAction : Prop := ForAllLevelComparisonData fun {B} D c _ n 𝔞 cc _ _ _ _ _ =>
  ∃ (ρ : (FiniteAdelicGL₁₁ D → Rb D c n 𝔞) → MvPolynomial (AuxiliaryLevelPlace D n × Fin (2 * B.b + 1)) (Rb D c n 𝔞) →
      MvPolynomial (AuxiliaryLevelPlace D n × Fin (2 * B.b + 1)) (Rb D c n 𝔞))
    (T : Finset (AuxiliaryLevelPlace D n → Equiv.Perm (Fin (2 * B.b + 1)))),
    (∀ σ : AuxiliaryLevelPlace D n → Equiv.Perm (Fin (2 * B.b + 1)), ∃ τ ∈ T, ∀ w, (τ w)⁻¹ * σ w ∈ BlockPermutationGroup (2 * B.b + 1) (B.b + 1)) ∧
    (∀ τ ∈ T, ∀ τ' ∈ T, (∀ w, (τ w)⁻¹ * τ' w ∈ BlockPermutationGroup (2 * B.b + 1) (B.b + 1)) → τ = τ') ∧
    (∀ f g, InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) f → InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) g → ∀ y, IsBlockWeylInvariant y →
      IsBlockWeylInvariant (ρ f y) ∧ ρ (f + g) y = ρ f y + ρ g y ∧ ρ (cosetConvolution₂ (LevelSubgroup D n cc) f g) y = ρ f (ρ g y)) ∧
    (∀ (z : ℤ) f, InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) f → ∀ y, IsBlockWeylInvariant y → ρ (z • f) y = z • ρ f y) ∧
    (∀ y, IsBlockWeylInvariant y → ρ (setIndicatorFun (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D))) y = y) ∧
    (∀ x y, IsBlockWeylInvariant y → ρ (heckeGeneratorIndicator D c n 𝔞 cc x) y = map (Int.castRingHom (Rb D c n 𝔞)) (heckeGeneratorPolynomial x) * y) ∧
    (∀ y, IsBlockWeylInvariant y → ρ (setIndicatorFun (LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D))) y = ∑ τ ∈ T, rename (placewisePermutation τ) y) ∧
    (∀ f, InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) f → (∀ y, IsBlockWeylInvariant y → ρ f y = 0) → f = 0)
def ConvolutionIdentityOfFaithful : Prop := LocPosEx → HeckeFaithfulPolynomialAction → ConvolutionIdentityAtQOne
def FaithfulActionOfLocalBijection : Prop := ArtinGalois.ParahoricJacquetModule.ParahoricHeckeRestrictionBijective → LocPosEx → HeckeFaithfulPolynomialAction
end ArtinGalois.Fam
