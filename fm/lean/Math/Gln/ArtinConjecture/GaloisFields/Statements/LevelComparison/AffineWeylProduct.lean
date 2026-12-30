import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.InvariantPolynomials
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open ArtinGalois.BlockPermutationLemmas MvPolynomial
section mw
variable {P : Type} {b : ℕ}
abbrev MWt (P : Type) (b : ℕ) : Type := P → (Fin (2 * b + 1) → ℤ) × Equiv.Perm (Fin (2 * b + 1))
def affineWeylMul (x y : MWt P b) : MWt P b := fun w => ((x w).1 + fun a => (y w).1 ((x w).2⁻¹ a), (x w).2 * (y w).2)
def affineWeylInv (x : MWt P b) : MWt P b := fun w => (fun a => -(x w).1 ((x w).2 a), (x w).2⁻¹)
def affineWeylElementOf (e : P → Fin (2 * b + 1) → ℤ) (σ : P → Equiv.Perm (Fin (2 * b + 1))) : MWt P b := fun w => (e w, σ w)
def affineWeylConvolution {R : Type} [CommRing R] (T : Finset (P → Equiv.Perm (Fin (2 * b + 1)))) (φ ψ : MWt P b → R)
    (x : MWt P b) : R :=
  ∑ᶠ e : P → Fin (2 * b + 1) → ℤ, ∑ τ ∈ T, φ (affineWeylElementOf e τ) * ψ (affineWeylMul (affineWeylInv (affineWeylElementOf e τ)) x)
def affineWeylMonomial {R : Type} [CommRing R] (e : P → Fin (2 * b + 1) → ℤ) : MvPolynomial (P × Fin (2 * b + 1)) R :=
  ∏ᶠ v : P × Fin (2 * b + 1), X v ^ (e v.1 v.2).toNat
def affineWeylPolynomialAction {R : Type} [CommRing R] (T : Finset (P → Equiv.Perm (Fin (2 * b + 1)))) (φ : MWt P b → R)
    (y : MvPolynomial (P × Fin (2 * b + 1)) R) : MvPolynomial (P × Fin (2 * b + 1)) R :=
  ∑ᶠ e : P → Fin (2 * b + 1) → ℤ, ∑ τ ∈ T, φ (affineWeylElementOf e τ) • (affineWeylMonomial e * rename (placewisePermutation τ) y)
def InLeviWeylGroup (x : MWt P b) : Prop := ∀ w, (x w).1 = 0 ∧ (x w).2 ∈ BlockPermutationGroup (2 * b + 1) (b + 1)
def leviWeylIndicator {R : Type} [CommRing R] (x : MWt P b) : R := if InLeviWeylGroup x then 1 else 0
def finiteWeylIndicator {R : Type} [CommRing R] (x : MWt P b) : R := if ∀ w, (x w).1 = 0 then 1 else 0
def minusculeCocharacterAt (w0 : P) (k : ℕ) : MWt P b := fun w => (fun a => if w = w0 ∧ a.val < k then 1 else 0, 1)
def minusculeDoubleCosetIndicator {R : Type} [CommRing R] (w0 : P) (k : ℕ) (x : MWt P b) : R :=
  if ∃ u u', InLeviWeylGroup u ∧ InLeviWeylGroup u' ∧ x = affineWeylMul (affineWeylMul u (minusculeCocharacterAt w0 k)) u' then 1 else 0
def affineWeylGeneratorFunction {R : Type} [CommRing R] : BlockGeneratorIndex P b → MWt P b → R
  | (w, Sum.inl j) => minusculeDoubleCosetIndicator w (j.val + 1)
  | (w, Sum.inr j) => minusculeDoubleCosetIndicator w (b + 1 + (j.val + 1))
def biInvariantFiniteNonneg {R : Type} [CommRing R] (φ : MWt P b → R) : Prop :=
  (∀ x u u', InLeviWeylGroup u → InLeviWeylGroup u' → φ (affineWeylMul (affineWeylMul u x) u') = φ x) ∧
  Set.Finite {e : P → Fin (2 * b + 1) → ℤ | ∃ σ, φ (affineWeylElementOf e σ) ≠ 0} ∧
  ∀ x, φ x ≠ 0 → ∀ w a, 0 ≤ (x w).1 a
end mw

def AffineWeylFaithfulAction : Prop := ∀ (P : Type) [Finite P] (b : ℕ) (R : Type) [CommRing R],
  ∃ T : Finset (P → Equiv.Perm (Fin (2 * b + 1))),
    (∀ σ : P → Equiv.Perm (Fin (2 * b + 1)), ∃ τ ∈ T, ∀ w, (τ w)⁻¹ * σ w ∈ BlockPermutationGroup (2 * b + 1) (b + 1)) ∧
    (∀ τ ∈ T, ∀ τ' ∈ T, (∀ w, (τ w)⁻¹ * τ' w ∈ BlockPermutationGroup (2 * b + 1) (b + 1)) → τ = τ') ∧
    biInvariantFiniteNonneg (leviWeylIndicator : MWt P b → R) ∧ biInvariantFiniteNonneg (finiteWeylIndicator : MWt P b → R) ∧
    (∀ (w : P) (k : ℕ), biInvariantFiniteNonneg (minusculeDoubleCosetIndicator w k : MWt P b → R)) ∧ biInvariantFiniteNonneg (0 : MWt P b → R) ∧
    (∀ φ ψ : MWt P b → R, biInvariantFiniteNonneg φ → biInvariantFiniteNonneg ψ → biInvariantFiniteNonneg (φ + ψ) ∧ biInvariantFiniteNonneg (affineWeylConvolution T φ ψ)) ∧
    (∀ (z : ℤ) (φ : MWt P b → R), biInvariantFiniteNonneg φ → biInvariantFiniteNonneg (z • φ)) ∧
    (∀ φ ψ : MWt P b → R, biInvariantFiniteNonneg φ → biInvariantFiniteNonneg ψ → ∀ y, IsBlockWeylInvariant y → IsBlockWeylInvariant (affineWeylPolynomialAction T φ y) ∧
      affineWeylPolynomialAction T (φ + ψ) y = affineWeylPolynomialAction T φ y + affineWeylPolynomialAction T ψ y ∧ affineWeylPolynomialAction T (affineWeylConvolution T φ ψ) y = affineWeylPolynomialAction T φ (affineWeylPolynomialAction T ψ y)) ∧
    (∀ (z : ℤ) (φ : MWt P b → R), biInvariantFiniteNonneg φ → ∀ y, IsBlockWeylInvariant y → affineWeylPolynomialAction T (z • φ) y = z • affineWeylPolynomialAction T φ y) ∧
    (∀ y : MvPolynomial (P × Fin (2 * b + 1)) R, IsBlockWeylInvariant y → affineWeylPolynomialAction T leviWeylIndicator y = y) ∧
    (∀ (g : BlockGeneratorIndex P b) (y : MvPolynomial (P × Fin (2 * b + 1)) R), IsBlockWeylInvariant y →
      affineWeylPolynomialAction T (affineWeylGeneratorFunction g) y = map (Int.castRingHom R) (heckeGeneratorPolynomial g) * y) ∧
    (∀ y : MvPolynomial (P × Fin (2 * b + 1)) R, IsBlockWeylInvariant y → affineWeylPolynomialAction T finiteWeylIndicator y = ∑ τ ∈ T, rename (placewisePermutation τ) y) ∧
    (∀ φ : MWt P b → R, biInvariantFiniteNonneg φ → (∀ y, IsBlockWeylInvariant y → affineWeylPolynomialAction T φ y = 0) → φ = 0)

def HeckeRestrictionFactorisation : Prop := ForAllLevelComparisonData fun {B} D c _ n 𝔞 cc _ _ _ _ _ =>
  Finite (AuxiliaryLevelPlace D n) ∧ ∃ ι : MWt (AuxiliaryLevelPlace D n) B.b → FiniteAdelicGL₁₁ D,
    (∀ f, InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) f → (∀ x, f (ι x) = 0) → f = 0) ∧
    (∀ T : Finset (AuxiliaryLevelPlace D n → Equiv.Perm (Fin (2 * B.b + 1))),
      (∀ σ : AuxiliaryLevelPlace D n → Equiv.Perm (Fin (2 * B.b + 1)), ∃ τ ∈ T, ∀ w, (τ w)⁻¹ * σ w ∈ BlockPermutationGroup (2 * B.b + 1) (B.b + 1)) →
      (∀ τ ∈ T, ∀ τ' ∈ T, (∀ w, (τ w)⁻¹ * τ' w ∈ BlockPermutationGroup (2 * B.b + 1) (B.b + 1)) → τ = τ') →
      ∀ f g, InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) f → InGeneratedHeckeAlgebra (LevelSubgroup D n cc) (convolutionAlgebraGenerators D c n 𝔞 cc) g → ∀ x,
        cosetConvolution₂ (LevelSubgroup D n cc) f g (ι x) = affineWeylConvolution T (fun y => f (ι y)) (fun y => g (ι y)) x) ∧
    (∀ x, (setIndicatorFun (LevelSubgroup D n cc : Set (FiniteAdelicGL₁₁ D)) : FiniteAdelicGL₁₁ D → Rb D c n 𝔞) (ι x) = leviWeylIndicator x) ∧
    (∀ x, (setIndicatorFun (LevelSubgroup D 0 cc : Set (FiniteAdelicGL₁₁ D)) : FiniteAdelicGL₁₁ D → Rb D c n 𝔞) (ι x) = finiteWeylIndicator x) ∧
    (∀ (w : AuxiliaryLevelPlace D n) (k : ℕ) (t : FiniteAdelicGL₁₁ D), LocPos D w.1 k t → ∀ x,
      (setIndicatorFun (doubleCosetSet₅ (LevelSubgroup D n cc) t) : FiniteAdelicGL₁₁ D → Rb D c n 𝔞) (ι x) = minusculeDoubleCosetIndicator w k x)

def FaithfulActionOfAffineWeyl : Prop := LocPosEx → HeckeRestrictionFactorisation → AffineWeylFaithfulAction → HeckeFaithfulPolynomialAction
def HeckeRestrictionOfLocalBijection : Prop := ArtinGalois.ParahoricJacquetModule.ParahoricHeckeRestrictionBijective → LocPosEx → HeckeRestrictionFactorisation
end ArtinGalois.Fam
