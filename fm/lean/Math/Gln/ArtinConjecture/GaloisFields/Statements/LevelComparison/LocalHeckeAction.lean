import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.FinitenessAndHeckeHomomorphism
import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.AlgebraicLemmas
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open ArtinGalois.BlockPermutationLemmas MvPolynomial
section alg
variable (P : Type) (b : ℕ)
abbrev BlockGeneratorIndex : Type := P × (Fin (b + 1) ⊕ Fin b)
abbrev GeneratorWordTerm : Type := ℤ × List (BlockGeneratorIndex P b)
variable {P b}
def blkOne (b : ℕ) : Finset (Fin (2 * b + 1)) := Finset.univ.filter fun a => a.val < b + 1
def blkTwo (b : ℕ) : Finset (Fin (2 * b + 1)) := Finset.univ.filter fun a => b + 1 ≤ a.val
def esymmBlockVariables (s : Finset (Fin (2 * b + 1))) (w : P) (j : ℕ) : MvPolynomial (P × Fin (2 * b + 1)) ℤ :=
  ∑ t ∈ s.powersetCard j, ∏ a ∈ t, X (w, a)
def heckeGeneratorPolynomial : BlockGeneratorIndex P b → MvPolynomial (P × Fin (2 * b + 1)) ℤ
  | (w, Sum.inl j) => esymmBlockVariables (blkOne b) w (j.val + 1)
  | (w, Sum.inr j) => esymmBlockVariables (blkOne b) w (b + 1) * esymmBlockVariables (blkTwo b) w (j.val + 1)
def evT (F : List (GeneratorWordTerm P b)) : MvPolynomial (P × Fin (2 * b + 1)) ℤ :=
  (F.map fun t => C t.1 * (t.2.map heckeGeneratorPolynomial).prod).sum
def placewisePermutation (σ : P → Equiv.Perm (Fin (2 * b + 1))) (v : P × Fin (2 * b + 1)) : P × Fin (2 * b + 1) := (v.1, σ v.1 v.2)
def VanishesOffBlockPerms {K : ℕ} (F G : Fin K → List (GeneratorWordTerm P b)) : Prop :=
  ∀ σ : P → Equiv.Perm (Fin (2 * b + 1)), (∃ w, σ w ∉ BlockPermutationGroup (2 * b + 1) (b + 1)) →
    ∑ k, evT (F k) * rename (placewisePermutation σ) (evT (G k)) = 0
def twistedResultantProduct (M : ℕ) : MvPolynomial (P × Fin (2 * b + 1)) ℤ :=
  ∏ᶠ w : P, esymmBlockVariables (blkOne b) w (b + 1) ^ (2 * M) *
    rename (fun a => (w, a)) (rename (Sum.elim id id) (Phi (B := ℤ) (N := 2 * b + 1) (b + 1)))
end alg

def TwistedResultantDecomposition : Prop := ∀ (P : Type) [Finite P] (b : ℕ), ∃ (M K : ℕ) (F G : Fin K → List (GeneratorWordTerm P b)),
  VanishesOffBlockPerms F G ∧ ∑ k, evT (F k) * evT (G k) = twistedResultantProduct M

section ops
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}
def heckeGeneratorOperator (ψP ψM : AuxiliaryLevelPlace D n → ℕ → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (i : ℕ) :
    BlockGeneratorIndex (AuxiliaryLevelPlace D n) B.b → Module.End (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i)
  | (w, Sum.inl j) => hop (ψP w (j.val + 1)) i
  | (w, Sum.inr j) => hop (ψM w (j.val + 1)) i
def evH (ψP ψM : AuxiliaryLevelPlace D n → ℕ → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (i : ℕ) (F : List (GeneratorWordTerm (AuxiliaryLevelPlace D n) B.b)) :
    Module.End (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i) :=
  (F.map fun t => (t.1 : Rb D c n 𝔞) • (t.2.map (heckeGeneratorOperator ψP ψM i)).prod).sum

end ops

def LocalHeckeResCorIdentity : Prop := OpsIn2 → ArtinGalois.ParahoricJacquetModule.ParahoricHeckeRestrictionBijective → ForAllLevelComparisonData fun {B} D _ _ n _ _ _ ψP ψM ψΥ i =>
  ∀ (K : ℕ) (F G : Fin K → List (GeneratorWordTerm (AuxiliaryLevelPlace D n) B.b)), VanishesOffBlockPerms F G →
    ∀ x, ∑ k, evH ψP ψM i (F k) (hop ψΥ i (evH ψP ψM i (G k) x)) = ∑ k, evH ψP ψM i (F k) (evH ψP ψM i (G k) x)

def TwistedResultantOperatorInjective : Prop := OpsIn2 → LevelCohomologyFiniteLength → HeckeHom → ForAllLevelComparisonData fun {B} D _ _ n _ _ ψU ψP ψM _ i =>
  ∀ (M K : ℕ) (F G : Fin K → List (GeneratorWordTerm (AuxiliaryLevelPlace D n) B.b)), ∑ k, evT (F k) * evT (G k) = twistedResultantProduct M →
    ∀ y ∈ P3b ψU ψP ψM i, ∑ k, evH ψP ψM i (F k) (evH ψP ψM i (G k) y) = 0 → y = 0
def IdPhiN2 : Prop := LocalHeckeResCorIdentity → TwistedResultantDecomposition → TwistedResultantOperatorInjective → IdPhiN
end ArtinGalois.Fam
