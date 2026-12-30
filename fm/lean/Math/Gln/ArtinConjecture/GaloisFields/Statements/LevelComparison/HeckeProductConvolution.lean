import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.AffineWeylProduct
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open ArtinGalois.ParahoricJacquetModule ArtinGalois.BlockPermutationLemmas

def HeckeProductConvolution : Prop := ∀ (P : Type) [Finite P] (b : ℕ) (x : P → LocalCorrespondence.LF) (ϖ : ∀ w, (x w).Kˣ),
  (∀ w, RamanujanSelberg.Unif (x w).v (ϖ w)) → ∀ (R : Type) [CommRing R], (∀ w, ((x w).q : R) = 1) →
  ∀ m : MWt P b → ∀ w, GL (Fin (2 * b + 1)) (x w).K,
    (∀ y w a c, (m y w).val a c = if (y w).2 c = a then (((ϖ w) ^ ((y w).1 a) : (x w).Kˣ) : (x w).K) else 0) →
  ∀ T : Finset (P → Equiv.Perm (Fin (2 * b + 1))),
    (∀ σ : P → Equiv.Perm (Fin (2 * b + 1)), ∃ τ ∈ T, ∀ w, (τ w)⁻¹ * σ w ∈ BlockPermutationGroup (2 * b + 1) (b + 1)) →
    (∀ τ ∈ T, ∀ τ' ∈ T, (∀ w, (τ w)⁻¹ * τ' w ∈ BlockPermutationGroup (2 * b + 1) (b + 1)) → τ = τ') →
  ∀ F G : (∀ w, GL (Fin (2 * b + 1)) (x w).K) → R,
    (∀ g j j', (∀ w, j w ∈ J1g (x := x w) (n := 2 * b + 1) (b + 1) ∧ j' w ∈ J1g (x := x w) (n := 2 * b + 1) (b + 1)) →
      F (j' * g * j) = F g) →
    (∀ g j j', (∀ w, j w ∈ J1g (x := x w) (n := 2 * b + 1) (b + 1) ∧ j' w ∈ J1g (x := x w) (n := 2 * b + 1) (b + 1)) →
      G (j' * g * j) = G g) →
    Set.Finite {h : (∀ w, GL (Fin (2 * b + 1)) (x w).K) ⧸
      Subgroup.pi Set.univ (fun w => J1g (x := x w) (n := 2 * b + 1) (b + 1)) | F (Quotient.out h) ≠ 0} →
    Set.Finite {h : (∀ w, GL (Fin (2 * b + 1)) (x w).K) ⧸
      Subgroup.pi Set.univ (fun w => J1g (x := x w) (n := 2 * b + 1) (b + 1)) | G (Quotient.out h) ≠ 0} →
    ∀ y, ∑ᶠ h : (∀ w, GL (Fin (2 * b + 1)) (x w).K) ⧸
        Subgroup.pi Set.univ (fun w => J1g (x := x w) (n := 2 * b + 1) (b + 1)),
      F (Quotient.out h) * G ((Quotient.out h)⁻¹ * m y) = affineWeylConvolution T (F ∘ m) (G ∘ m) y

def HeckeRestrictionOfProduct : Prop := ArtinGalois.ParahoricJacquetModule.ParahoricHeckeRestrictionBijective → LocPosEx → HeckeProductConvolution → HeckeRestrictionFactorisation
def HeckeProductOfLocalBijection : Prop := ArtinGalois.ParahoricJacquetModule.ParahoricHeckeRestrictionBijective → HeckeProductConvolution
end ArtinGalois.Fam
