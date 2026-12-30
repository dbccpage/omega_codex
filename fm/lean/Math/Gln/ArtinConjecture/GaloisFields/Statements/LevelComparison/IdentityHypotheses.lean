import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.Hypotheses
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
section SymmetricHeckeOperators
variable {B : Base} (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)) (cc : ℕ)

abbrev Rb : Type := LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞
abbrev LevelQuotientCochains : CochainComplex (ModuleCat (Rb D c n 𝔞)) ℕ := LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc)
abbrev LevelCoefficientEndomorphisms : Type := FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc)
abbrev DistinguishedPlace₃ : Type := {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}
abbrev AuxiliaryLevelPlace : Type := {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}

variable {D c W0 n 𝔞 cc}
def hop (ψ : LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (i : ℕ) : Module.End (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i) :=
  (HomologicalComplex.homologyMap (cochainMapOfHom D ψ) i).hom
variable (ψU : DistinguishedPlace₃ D → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (ψP ψM : AuxiliaryLevelPlace D n → ℕ → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (i : ℕ)
def blk : (AuxiliaryLevelPlace D n × Fin (B.b + 2)) ⊕ (AuxiliaryLevelPlace D n × Fin (B.b + 1)) → Module.End (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i) :=
  Sum.elim (fun p => hop (ψP p.1 p.2.val) i) (fun p => hop (ψM p.1 p.2.val) i)
def bas : DistinguishedPlace₃ D ⊕ ((AuxiliaryLevelPlace D n × Fin (B.b + 2)) ⊕ (AuxiliaryLevelPlace D n × Fin (B.b + 1))) →
    Module.End (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i) :=
  Sum.elim (fun w => hop (ψU w) i) (blk ψP ψM i)
def GeneratedOperatorAlgebra₂ : Subalgebra (Rb D c n 𝔞) (Module.End (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i)) :=
  Algebra.adjoin _ (Set.range (bas ψU ψP ψM i))
def BlockSymmetricOperatorAlgebra : Subalgebra (Rb D c n 𝔞) (Module.End (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i)) :=
  Algebra.adjoin _ (Set.range (blk ψP ψM i))
def sP (c : Coef B) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)) (w : AuxiliaryLevelPlace D n) (j : ℕ) : Rb D c n 𝔞 :=
  (-1 : Rb D c n 𝔞) ^ j * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : Rb D c n 𝔞) (((j * (j - 1) / 2 : ℕ) : ℤ) - ((j * B.b : ℕ) : ℤ))
def sM (c : Coef B) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)) (w : AuxiliaryLevelPlace D n) (j : ℕ) : Rb D c n 𝔞 :=
  (-1 : Rb D c n 𝔞) ^ j * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : Rb D c n 𝔞) ((j * (j + 1) / 2 : ℕ) : ℤ)
def symmetricHeckeCoeff (w : AuxiliaryLevelPlace D n) (l : ℕ) : Module.End (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i) :=
  ∑ j : Fin (B.b + 2), ∑ k : Fin (B.b + 1), if j.val + k.val = l then
    (sP c 𝔞 w j.val • hop (ψP w j.val) i) * (sM c 𝔞 w k.val • hop (ψM w k.val) i) else 0
def SymmetricOperatorAlgebra : Subalgebra (Rb D c n 𝔞) (Module.End (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i)) :=
  Algebra.adjoin _ (Set.range fun p : AuxiliaryLevelPlace D n × ℕ => symmetricHeckeCoeff ψP ψM i p.1 p.2)
abbrev P3b : Submodule (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i) :=
  InvertibleNilpotentSummand (LevelQuotientCochains D c W0 n 𝔞 cc) _ _ (U3 D c W0 n (bI D c n 𝔞) cc ψU ψP) (N3 D c W0 n (bI D c n 𝔞) cc ψP ψM) i
end SymmetricHeckeOperators

def ForAllLevelComparisonData (Q : ∀ {B : Base} (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)) (cc : ℕ),
    (DistinguishedPlace₃ D → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) → (AuxiliaryLevelPlace D n → ℕ → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) → (AuxiliaryLevelPlace D n → ℕ → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) →
    LevelCoefficientEndomorphisms D c W0 n 𝔞 cc → ℕ → Prop) : Prop :=
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)),
  (B.p : LevelWeightDiamondAlgebra D c 0) ^ n ∈ 𝔞 → (∃ k, (RingHom.ker (levelAlgebraAugmentation D c 0)) ^ k ≤ 𝔞) → ∃ c1 : ℕ, ∀ cc, c1 ≤ cc →
  ∀ (πU : ∀ w : DistinguishedPlace₃ D, w.1.adicCompletion D.K), (∀ w, IsUnif (D := D) (πU w)) →
  ∀ (ψU : DistinguishedPlace₃ D → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (ψP ψM : AuxiliaryLevelPlace D n → ℕ → LevelCoefficientEndomorphisms D c W0 n 𝔞 cc) (ψΥ : LevelCoefficientEndomorphisms D c W0 n 𝔞 cc),
    (∀ w, IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) w.1 (πU w) (normalizedActionOnCoefficients D c W0 n (bI D c n 𝔞) w.1 (πU w)) (ψU w)) →
    (∀ w (j : ℕ), j ≤ B.b + 1 → IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) w.1 j
      (positiveMonoidAction D c W0 n (bI D c n 𝔞)) (ψP w j)) →
    (∀ w (j : ℕ), j ≤ B.b → IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) w.1 j
      (positiveMonoidAction D c W0 n (bI D c n 𝔞)) (ψM w j)) →
    IsResCorOperator D c W0 n (bI D c n 𝔞) cc ψΥ →
    ∀ i : ℕ, Q D c W0 n 𝔞 cc ψU ψP ψM ψΥ i

def LevelCohomologyFiniteLength : Prop := ForAllLevelComparisonData fun D c W0 n 𝔞 cc _ _ _ _ i =>
  IsArtinian (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i) ∧ IsNoetherian (Rb D c n 𝔞) ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i)
def HeckeHom : Prop := ForAllLevelComparisonData fun _ _ _ _ _ _ ψU ψP ψM _ i => ∀ a b, Commute (bas ψU ψP ψM i a) (bas ψU ψP ψM i b)
def ResCorCommutesSymmetric : Prop := ForAllLevelComparisonData fun _ _ _ _ _ _ _ ψP ψM ψΥ i => ∀ t ∈ SymmetricOperatorAlgebra ψP ψM i, Commute t (hop ψΥ i)
def LocBridge : Prop := ForAllLevelComparisonData fun _ _ _ _ _ _ ψU ψP ψM _ i =>
  ∀ t ∈ BlockSymmetricOperatorAlgebra ψP ψM i, ∃ t' ∈ SymmetricOperatorAlgebra ψP ψM i, ∀ y ∈ P3b ψU ψP ψM i, t y = t' y
def IdPhi : Prop := ForAllLevelComparisonData fun _ _ _ _ _ _ ψU ψP ψM ψΥ i =>
  ∃ (m : ℕ) (f g : Fin m → Module.End _ _), (∀ k, f k ∈ BlockSymmetricOperatorAlgebra ψP ψM i ∧ g k ∈ BlockSymmetricOperatorAlgebra ψP ψM i) ∧
    (∀ x, ∑ k, f k (hop ψΥ i (g k x)) = ∑ k, f k (g k x)) ∧
    ∀ y ∈ P3b ψU ψP ψM i, ∑ k, f k (g k y) = 0 → y = 0
def ResCorIdentityOfCommuting : Prop := OpsIn2 → ArtinGalois.ParahoricJacquetModule.ParahoricHeckeRestrictionBijective → LevelCohomologyFiniteLength → ResCorCommutesSymmetric → HeckeHom → LocBridge → IdPhi → IdempotentSandwichIdentity
end ArtinGalois.Fam
