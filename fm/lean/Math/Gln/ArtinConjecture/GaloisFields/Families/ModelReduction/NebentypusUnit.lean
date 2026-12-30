import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.UniformLevel
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NaturalFiniteModelGluing
open ArtinGalois.Fam
open DworkFamily.St (Ql)

section gen
variable {B : Base} (D : Datum B) (c : Coef B)

def inverseNebentypusUnit (n : ℕ) (u : FiniteAdelicGL₁₁ D) : (LevelWeightDiamondAlgebra D c n)ˣ :=
  Units.map (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)).toMonoidHom ((ArtinSoluble.Iwasawa.of (A := c.O)).toHomUnits (normDetCharacter D u)⁻¹) *
    (MonoidHom.toHomUnits (M := LevelWeightDiamondAlgebra D c n) (MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n))) (logLowerBlockDet D n u)⁻¹

def monoidActionScalar (n : ℕ) (x : FiniteAdelicGL₁₁ D) : LevelWeightDiamondAlgebra D c n :=
  algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) ((ArtinSoluble.Iwasawa.of (A := c.O)) (normDetCharacter D x)⁻¹) * LevelWeightDiamondAlgebra.of D c (logUnitPartLeviLowerBlockDet D n x)⁻¹

def zRg (W0 : BasicWeightData D) (R : Type) [CommRing R] [Algebra c.O R] (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) :
    MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R :=
  if h : (B.p : 𝓞 D.K) ∈ w.asIdeal then
    scAct D (DescendedBasicLattice c W0) R (lowestWeightEigenvalue (basic D) ⟨w, h⟩ π)⁻¹ (Classical.epsilon (IsUniformiserDiagonalElement ⟨w, h⟩ π)) else 0
end gen

abbrev TwistedFormsModule {B : Base} {D : Datum B} (c : Coef B) {R : Type} [CommRing R] [Algebra c.O R] (W0 : BasicWeightData D) (n cc : ℕ)
    (ε : FiniteAdelicGL₁₁ D → Rˣ) :=
  FuR D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε)

section ops
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {R : Type} [CommRing R] [Algebra c.O R]


def UOperatorOverRing {W0 : BasicWeightData D} {cc : ℕ} {ε : FiniteAdelicGL₁₁ D → Rˣ}
    (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (TwistedFormsModule c W0 n cc ε ⟶ TwistedFormsModule c W0 n cc ε))
    (ψP : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (TwistedFormsModule c W0 n cc ε ⟶ TwistedFormsModule c W0 n cc ε)) :
    InvertibleOperatorIndex D n → (LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε))
  | Sum.inl w => cochainMapOfHom D (ψU w)
  | Sum.inr w => cochainMapOfHom D (ψP w (B.b + 1))

def NOperatorOverRing {W0 : BasicWeightData D} {cc : ℕ} {ε : FiniteAdelicGL₁₁ D → Rˣ}
    (ψP : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (TwistedFormsModule c W0 n cc ε ⟶ TwistedFormsModule c W0 n cc ε))
    (ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (TwistedFormsModule c W0 n cc ε ⟶ TwistedFormsModule c W0 n cc ε)) :
    NilpotentOperatorIndex D n → (LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε))
  | Sum.inl (w, i) => ((-1 : R) ^ i.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : R)
        (((i.val * (i.val - 1) / 2 : ℕ) : ℤ) - ((i.val * B.b : ℕ) : ℤ))) • cochainMapOfHom D (ψP w i.val) -
      (((-1 : R) ^ i.val * (Nat.choose (B.b + 1) i.val : R)) •
        𝟙 (LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε)))
  | Sum.inr (w, i) => ((-1 : R) ^ i.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : R)
        ((i.val * (i.val + 1) / 2 : ℕ) : ℤ)) • cochainMapOfHom D (ψM w i.val) -
      ((Nat.choose B.b i.val : R) • cochainMapOfHom D (ψP w (B.b + 1)))

def HasOperatorPropertiesOverRing (W0 : BasicWeightData D) (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) (cc : ℕ) (ε : FiniteAdelicGL₁₁ D → Rˣ)
    (mact : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (ψT : PlaceOutsideLevel D n → Fin D.N → (TwistedFormsModule c W0 n cc ε ⟶ TwistedFormsModule c W0 n cc ε))
    (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (TwistedFormsModule c W0 n cc ε ⟶ TwistedFormsModule c W0 n cc ε))
    (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (TwistedFormsModule c W0 n cc ε ⟶ TwistedFormsModule c W0 n cc ε)) : Prop :=
  (∀ w i, ArtinGalois.Fam.IsTop D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) w.1 (i.val + 1) (ψT w i)) ∧
  (∀ w, IsUpOperator D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) w.1 (πU w) (zRg D c W0 R w.1 (πU w)) (ψU w)) ∧
  (∀ w (i : ℕ), i ≤ B.b + 1 → IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) w.1 i mact (ψP w i)) ∧
  (∀ w (i : ℕ), i ≤ B.b → IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) w.1 i mact (ψM w i))
end ops
end ArtinGaloisProofs.NaturalFiniteModelGluing
