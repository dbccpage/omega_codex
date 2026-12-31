import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.ComparisonAndCount
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (AbsGaloisRat)
section defs
variable {B : Base} (D : Datum B) (c : Coef B)
abbrev bI (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)) : Ideal (LevelWeightDiamondAlgebra D c n) := RingHom.ker (toLevelZeroQuotient n 𝔞)
abbrev quotientToLevelZeroQuotient (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)) : LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞 →+* LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞 := RingHom.kerLift (toLevelZeroQuotient n 𝔞)
abbrev rsF (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)) :
    CochainComplex (ModuleCat (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞)) ℕ ⥤ CochainComplex (ModuleCat (LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞)) ℕ :=
  (ModuleCat.restrictScalars (quotientToLevelZeroQuotient D c n 𝔞)).mapHomologicalComplex (ComplexShape.up ℕ)
def IsResCorOperator (W0 : BasicWeightData D) (n : ℕ) (𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
    (ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc)) : Prop :=
  ∀ Rs : Finset (FiniteAdelicGL₁₁ D), (∀ x ∈ Rs, x ∈ LevelSubgroup D 0 cc) →
    (∀ y ∈ LevelSubgroup D 0 cc, ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ LevelSubgroup D n cc) →
    ∀ f g, (Rep.fn D ψ f).1 g = ∑ x ∈ Rs, positiveMonoidAction D c W0 n 𝔟 x (f.1 (g * x))
end defs

section props
variable {B : Base} (D : Datum B) (c : Coef B)
def ResCorHomotopyCommute {R : Type} [CommRing R] {X Y : CochainComplex (ModuleCat R) ℕ} (res : X ⟶ Y) (cor : Y ⟶ X) (φX : X ⟶ X)
    (φY : Y ⟶ Y) : Prop :=
  Nonempty (Homotopy (cor ≫ φX) (φY ≫ cor)) ∧ Nonempty (Homotopy (res ≫ φY) (φX ≫ res))
def U3 (W0 : BasicWeightData D) (n : ℕ) (𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
    (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc)))
    (ψP : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc))) :
    ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} ⊕ {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) →
      (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc)) :=
  fun j => match j with
    | Sum.inl w => cochainMapOfHom D (ψU w)
    | Sum.inr w => cochainMapOfHom D (ψP w (B.b + 1))
def N3 (W0 : BasicWeightData D) (n : ℕ) (𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
    (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc))) :
    (({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 2)) ⊕ ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 1))) →
      (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc)) :=
  fun j => match j with
    | Sum.inl (w, i) => ((-1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔟) ^ i.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : LevelWeightDiamondAlgebra D c n ⧸ 𝔟)
          (((i.val * (i.val - 1) / 2 : ℕ) : ℤ) - ((i.val * B.b : ℕ) : ℤ))) • cochainMapOfHom D (ψP w i.val) -
        (((-1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔟) ^ i.val * (Nat.choose (B.b + 1) i.val : LevelWeightDiamondAlgebra D c n ⧸ 𝔟)) •
          𝟙 (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc)))
    | Sum.inr (w, i) => ((-1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔟) ^ i.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : LevelWeightDiamondAlgebra D c n ⧸ 𝔟)
          ((i.val * (i.val + 1) / 2 : ℕ) : ℤ)) • cochainMapOfHom D (ψM w i.val) -
        ((Nat.choose B.b i.val : LevelWeightDiamondAlgebra D c n ⧸ 𝔟) • cochainMapOfHom D (ψP w (B.b + 1)))
def NilpotentPartSum {R : Type} [CommRing R] (X : CochainComplex (ModuleCat R) ℕ) (ι κ : Type) (Uops : ι → (X ⟶ X))
    (Nops : κ → (X ⟶ X)) (i : ℕ) : Submodule R (X.homology i) :=
  (⨆ j, fittingNilpotentPart (HomologicalComplex.homologyMap (Uops j) i).hom) ⊔ ⨆ j, fittingInvertiblePart (HomologicalComplex.homologyMap (Nops j) i).hom
end props

def ResCor : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)),
  (B.p : LevelWeightDiamondAlgebra D c 0) ^ n ∈ 𝔞 → (∃ k, (RingHom.ker (levelAlgebraAugmentation D c 0)) ^ k ≤ 𝔞) → ∃ c1 : ℕ, ∀ cc, c1 ≤ cc →
  ∃ (res : (rsF D c n 𝔞).obj (LevelCochainComplex₃ D (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 𝔞 cc)) ⟶
      LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc))
    (cor : LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) ⟶
      (rsF D c n 𝔞).obj (LevelCochainComplex₃ D (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 𝔞 cc))),
    (∃ ψ, IsResCorOperator D c W0 n (bI D c n 𝔞) cc ψ ∧ Nonempty (Homotopy (cor ≫ res) (cochainMapOfHom D ψ))) ∧
    (∀ (w : RamanujanSelberg.Pl D.K) (i : ℕ) ψn ψ0, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w → 1 ≤ i → i ≤ D.N →
      IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) w i ψn → IsTop D (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 𝔞 cc) w i ψ0 →
      ResCorHomotopyCommute res cor ((rsF D c n 𝔞).map (cochainMapOfHom D ψ0)) (cochainMapOfHom D ψn)) ∧
    (∀ (w : RamanujanSelberg.Pl D.K) ψn ψ0, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w →
      IsInverseCentralHeckeOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) w ψn → IsInverseCentralHeckeOperator D (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 𝔞 cc) w ψ0 →
      ResCorHomotopyCommute res cor ((rsF D c n 𝔞).map (cochainMapOfHom D ψ0)) (cochainMapOfHom D ψn)) ∧
    (∀ (hh : RamifiedHeckeFunction D c W0) ψn ψ0, IsHeckeAlgebraOperator D c W0 n (bI D c n 𝔞) cc hh ψn → IsHeckeAlgebraOperator D c W0 0 𝔞 cc hh ψ0 →
      ResCorHomotopyCommute res cor ((rsF D c n 𝔞).map (cochainMapOfHom D ψ0)) (cochainMapOfHom D ψn)) ∧
    (∀ (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) ψn ψ0, D.LiesAbovePlaceSet₂ D.P w →
      IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) w π (normalizedActionOnCoefficients D c W0 n (bI D c n 𝔞) w π) ψn →
      IsUpOperator D (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 𝔞 cc) w π (normalizedActionOnCoefficients D c W0 0 𝔞 w π) ψ0 →
      ResCorHomotopyCommute res cor ((rsF D c n 𝔞).map (cochainMapOfHom D ψ0)) (cochainMapOfHom D ψn)) ∧
    ∀ (γ : AbsGaloisRat) (hγ : GalK D γ) (hγ' : GalK D γ⁻¹) φn φ0, IsGalOpI D c W0 n (bI D c n 𝔞) cc γ hγ hγ' φn →
      IsGalOpI D c W0 0 𝔞 cc γ hγ hγ' φ0 →
      ResCorHomotopyCommute res cor ((rsF D c n 𝔞).map (galMapI D c W0 0 𝔞 cc γ hγ' φ0)) (galMapI D c W0 n (bI D c n 𝔞) cc γ hγ' φn)

def IdempotentSandwichIdentity : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)),
  (B.p : LevelWeightDiamondAlgebra D c 0) ^ n ∈ 𝔞 → (∃ k, (RingHom.ker (levelAlgebraAugmentation D c 0)) ^ k ≤ 𝔞) → ∃ c1 : ℕ, ∀ cc, c1 ≤ cc →
  ∀ (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K), (∀ w, IsUnif (D := D) (πU w)) →
  ∀ (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) ⟶
        FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc)))
    (ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) ⟶
        FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc)))
    (ψΥ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc)),
    (∀ w, IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) w.1 (πU w) (normalizedActionOnCoefficients D c W0 n (bI D c n 𝔞) w.1 (πU w)) (ψU w)) →
    (∀ w (i : ℕ), i ≤ B.b + 1 → IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) w.1 i
      (positiveMonoidAction D c W0 n (bI D c n 𝔞)) (ψP w i)) →
    (∀ w (i : ℕ), i ≤ B.b → IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) w.1 i
      (positiveMonoidAction D c W0 n (bI D c n 𝔞)) (ψM w i)) →
    IsResCorOperator D c W0 n (bI D c n 𝔞) cc ψΥ →
    ∀ (i : ℕ) x, x ∈ InvertibleNilpotentSummand (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc)) _ _
        (U3 D c W0 n (bI D c n 𝔞) cc ψU ψP) (N3 D c W0 n (bI D c n 𝔞) cc ψP ψM) i →
      (HomologicalComplex.homologyMap (cochainMapOfHom D ψΥ) i).hom x - x ∈
        NilpotentPartSum (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc)) _ _
          (U3 D c W0 n (bI D c n 𝔞) cc ψU ψP) (N3 D c W0 n (bI D c n 𝔞) cc ψP ψM) i

def ResCorOfOperators : Prop := OpsIn2 → GalStabIn → ResCor
def DirectSummandOfResCor : Prop := OpsIn2 → GalStabIn → ResCor → IdempotentSandwichIdentity → LevelZeroDirectSummand
def ResCorIdentityOfHensel : Prop := OpsIn2 → ArtinGalois.ParahoricJacquetModule.ParahoricHeckeRestrictionBijective → IdempotentSandwichIdentity

def DirectSummandOfResCorIdentity : Prop := ResCorOfOperators → DirectSummandOfResCor → ResCorIdentityOfHensel → DirectSummandOfStableLevels
end ArtinGalois.Fam
