import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.RetractData
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam

variable {B : Base} {D : Datum B} {c : Coef B}

abbrev LevelCochainComplex (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) :
    CochainComplex (ModuleCat (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) ℕ :=
  LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)
abbrev LevelFunctionEnd (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) : Type :=
  FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)
abbrev LevelGaloisMaps (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) : Type :=
  ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ' : GalK D γ⁻¹),
    Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)

def LevelOperatorPredicates (W0 : BasicWeightData D) (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K)
    (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
    (ψT : PlaceOutsideLevel D n → Fin D.N → LevelFunctionEnd D c W0 n 𝔞 cc) (ψI : PlaceOutsideLevel D n → LevelFunctionEnd D c W0 n 𝔞 cc)
    (ψH : RamifiedHeckeFunction D c W0 → LevelFunctionEnd D c W0 n 𝔞 cc) (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → LevelFunctionEnd D c W0 n 𝔞 cc)
    (ψP : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → LevelFunctionEnd D c W0 n 𝔞 cc)
    (ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → LevelFunctionEnd D c W0 n 𝔞 cc) (ψG : LevelGaloisMaps D c W0 n 𝔞 cc) : Prop :=
  (∀ w i, IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (i.val + 1) (ψT w i)) ∧
  (∀ w, IsInverseCentralHeckeOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (ψI w)) ∧
  (∀ h, IsHeckeAlgebraOperator D c W0 n 𝔞 cc h (ψH h)) ∧
  (∀ w, IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (πU w) (normalizedActionOnCoefficients D c W0 n 𝔞 w.1 (πU w)) (ψU w)) ∧
  (∀ w (i : ℕ), i ≤ B.b + 1 → IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) (ψP w i)) ∧
  (∀ w (i : ℕ), i ≤ B.b → IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) (ψM w i)) ∧
  (∀ γ (hγ : GalK D γ) (hγ' : GalK D γ⁻¹), IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' (ψG γ hγ'))

def invertibleLevelOps (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
    (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → LevelFunctionEnd D c W0 n 𝔞 cc)
    (ψP : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → LevelFunctionEnd D c W0 n 𝔞 cc) :
    ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} ⊕ {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}) → (LevelCochainComplex D c W0 n 𝔞 cc ⟶ LevelCochainComplex D c W0 n 𝔞 cc) :=
  fun j => match j with
    | Sum.inl w => cochainMapOfHom D (ψU w)
    | Sum.inr w => cochainMapOfHom D (ψP w (B.b + 1))

def nilpotentLevelOps (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
    (ψP : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → LevelFunctionEnd D c W0 n 𝔞 cc)
    (ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → LevelFunctionEnd D c W0 n 𝔞 cc) :
    (({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 2)) ⊕ ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 1))) →
      (LevelCochainComplex D c W0 n 𝔞 cc ⟶ LevelCochainComplex D c W0 n 𝔞 cc) :=
  fun j => match j with
    | Sum.inl (w, i) => ((-1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ i.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
          (((i.val * (i.val - 1) / 2 : ℕ) : ℤ) - ((i.val * B.b : ℕ) : ℤ))) • cochainMapOfHom D (ψP w i.val) -
        (((-1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ i.val * (Nat.choose (B.b + 1) i.val : LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) •
          𝟙 (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
    | Sum.inr (w, i) => ((-1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ i.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
          ((i.val * (i.val + 1) / 2 : ℕ) : ℤ)) • cochainMapOfHom D (ψM w i.val) -
        ((Nat.choose B.b i.val : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) • cochainMapOfHom D (ψP w (B.b + 1)))

abbrev LevelOperatorIndex (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) : Type :=
  (PlaceOutsideLevel D n × Fin D.N) ⊕ PlaceOutsideLevel D n ⊕ RamifiedHeckeFunction D c W0 ⊕ {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} ⊕
    ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 2)) ⊕ ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 1)) ⊕
    {γ : DworkFamily.St.AbsGaloisRat // GalK D γ ∧ GalK D γ⁻¹}

def levelComplexOps (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
    (ψT : PlaceOutsideLevel D n → Fin D.N → LevelFunctionEnd D c W0 n 𝔞 cc) (ψI : PlaceOutsideLevel D n → LevelFunctionEnd D c W0 n 𝔞 cc)
    (ψH : RamifiedHeckeFunction D c W0 → LevelFunctionEnd D c W0 n 𝔞 cc) (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → LevelFunctionEnd D c W0 n 𝔞 cc)
    (ψP : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → LevelFunctionEnd D c W0 n 𝔞 cc)
    (ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → LevelFunctionEnd D c W0 n 𝔞 cc) (ψG : LevelGaloisMaps D c W0 n 𝔞 cc) :
    LevelOperatorIndex D c W0 n → (LevelCochainComplex D c W0 n 𝔞 cc ⟶ LevelCochainComplex D c W0 n 𝔞 cc) :=
  fun ω => match ω with
    | Sum.inl (w, i) => cochainMapOfHom D (ψT w i)
    | Sum.inr (Sum.inl w) => cochainMapOfHom D (ψI w)
    | Sum.inr (Sum.inr (Sum.inl h)) => cochainMapOfHom D (ψH h)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl w))) => cochainMapOfHom D (ψU w)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, j))))) => cochainMapOfHom D (ψP w j.val)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, j)))))) => cochainMapOfHom D (ψM w j.val)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr γ))))) => galMapI D c W0 n 𝔞 cc γ.1 γ.2.2 (ψG γ.1 γ.2.2)


def LevDown : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D)
  (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K), (∀ w, IsUnif (D := D) (πU w)) →
  ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ), IsOpenLevelIdeal n 𝔞 → OpHyp D c W0 n 𝔞 cc → OpHyp D c W0 n 𝔞 (cc + 1) →
  ∀ (ψT : PlaceOutsideLevel D n → Fin D.N → LevelFunctionEnd D c W0 n 𝔞 cc) (ψI : PlaceOutsideLevel D n → LevelFunctionEnd D c W0 n 𝔞 cc)
    (ψH : RamifiedHeckeFunction D c W0 → LevelFunctionEnd D c W0 n 𝔞 cc) (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → LevelFunctionEnd D c W0 n 𝔞 cc)
    (ψP : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → LevelFunctionEnd D c W0 n 𝔞 cc)
    (ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → LevelFunctionEnd D c W0 n 𝔞 cc) (ψG : LevelGaloisMaps D c W0 n 𝔞 cc),
  LevelOperatorPredicates W0 πU n 𝔞 cc ψT ψI ψH ψU ψP ψM ψG →
  ∃ (ψT' : PlaceOutsideLevel D n → Fin D.N → LevelFunctionEnd D c W0 n 𝔞 (cc + 1)) (ψI' : PlaceOutsideLevel D n → LevelFunctionEnd D c W0 n 𝔞 (cc + 1))
    (ψH' : RamifiedHeckeFunction D c W0 → LevelFunctionEnd D c W0 n 𝔞 (cc + 1)) (ψU' : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → LevelFunctionEnd D c W0 n 𝔞 (cc + 1))
    (ψP' : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → LevelFunctionEnd D c W0 n 𝔞 (cc + 1))
    (ψM' : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → LevelFunctionEnd D c W0 n 𝔞 (cc + 1)) (ψG' : LevelGaloisMaps D c W0 n 𝔞 (cc + 1)),
  LevelOperatorPredicates W0 πU n 𝔞 (cc + 1) ψT' ψI' ψH' ψU' ψP' ψM' ψG' ∧
  ∃ s : LevelCochainComplex D c W0 n 𝔞 (cc + 1) ⟶ LevelCochainComplex D c W0 n 𝔞 cc,
    (∀ ω, Nonempty (Homotopy (levelComplexOps W0 n 𝔞 (cc + 1) ψT' ψI' ψH' ψU' ψP' ψM' ψG' ω ≫ s)
      (s ≫ levelComplexOps W0 n 𝔞 cc ψT ψI ψH ψU ψP ψM ψG ω))) ∧
    ∀ i, Set.InjOn (HomologicalComplex.homologyMap s i).hom
        (InvertibleNilpotentSummand (LevelCochainComplex D c W0 n 𝔞 (cc + 1)) _ _ (invertibleLevelOps W0 n 𝔞 (cc + 1) ψU' ψP') (nilpotentLevelOps W0 n 𝔞 (cc + 1) ψP' ψM') i) ∧
      (InvertibleNilpotentSummand (LevelCochainComplex D c W0 n 𝔞 (cc + 1)) _ _ (invertibleLevelOps W0 n 𝔞 (cc + 1) ψU' ψP') (nilpotentLevelOps W0 n 𝔞 (cc + 1) ψP' ψM') i).map
        (HomologicalComplex.homologyMap s i).hom =
        InvertibleNilpotentSummand (LevelCochainComplex D c W0 n 𝔞 cc) _ _ (invertibleLevelOps W0 n 𝔞 cc ψU ψP) (nilpotentLevelOps W0 n 𝔞 cc ψP ψM) i


def LevMatchN : Prop := LevDown → LevMatch
end ArtinGalois.Fam
