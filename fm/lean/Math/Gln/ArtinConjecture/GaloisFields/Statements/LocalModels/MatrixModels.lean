import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.RankBound
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.LevelInclusion
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam

variable {B : Base} {D : Datum B} {c : Coef B}
structure MinimalMatrixComplex (A : Type) [CommRing A] where
  rk : ℕ → ℕ
  d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A
  dd : ∀ i, d (i + 1) * d i = 0
  rankEventuallyZero : ∃ m, ∀ i, m < i → rk i = 0
  minimal : ∀ i a b, ¬ IsUnit (d i a b)
abbrev OmT (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) : Type :=
  (PlaceOutsideLevel D n × Fin D.N) ⊕ PlaceOutsideLevel D n ⊕ RamifiedHeckeFunction D c W0 ⊕ {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} ⊕
    ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 2)) ⊕ ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 1)) ⊕
    {γ : DworkFamily.St.AbsGaloisRat // GalK D γ ∧ GalK D γ⁻¹}
set_option maxHeartbeats 1000000 in
def SpecAtL (W0 : BasicWeightData D) (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) (n : ℕ)
    (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (P : MinimalMatrixComplex (LevelWeightDiamondAlgebra D c n ⧸ 𝔞))
    (t : OmT D c W0 n → ∀ i, Matrix (Fin (P.rk i)) (Fin (P.rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) (ht : ∀ ω, IsChain P.d (t ω)) : Prop :=
  ∃ c0 : ℕ, ∀ cc, c0 ≤ cc →
    ∀ (ψT : PlaceOutsideLevel D n → Fin D.N → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
      (ψI : PlaceOutsideLevel D n → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
      (ψH : RamifiedHeckeFunction D c W0 → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
      (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
      (ψP : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
      (ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
      (ψG : ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ' : GalK D γ⁻¹),
        Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)),
      (∀ w i, IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (i.val + 1) (ψT w i)) →
      (∀ w, IsInverseCentralHeckeOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (ψI w)) →
      (∀ h, IsHeckeAlgebraOperator D c W0 n 𝔞 cc h (ψH h)) →
      (∀ w, IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (πU w) (normalizedActionOnCoefficients D c W0 n 𝔞 w.1 (πU w)) (ψU w)) →
      (∀ w (i : ℕ), i ≤ B.b + 1 → IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) (ψP w i)) →
      (∀ w (i : ℕ), i ≤ B.b → IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) (ψM w i)) →
      (∀ γ (hγ : GalK D γ) (hγ' : GalK D γ⁻¹), IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' (ψG γ hγ')) →
      Matches (toCC P.rk P.d P.dd) (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
        ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} ⊕ {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w})
        (({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 2)) ⊕ ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 1)))
        (fun j => match j with
          | Sum.inl w => cochainMapOfHom D (ψU w)
          | Sum.inr w => cochainMapOfHom D (ψP w (B.b + 1)))
        (fun j => match j with
          | Sum.inl (w, i) => ((-1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ i.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
                (((i.val * (i.val - 1) / 2 : ℕ) : ℤ) - ((i.val * B.b : ℕ) : ℤ))) • cochainMapOfHom D (ψP w i.val) -
              (((-1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ i.val * (Nat.choose (B.b + 1) i.val : LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) •
                𝟙 (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
          | Sum.inr (w, i) => ((-1 : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ i.val * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
                ((i.val * (i.val + 1) / 2 : ℕ) : ℤ)) • cochainMapOfHom D (ψM w i.val) -
              ((Nat.choose B.b i.val : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) • cochainMapOfHom D (ψP w (B.b + 1))))
        (OmT D c W0 n)
        (fun ω => toCCHom P.rk P.d P.dd (t ω) (ht ω))
        (fun ω => match ω with
          | Sum.inl (w, i) => cochainMapOfHom D (ψT w i)
          | Sum.inr (Sum.inl w) => cochainMapOfHom D (ψI w)
          | Sum.inr (Sum.inr (Sum.inl h)) => cochainMapOfHom D (ψH h)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inl w))) => cochainMapOfHom D (ψU w)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, j))))) => cochainMapOfHom D (ψP w j.val)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, j)))))) => cochainMapOfHom D (ψM w j.val)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr γ))))) => galMapI D c W0 n 𝔞 cc γ.1 γ.2.2 (ψG γ.1 γ.2.2))
def LocalMinimalModelExists : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
  ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), IsOpenLevelIdeal n 𝔞 →
    ∃ (P : MinimalMatrixComplex (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) (t : OmT D c W0 n → ∀ i, Matrix (Fin (P.rk i)) (Fin (P.rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞))
      (ht : ∀ ω, IsChain P.d (t ω)), SpecAtL W0 πU n 𝔞 P t ht
def LimitOfLocalMinimalModels : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
  (∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), IsOpenLevelIdeal n 𝔞 →
    ∃ (P : MinimalMatrixComplex (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) (t : OmT D c W0 n → ∀ i, Matrix (Fin (P.rk i)) (Fin (P.rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞))
      (ht : ∀ ω, IsChain P.d (t ω)), SpecAtL W0 πU n 𝔞 P t ht) →
  ∃ C : Cx D c (RamifiedHeckeFunction D c W0), ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), IsOpenLevelIdeal n 𝔞 → C.SpecAt W0 πU n 𝔞

def InterpolatingComplexOfLocalModels : Prop := LocalMinimalModelExists → LimitOfLocalMinimalModels → InterpolatingComplexExists
def LocalMinimalModelOfFiniteness : Prop := OpsIn2 → GalStabIn → ArtinGalois.ParahoricJacquetModule.InvertiblePartIsoJacquet → OpenFin → FinCc → LocalMinimalModelExists
def LimitModelOfCompleteness : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin → FinCc → LimitOfLocalMinimalModels
end ArtinGalois.Fam
