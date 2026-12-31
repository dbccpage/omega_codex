import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.Complexes
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.PositiveMonoid
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
variable {B : Base} {D : Datum B} {c : Coef B}
def IsOpenLevelIdeal (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) : Prop :=
  (∃ k, (B.p : LevelWeightDiamondAlgebra D c n) ^ k ∈ 𝔞) ∧ ∃ k, (RingHom.ker (levelAlgebraAugmentation D c n)) ^ k ≤ 𝔞
def Cx.opA {H : Type} (C : Cx D c H) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (t : ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n))
    (ht : IsChain (C.d n) t) : C.base n (Ideal.Quotient.mk 𝔞) ⟶ C.base n (Ideal.Quotient.mk 𝔞) :=
  toCCHom _ _ _ (fun j => (t j).map (Ideal.Quotient.mk 𝔞)) (by intro j; have := ht j; simp only [← Matrix.map_mul, this])
set_option maxHeartbeats 1000000 in
def Cx.Spec (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) : Prop :=
  ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
  ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), IsOpenLevelIdeal n 𝔞 → ∃ c0 : ℕ, ∀ cc, c0 ≤ cc →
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
      (∀ w i, i ≤ B.b + 1 → IsPositiveDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) (ψP w i)) →
      (∀ w i, i ≤ B.b → IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 i (positiveMonoidAction D c W0 n 𝔞) (ψM w i)) →
      (∀ γ (hγ : GalK D γ) (hγ' : GalK D γ⁻¹), IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' (ψG γ hγ')) →
      Matches (C.base n (Ideal.Quotient.mk 𝔞)) (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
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
        ((PlaceOutsideLevel D n × Fin D.N) ⊕ PlaceOutsideLevel D n ⊕ RamifiedHeckeFunction D c W0 ⊕ {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} ⊕
          ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Bool × ℕ) ⊕ {γ : DworkFamily.St.AbsGaloisRat // GalK D γ ∧ GalK D γ⁻¹})
        (fun ω => match ω with
          | Sum.inl (w, i) => C.opA n 𝔞 _ (C.opT_isChain n (T D c n w (i.val + 1)))
          | Sum.inr (Sum.inl w) => C.opA n 𝔞 _ (C.opT_isChain n (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w))))
          | Sum.inr (Sum.inr (Sum.inl h)) => C.opA n 𝔞 _ (C.opHc n h)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inl w))) => C.opA n 𝔞 _ (C.opU_isChain n w.1)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, pl, j))))) => C.opA n 𝔞 _ (C.opLc n w.1 pl j)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr γ)))) => C.opA n 𝔞 _ (C.opGc n γ.1))
        (fun ω => match ω with
          | Sum.inl (w, i) => cochainMapOfHom D (ψT w i)
          | Sum.inr (Sum.inl w) => cochainMapOfHom D (ψI w)
          | Sum.inr (Sum.inr (Sum.inl h)) => cochainMapOfHom D (ψH h)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inl w))) => cochainMapOfHom D (ψU w)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, pl, j))))) => cochainMapOfHom D (if pl then ψP w j else ψM w j)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr γ)))) => galMapI D c W0 n 𝔞 cc γ.1 γ.2.2 (ψG γ.1 γ.2.2))
end ArtinGalois.Fam
