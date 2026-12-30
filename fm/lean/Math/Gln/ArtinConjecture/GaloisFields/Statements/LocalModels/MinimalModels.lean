import Gln.ArtinConjecture.GaloisFields.Statements.LocalModels.MatrixModels
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
section tr
variable {R : Type} [CommRing R] {X : CochainComplex (ModuleCat R) ℕ} {ι κ Ω : Type}
  {Uops : ι → (X ⟶ X)} {Nops : κ → (X ⟶ X)} {opX : Ω → (X ⟶ X)} {rk rkP : ℕ → ℕ}
  {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R} {dd : ∀ i, d (i + 1) * d i = 0}
  {dP : ∀ i, Matrix (Fin (rkP (i + 1))) (Fin (rkP i)) R} {ddP : ∀ i, dP (i + 1) * dP i = 0}
end tr
variable {B : Base} {D : Datum B} {c : Coef B}
def MinRed : Prop := ∀ (A : Type) [CommRing A] (rk : ℕ → ℕ) (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A)
  (dd : ∀ i, d (i + 1) * d i = 0), (∃ m, ∀ i, m < i → rk i = 0) →
  ∃ (P : MinimalMatrixComplex A) (I : toCC P.rk P.d P.dd ⟶ toCC rk d dd) (Pr : toCC rk d dd ⟶ toCC P.rk P.d P.dd),
    Nonempty (Homotopy (I ≫ Pr) (𝟙 _)) ∧ Nonempty (Homotopy (Pr ≫ I) (𝟙 _))
def SpecAtM (W0 : BasicWeightData D) (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) (n : ℕ)
    (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (rk : ℕ → ℕ) (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞))
    (dd : ∀ i, d (i + 1) * d i = 0)
    (t : OmT D c W0 n → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) (ht : ∀ ω, IsChain d (t ω)) : Prop :=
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
      Matches (toCC rk d dd) (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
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
        (fun ω => toCCHom rk d dd (t ω) (ht ω))
        (fun ω => match ω with
          | Sum.inl (w, i) => cochainMapOfHom D (ψT w i)
          | Sum.inr (Sum.inl w) => cochainMapOfHom D (ψI w)
          | Sum.inr (Sum.inr (Sum.inl h)) => cochainMapOfHom D (ψH h)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inl w))) => cochainMapOfHom D (ψU w)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, j))))) => cochainMapOfHom D (ψP w j.val)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, j)))))) => cochainMapOfHom D (ψM w j.val)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr γ))))) => galMapI D c W0 n 𝔞 cc γ.1 γ.2.2 (ψG γ.1 γ.2.2))
def LocalFiniteModelExists : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
  ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), IsOpenLevelIdeal n 𝔞 →
    ∃ (rk : ℕ → ℕ) (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) (dd : ∀ i, d (i + 1) * d i = 0)
      (_ : ∃ m, ∀ i, m < i → rk i = 0)
      (t : OmT D c W0 n → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) (ht : ∀ ω, IsChain d (t ω)),
      SpecAtM W0 πU n 𝔞 rk d dd t ht
variable {B : Base} {D : Datum B} {c : Coef B}
def SpecAtMc (W0 : BasicWeightData D) (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) (n : ℕ)
    (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (rk : ℕ → ℕ) (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞))
    (dd : ∀ i, d (i + 1) * d i = 0)
    (t : OmT D c W0 n → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) (ht : ∀ ω, IsChain d (t ω)) (cc : ℕ) : Prop :=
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
      Matches (toCC rk d dd) (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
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
        (fun ω => toCCHom rk d dd (t ω) (ht ω))
        (fun ω => match ω with
          | Sum.inl (w, i) => cochainMapOfHom D (ψT w i)
          | Sum.inr (Sum.inl w) => cochainMapOfHom D (ψI w)
          | Sum.inr (Sum.inr (Sum.inl h)) => cochainMapOfHom D (ψH h)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inl w))) => cochainMapOfHom D (ψU w)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, j))))) => cochainMapOfHom D (ψP w j.val)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, j)))))) => cochainMapOfHom D (ψM w j.val)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr γ))))) => galMapI D c W0 n 𝔞 cc γ.1 γ.2.2 (ψG γ.1 γ.2.2))
def FinModelM : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), IsOpenLevelIdeal n 𝔞 → ∃ c1 : ℕ, ∀ cc, c1 ≤ cc →
    ∃ (rk : ℕ → ℕ) (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) (dd : ∀ i, d (i + 1) * d i = 0)
      (_ : ∃ m, ∀ i, m < i → rk i = 0),
      Nonempty (HomotopyEquiv (toCC rk d dd) (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)))
def Sum3 : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
  ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), IsOpenLevelIdeal n 𝔞 → ∃ c1 : ℕ, ∀ cc, c1 ≤ cc →
    ∀ (rk : ℕ → ℕ) (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) (dd : ∀ i, d (i + 1) * d i = 0),
      (∃ m, ∀ i, m < i → rk i = 0) →
      Nonempty (HomotopyEquiv (toCC rk d dd) (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))) →
    ∃ (rk' : ℕ → ℕ) (d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞))
      (dd' : ∀ i, d' (i + 1) * d' i = 0) (_ : ∃ m, ∀ i, m < i → rk' i = 0)
      (t : OmT D c W0 n → ∀ i, Matrix (Fin (rk' i)) (Fin (rk' i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) (ht : ∀ ω, IsChain d' (t ω)),
      SpecAtMc W0 πU n 𝔞 rk' d' dd' t ht cc
def SummandModelIndependentOfLevel : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D), D.Neat → D.LevelSupportedAwayFromP →
  ∀ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) →
  ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), IsOpenLevelIdeal n 𝔞 → ∃ c1 : ℕ, ∀ cc, c1 ≤ cc →
    ∀ (rk : ℕ → ℕ) (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) (dd : ∀ i, d (i + 1) * d i = 0)
      (t : OmT D c W0 n → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) (ht : ∀ ω, IsChain d (t ω)),
      SpecAtMc W0 πU n 𝔞 rk d dd t ht cc → SpecAtMc W0 πU n 𝔞 rk d dd t ht (cc + 1)
def LocalMinimalModelOfReduction : Prop := FinModelM → Sum3 → SummandModelIndependentOfLevel → MinRed → LocalMinimalModelExists
def FiniteModelOfFiniteCochains : Prop := OpsIn2 → OpenFin → FinCc → FinModelM
def Sum3N : Prop := OpsIn2 → GalStabIn → OpenFin → FinCc → Sum3
def LevelComparisonOfInclusion : Prop := OpsIn2 → GalStabIn → LevIncl → FinCc → UCommP → SummandModelIndependentOfLevel
end ArtinGalois.Fam
