import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.CompatibleSystems
set_option autoImplicit false

open CategoryTheory
open scoped Classical
noncomputable section

namespace ArtinGalois.Fam

variable {B : Base} {D : Datum B} {c : Coef B}

structure HomotopyRetractData (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n))
    (cc : ℕ) : Type where
  i : C.base n (Ideal.Quotient.mk 𝔞) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)
  r : LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ C.base n (Ideal.Quotient.mk 𝔞)
  h : Homotopy (i ≫ r) (𝟙 _)
  t : ∀ (w : PlaceOutsideLevel D n) (k : Fin D.N) (ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶
      FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)),
    IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (k.val + 1) ψ →
    Homotopy (C.opA n 𝔞 _ (C.opT_isChain n (T D c n w (k.val + 1))) ≫ i) (i ≫ cochainMapOfHom D ψ)

def RedTo {W0 : BasicWeightData D} {C : Cx D c (RamifiedHeckeFunction D c W0)} {n : ℕ} {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) {cc : ℕ}
    (d : HomotopyRetractData D c W0 C n 𝔟 cc) (d' : HomotopyRetractData D c W0 C n 𝔞 cc) : Prop :=
  (∀ q x' x, IsChainReduction C h q x' x → IsCochainReduction W0 cc h q ((d.i.f q).hom x') ((d'.i.f q).hom x)) ∧
  (∀ q y' y, IsCochainReduction W0 cc h q y' y → IsChainReduction C h q ((d.r.f q).hom y') ((d'.r.f q).hom y)) ∧
  (∀ q q' x' x, IsChainReduction C h q x' x → IsChainReduction C h q' ((d.h.hom q q').hom x') ((d'.h.hom q q').hom x)) ∧
  ∀ w kk ψ ψ' (hψ : IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc) w.1 (kk.val + 1) ψ)
    (hψ' : IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (kk.val + 1) ψ'),
    (∀ q y' y, IsCochainReduction W0 cc h q y' y → IsCochainReduction W0 cc h q (((cochainMapOfHom D ψ).f q).hom y') (((cochainMapOfHom D ψ').f q).hom y)) →
    ∀ q q' x' x, IsChainReduction C h q x' x →
      IsCochainReduction W0 cc h q' (((d.t w kk ψ hψ).hom q q').hom x') (((d'.t w kk ψ' hψ').hom q q').hom x)

def SpecOpenC : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n j : ℕ), ∃ cc : ℕ, CompSys D c W0 C n j cc

def SpecOpenD : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n j : ℕ), ∃ cc : ℕ, ∀ k, Nonempty (HomotopyRetractData D c W0 C n (aK D c n j k) cc)

def LiftStep : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n j cc k : ℕ) (d : HomotopyRetractData D c W0 C n (aK D c n j k) cc),
    Nonempty (HomotopyRetractData D c W0 C n (aK D c n j (k + 1)) cc) →
    ∃ d' : HomotopyRetractData D c W0 C n (aK D c n j (k + 1)) cc, RedTo (aK_succ_le_aK D c n j k) d d'



variable {B : Base} {D : Datum B} {c : Coef B}
set_option maxHeartbeats 1000000 in
def Cx.MatchAt (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K)
    (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) : Prop :=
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
          ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 2)) ⊕ ({w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} × Fin (B.b + 1)) ⊕
          {γ : DworkFamily.St.AbsGaloisRat // GalK D γ ∧ GalK D γ⁻¹})
        (fun ω => match ω with
          | Sum.inl (w, i) => C.opA n 𝔞 _ (C.opT_isChain n (T D c n w (i.val + 1)))
          | Sum.inr (Sum.inl w) => C.opA n 𝔞 _ (C.opT_isChain n (AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w))))
          | Sum.inr (Sum.inr (Sum.inl h)) => C.opA n 𝔞 _ (C.opHc n h)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inl w))) => C.opA n 𝔞 _ (C.opU_isChain n w.1)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, j))))) => C.opA n 𝔞 _ (C.opLc n w.1 true j.val)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, j)))))) => C.opA n 𝔞 _ (C.opLc n w.1 false j.val)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr γ))))) => C.opA n 𝔞 _ (C.opGc n γ.1))
        (fun ω => match ω with
          | Sum.inl (w, i) => cochainMapOfHom D (ψT w i)
          | Sum.inr (Sum.inl w) => cochainMapOfHom D (ψI w)
          | Sum.inr (Sum.inr (Sum.inl h)) => cochainMapOfHom D (ψH h)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inl w))) => cochainMapOfHom D (ψU w)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, j))))) => cochainMapOfHom D (ψP w j.val)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (w, j)))))) => cochainMapOfHom D (ψM w j.val)
          | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr γ))))) => galMapI D c W0 n 𝔞 cc γ.1 γ.2.2 (ψG γ.1 γ.2.2))

def LevMatch : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0))
  (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K), (∀ w, IsUnif (D := D) (πU w)) →
  ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ), IsOpenLevelIdeal n 𝔞 → OpHyp D c W0 n 𝔞 cc → OpHyp D c W0 n 𝔞 (cc + 1) →
    C.MatchAt W0 πU n 𝔞 (cc + 1) → C.MatchAt W0 πU n 𝔞 cc

theorem Cx.spec2_iff (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) : C.Spec2 W0 ↔
    ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
      ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), IsOpenLevelIdeal n 𝔞 → ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → C.MatchAt W0 πU n 𝔞 cc := Iff.rfl



def AugmentedPowerIdealsOpen : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (n j k : ℕ), IsOpenLevelIdeal n (aK D c n j k)
def OpUnif : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n j : ℕ),
  ∃ c1 : ℕ, ∀ k cc, c1 ≤ cc → OpHyp D c W0 n (aK D c n j k) cc
def RetOfMatch : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0))
  (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K), (∀ w, IsUnif (D := D) (πU w)) →
  D.Neat → D.LevelSupportedAwayFromP → ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ), IsOpenLevelIdeal n 𝔞 → OpHyp D c W0 n 𝔞 cc →
    C.MatchAt W0 πU n 𝔞 cc → Nonempty (HomotopyRetractData D c W0 C n 𝔞 cc)

def CompatibleRetractsOfLifting : Prop := SpecOpenD → LiftStep → SpecOpenC
def RetractDataOfMatching : Prop := RetOfMatch → LevMatch → AugmentedPowerIdealsOpen → OpUnif → SpecOpenD
def SpecFreeN3 : Prop := SpecOpenC → FreeLimC → SpecFree
def RetOfMatchN : Prop := OpsIn2 → (∀ B : Base, DescendedLatticeFreeSpanning (B := B)) → IwasawaCompleteForOpenIdeals → OpenFin → GalStabIn → UOperatorUniformizerChange → RnComm → RetOfMatch
def LiftStepN : Prop := OpsIn2 → OpenFin → LiftStep
end ArtinGalois.Fam
