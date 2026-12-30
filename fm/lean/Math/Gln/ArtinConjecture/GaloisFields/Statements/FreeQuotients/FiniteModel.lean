import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.RetractData
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.LevelLoweringOperators
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam

def matrixComplexBaseChange {S : Type} [CommRing S] (rk : ℕ → ℕ) (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) S)
    (dd : ∀ i, d (i + 1) * d i = 0) {A : Type} [CommRing A] (f : S →+* A) : CochainComplex (ModuleCat A) ℕ :=
  toCC rk (fun i => (d i).map f) (fun i => by rw [← Matrix.map_mul, dd i, Matrix.map_zero _ (map_zero f)])

section fm
variable {B : Base} {D : Datum B} {c : Coef B}

def IsReductionOfBaseChange {n : ℕ} {S : Type} [CommRing S] {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) S}
    {dd : ∀ i, d (i + 1) * d i = 0} {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) (f𝔞 : S →+* LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
    (f𝔟 : S →+* LevelWeightDiamondAlgebra D c n ⧸ 𝔟) (q : ℕ) (x' : (matrixComplexBaseChange rk d dd f𝔟).X q) (x : (matrixComplexBaseChange rk d dd f𝔞).X q) : Prop :=
  ∀ i, (x' : Fin (rk q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔟) i = levelQuotientReduction₂ h ((x : Fin (rk q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔞) i)

variable (D c)
def TwAt (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ) : Prop :=
  TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => inverseNebentypus D c n 𝔞 u.1)

structure FinMod (W0 : BasicWeightData D) (n j cc : ℕ) where
  rk : ℕ → ℕ
  d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) (LevelWeightDiamondAlgebra D c n ⧸ aFree D c n j)
  dd : ∀ i, d (i + 1) * d i = 0
  a : ∀ (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (h : aFree D c n j ≤ 𝔞),
    matrixComplexBaseChange rk d dd (Ideal.Quotient.factor h) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)
  b : ∀ (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (h : aFree D c n j ≤ 𝔞),
    LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ matrixComplexBaseChange rk d dd (Ideal.Quotient.factor h)
  ab : ∀ 𝔞 h, Nonempty (Homotopy (a 𝔞 h ≫ b 𝔞 h) (𝟙 _))
  ba : ∀ 𝔞 h, Nonempty (Homotopy (b 𝔞 h ≫ a 𝔞 h) (𝟙 _))
  ra : ∀ (𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)) (h𝔞 : aFree D c n j ≤ 𝔞) (h : 𝔞 ≤ 𝔟) (q : ℕ) x' x,
    IsReductionOfBaseChange (rk := rk) (d := d) (dd := dd) h (Ideal.Quotient.factor h𝔞) (Ideal.Quotient.factor (h𝔞.trans h)) q x' x →
    IsCochainReduction W0 cc h q (((a 𝔟 (h𝔞.trans h)).f q).hom x') (((a 𝔞 h𝔞).f q).hom x)
  rb : ∀ (𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)) (h𝔞 : aFree D c n j ≤ 𝔞) (h : 𝔞 ≤ 𝔟) (q : ℕ) y' y, IsCochainReduction W0 cc h q y' y →
    IsReductionOfBaseChange (rk := rk) (d := d) (dd := dd) h (Ideal.Quotient.factor h𝔞) (Ideal.Quotient.factor (h𝔞.trans h)) q
      (((b 𝔟 (h𝔞.trans h)).f q).hom y') (((b 𝔞 h𝔞).f q).hom y)

def CcModelIn : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n j cc : ℕ), 1 ≤ cc →
  HasTorsionFreeLocalFactor (LevelSubgroup D n cc) → TwAt D c W0 n (aFree D c n j) cc → Nonempty (FinMod D c W0 n j cc)

variable {D c}
abbrev FinMod.cx {W0 : BasicWeightData D} {n j cc : ℕ} (F : FinMod D c W0 n j cc) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n))
    (h : aFree D c n j ≤ 𝔞) : CochainComplex (ModuleCat (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) ℕ :=
  matrixComplexBaseChange F.rk F.d F.dd (Ideal.Quotient.factor h)

structure FiniteModelRetractData {W0 : BasicWeightData D} {n j cc : ℕ} (F : FinMod D c W0 n j cc) (C : Cx D c (RamifiedHeckeFunction D c W0))
    (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (h : aFree D c n j ≤ 𝔞) : Type where
  i : C.base n (Ideal.Quotient.mk 𝔞) ⟶ F.cx 𝔞 h
  r : F.cx 𝔞 h ⟶ C.base n (Ideal.Quotient.mk 𝔞)
  h : Homotopy (i ≫ r) (𝟙 _)

variable {W0 : BasicWeightData D} {n j cc : ℕ} {F : FinMod D c W0 n j cc} {C : Cx D c (RamifiedHeckeFunction D c W0)}

def FiniteModelRetractData.TopAll {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {h𝔞 : aFree D c n j ≤ 𝔞} (e : FiniteModelRetractData F C 𝔞 h𝔞) : Prop :=
  ∀ (w : PlaceOutsideLevel D n) (kk : Fin D.N)
    (ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)),
    IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (kk.val + 1) ψ →
    Nonempty (Homotopy (C.opA n 𝔞 _ (C.opT_isChain n (T D c n w (kk.val + 1))) ≫ e.i)
      (e.i ≫ F.a 𝔞 h𝔞 ≫ cochainMapOfHom D ψ ≫ F.b 𝔞 h𝔞))

def FiniteModelRetractData.CommutesWithReducedHeckeOperators {k : ℕ} (e : FiniteModelRetractData F C (aK D c n j k) (freeIdeal_le_indexedIdeal D c n j k)) : Prop :=
  ∀ (w : PlaceOutsideLevel D n) (kk : Fin D.N)
    (ψ0 : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc))
    (ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aK D c n j k) cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aK D c n j k) cc)),
    IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) w.1 (kk.val + 1) ψ0 →
    IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aK D c n j k) cc) w.1 (kk.val + 1) ψ →
    (∀ q y' y, IsCochainReduction W0 cc (freeIdeal_le_indexedIdeal D c n j k) q y' y →
      IsCochainReduction W0 cc (freeIdeal_le_indexedIdeal D c n j k) q (((cochainMapOfHom D ψ).f q).hom y') (((cochainMapOfHom D ψ0).f q).hom y)) →
    Nonempty (Homotopy (C.opA n (aK D c n j k) _ (C.opT_isChain n (T D c n w (kk.val + 1))) ≫ e.i)
      (e.i ≫ F.a _ (freeIdeal_le_indexedIdeal D c n j k) ≫ cochainMapOfHom D ψ ≫ F.b _ (freeIdeal_le_indexedIdeal D c n j k)))

def FiniteModelRetractData.RedTo {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} {h𝔞 : aFree D c n j ≤ 𝔞} (h : 𝔞 ≤ 𝔟) (e : FiniteModelRetractData F C 𝔟 (h𝔞.trans h))
    (e' : FiniteModelRetractData F C 𝔞 h𝔞) : Prop :=
  (∀ q x' x, IsChainReduction C h q x' x → IsReductionOfBaseChange (rk := F.rk) (d := F.d) (dd := F.dd) h (Ideal.Quotient.factor h𝔞)
    (Ideal.Quotient.factor (h𝔞.trans h)) q ((e.i.f q).hom x') ((e'.i.f q).hom x)) ∧
  (∀ q y' y, IsReductionOfBaseChange (rk := F.rk) (d := F.d) (dd := F.dd) h (Ideal.Quotient.factor h𝔞)
    (Ideal.Quotient.factor (h𝔞.trans h)) q y' y → IsChainReduction C h q ((e.r.f q).hom y') ((e'.r.f q).hom y)) ∧
  (∀ q q' x' x, IsChainReduction C h q x' x → IsChainReduction C h q' ((e.h.hom q q').hom x') ((e'.h.hom q q').hom x))
end fm

def TwLim : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n j cc : ℕ),
  (∀ k, TwAt D c W0 n (aK D c n j k) cc) → TwAt D c W0 n (aFree D c n j) cc

def LimTopW : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n j cc : ℕ) (w : PlaceOutsideLevel D n) (kk : Fin D.N)
  (ψ0 : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc)),
  TwAt D c W0 n (aFree D c n j) cc →
  IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) w.1 (kk.val + 1) ψ0 →
  ∃ ψ : ∀ k, FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aK D c n j k) cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aK D c n j k) cc),
    (∀ k, IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aK D c n j k) cc) w.1 (kk.val + 1) (ψ k)) ∧
    (∀ k q y' y, IsCochainReduction W0 cc (aK_succ_le_aK D c n j k) q y' y →
      IsCochainReduction W0 cc (aK_succ_le_aK D c n j k) q (((cochainMapOfHom D (ψ k)).f q).hom y') (((cochainMapOfHom D (ψ (k + 1))).f q).hom y)) ∧
    ∀ k q y' y, IsCochainReduction W0 cc (freeIdeal_le_indexedIdeal D c n j k) q y' y →
      IsCochainReduction W0 cc (freeIdeal_le_indexedIdeal D c n j k) q (((cochainMapOfHom D (ψ k)).f q).hom y') (((cochainMapOfHom D ψ0).f q).hom y)

def ToFin : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) (n j cc : ℕ)
  (F : FinMod D c W0 n j cc) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (h : aFree D c n j ≤ 𝔞), Nonempty (HomotopyRetractData D c W0 C n 𝔞 cc) →
  ∃ e : FiniteModelRetractData F C 𝔞 h, e.TopAll

def RetFFin : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) (n j cc : ℕ)
  (F : FinMod D c W0 n j cc) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (h : aFree D c n j ≤ 𝔞), Finite (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) →
  Finite (FiniteModelRetractData F C 𝔞 h) ∧ ∀ f g : C.base n (Ideal.Quotient.mk 𝔞) ⟶ F.cx 𝔞 h, Finite (Homotopy f g)

def RetFRed : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) (n j cc : ℕ)
  (F : FinMod D c W0 n j cc) (𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)) (h𝔞 : aFree D c n j ≤ 𝔞) (h : 𝔞 ≤ 𝔟) (e' : FiniteModelRetractData F C 𝔞 h𝔞),
  ∃ e : FiniteModelRetractData F C 𝔟 (h𝔞.trans h), e.RedTo h e'

def HomotopyReducesModIdeal : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) (n j cc : ℕ)
  (F : FinMod D c W0 n j cc) (𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)) (h𝔞 : aFree D c n j ≤ 𝔞) (h : 𝔞 ≤ 𝔟)
  (f g : C.base n (Ideal.Quotient.mk 𝔞) ⟶ F.cx 𝔞 h𝔞) (f' g' : C.base n (Ideal.Quotient.mk 𝔟) ⟶ F.cx 𝔟 (h𝔞.trans h)),
  (∀ q x' x, IsChainReduction C h q x' x → IsReductionOfBaseChange (rk := F.rk) (d := F.d) (dd := F.dd) h (Ideal.Quotient.factor h𝔞)
    (Ideal.Quotient.factor (h𝔞.trans h)) q ((f'.f q).hom x') ((f.f q).hom x)) →
  (∀ q x' x, IsChainReduction C h q x' x → IsReductionOfBaseChange (rk := F.rk) (d := F.d) (dd := F.dd) h (Ideal.Quotient.factor h𝔞)
    (Ideal.Quotient.factor (h𝔞.trans h)) q ((g'.f q).hom x') ((g.f q).hom x)) →
  ∀ H : Homotopy f g, ∃ H' : Homotopy f' g', ∀ q q' x' x, IsChainReduction C h q x' x →
    IsReductionOfBaseChange (rk := F.rk) (d := F.d) (dd := F.dd) h (Ideal.Quotient.factor h𝔞) (Ideal.Quotient.factor (h𝔞.trans h)) q'
      ((H'.hom q q').hom x') ((H.hom q q').hom x)

def RedSurj : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n j cc k : ℕ),
  TwAt D c W0 n (aFree D c n j) cc → ∀ (q : ℕ) (y' : (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aK D c n j k) cc)).X q),
  ∃ y, IsCochainReduction W0 cc (freeIdeal_le_indexedIdeal D c n j k) q y' y

def KonigRet : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) (n j cc : ℕ)
  (F : FinMod D c W0 n j cc), TwAt D c W0 n (aFree D c n j) cc →
  (∀ k, ∃ e : FiniteModelRetractData F C (aK D c n j k) (freeIdeal_le_indexedIdeal D c n j k), e.CommutesWithReducedHeckeOperators) →
  ∃ e : ∀ k, FiniteModelRetractData F C (aK D c n j k) (freeIdeal_le_indexedIdeal D c n j k),
    (∀ k, (e k).CommutesWithReducedHeckeOperators) ∧ ∀ k, (e k).RedTo (aK_succ_le_aK D c n j k) (e (k + 1))

def LimRetF : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) (n j cc : ℕ)
  (F : FinMod D c W0 n j cc) (e : ∀ k, FiniteModelRetractData F C (aK D c n j k) (freeIdeal_le_indexedIdeal D c n j k)),
  (∀ k, (e k).RedTo (aK_succ_le_aK D c n j k) (e (k + 1))) →
  ∃ e0 : FiniteModelRetractData F C (aFree D c n j) le_rfl, ∀ k, (e k).RedTo (freeIdeal_le_indexedIdeal D c n j k) e0

def KonigTop : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) (n j cc : ℕ)
  (F : FinMod D c W0 n j cc) (e : ∀ k, FiniteModelRetractData F C (aK D c n j k) (freeIdeal_le_indexedIdeal D c n j k))
  (e0 : FiniteModelRetractData F C (aFree D c n j) le_rfl), TwAt D c W0 n (aFree D c n j) cc →
  (∀ k, (e k).CommutesWithReducedHeckeOperators) → (∀ k, (e k).RedTo (aK_succ_le_aK D c n j k) (e (k + 1))) →
  (∀ k, (e k).RedTo (freeIdeal_le_indexedIdeal D c n j k) e0) → e0.TopAll

def RetractsAtAllLargeLevels : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n j : ℕ), ∃ c1 : ℕ, ∀ cc, c1 ≤ cc → ∀ k, Nonempty (HomotopyRetractData D c W0 C n (aK D c n j k) cc)

def HeckeMatchingAtPowerIdeals : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n j : ℕ),
  ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
    ∃ c1 : ℕ, ∀ cc, c1 ≤ cc → ∀ k, MatchT W0 C πU n (aK D c n j k) cc

def RetOfMatchT : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0))
  (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K), (∀ w, IsUnif (D := D) (πU w)) →
  D.Neat → D.LevelSupportedAwayFromP → ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ), 1 ≤ cc → IsOpenLevelIdeal n 𝔞 → OpHyp D c W0 n 𝔞 cc →
    MatchT W0 C πU n 𝔞 cc → Nonempty (HomotopyRetractData D c W0 C n 𝔞 cc)

def SpecFreeN5 : Prop := CcModelIn → RetractsAtAllLargeLevels → OpsIn2 → OpUnif → TwLim → ToFin → KonigRet → LimRetF → KonigTop →
  SpecFree
def RetractsAtLargeLevelsOfMatching : Prop := HeckeMatchingAtPowerIdeals → RetOfMatchT → OpUnif → AugmentedPowerIdealsOpen → RetractsAtAllLargeLevels
def HeckeMatchingOfLevelLowering : Prop := LevDownM2 → OpUnif → AugmentedPowerIdealsOpen → OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin → HeckeMatchingAtPowerIdeals
def RetractOfHeckeMatchingCriterion : Prop := OpsIn2 → (∀ B : Base, DescendedLatticeFreeSpanning (B := B)) → IwasawaCompleteForOpenIdeals → OpenFin → GalStabIn → UOperatorUniformizerChange → RnComm → RetOfMatchT
def KonigRetN : Prop := RetFFin → RetFRed → HomotopyReducesModIdeal → RedSurj → LimTopW → AugmentedPowerIdealsOpen → OpenFin → KonigRet
def KonigTopN : Prop := RetFFin → HomotopyReducesModIdeal → LimTopW → LimRing → AugmentedPowerIdealsOpen → OpenFin → KonigTop
def LimitRetractOfLimitRing : Prop := LimRing → LimRetF
def TwLimN : Prop := LimInter → LimRing → TwLim
end ArtinGalois.Fam
