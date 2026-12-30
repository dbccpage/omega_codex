import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.FiniteModelFromResolutions
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
def SpecFreeT : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n j : ℕ), ∃ cc : ℕ, 1 ≤ cc ∧ TwAt D c W0 n (aFree D c n j) cc ∧
    ∃ (i : C.base n (Ideal.Quotient.mk (aFree D c n j)) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc))
      (r : LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) ⟶ C.base n (Ideal.Quotient.mk (aFree D c n j))),
      Nonempty (Homotopy (i ≫ r) (𝟙 _)) ∧
      ∀ (w : PlaceOutsideLevel D n) (k : Fin D.N), ∃ ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) ⟶
          FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc),
        IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) w.1 (k.val + 1) ψ ∧
        Nonempty (Homotopy (C.opA n (aFree D c n j) _ (C.opT_isChain n (T D c n w (k.val + 1))) ≫ i) (i ≫ cochainMapOfHom D ψ))

def TopEx : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n j cc : ℕ) (w : PlaceOutsideLevel D n) (k : Fin D.N),
  1 ≤ cc → TwAt D c W0 n (aFree D c n j) cc →
  ∃ ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc),
    IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) w.1 (k.val + 1) ψ

def FreeSpecializationOfFiniteModel : Prop := CcModelIn → RetractsAtAllLargeLevels → OpsIn2 → OpUnif → TwLim → ToFin → KonigRet → LimRetF → KonigTop →
  TopEx → SpecFreeT
def TopExN : Prop := OpsIn2 → LimInter → LimRing → LimCc → TopEx
end ArtinGalois.Fam
