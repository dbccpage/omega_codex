import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.Basic
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.GaloisStableLevels
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
def RetAt {B : Base} (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n))
    (cc : ℕ) : Prop :=
  ∃ (i : C.base n (Ideal.Quotient.mk 𝔞) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
    (r : LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ C.base n (Ideal.Quotient.mk 𝔞)),
    Nonempty (Homotopy (i ≫ r) (𝟙 _)) ∧
    ∀ (w : PlaceOutsideLevel D n) (k : Fin D.N) (ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶
        FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)),
      IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (k.val + 1) ψ →
      Nonempty (Homotopy (C.opA n 𝔞 _ (C.opT_isChain n (T D c n w (k.val + 1))) ≫ i) (i ≫ cochainMapOfHom D ψ))
def aK {B : Base} (D : Datum B) (c : Coef B) (n j k : ℕ) : Ideal (LevelWeightDiamondAlgebra D c n) :=
  aFree D c n j ⊔ Ideal.span {(B.p : LevelWeightDiamondAlgebra D c n) ^ k}
def SpecOpenU : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n j : ℕ), ∃ cc : ℕ, ∀ k : ℕ, RetAt D c W0 C n (aK D c n j k) cc
def FreeLim : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n j cc : ℕ),
    (∀ k : ℕ, RetAt D c W0 C n (aK D c n j k) cc) → RetAt D c W0 C n (aFree D c n j) cc
def SpecFreeN2 : Prop := SpecOpenU → FreeLim → (∀ B : Base, DescendedLatticeFreeSpanning (B := B)) → UOperatorUniformizerChange → RnComm → OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin → SpecFree
end ArtinGalois.Fam
