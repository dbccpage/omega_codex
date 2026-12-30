import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.ComparisonAndCount
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
def aFree {B : Base} (D : Datum B) (c : Coef B) (n j : ℕ) : Ideal (LevelWeightDiamondAlgebra D c n) :=
  Ideal.span ({x | ∃ g : WeightGroup D, x = algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (ArtinSoluble.Iwasawa.of c.O (g ^ (B.p ^ j))) - 1} ∪
    {x | ∃ d : DiamondGroupModPow D n, x = LevelWeightDiamondAlgebra.of D c (d ^ (B.p ^ j)) - 1})
def SpecFree : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n j : ℕ), ∃ cc : ℕ,
    ∃ (i : C.base n (Ideal.Quotient.mk (aFree D c n j)) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc))
      (r : LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) ⟶ C.base n (Ideal.Quotient.mk (aFree D c n j))),
      Nonempty (Homotopy (i ≫ r) (𝟙 _)) ∧
      ∀ (w : PlaceOutsideLevel D n) (k : Fin D.N) (ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) ⟶
          FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc)),
        IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) w.1 (k.val + 1) ψ →
        Nonempty (Homotopy (C.opA n (aFree D c n j) _ (C.opT_isChain n (T D c n w (k.val + 1))) ≫ i) (i ≫ cochainMapOfHom D ψ))
def SpecFreeN : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin → SpecFree
end ArtinGalois.Fam
