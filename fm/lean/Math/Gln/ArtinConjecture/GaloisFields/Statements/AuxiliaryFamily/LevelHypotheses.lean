import Gln.ArtinConjecture.GaloisFields.Statements.AuxiliaryFamily.Defs
set_option autoImplicit false
open CategoryTheory Matrix ArtinGalois.Fam
namespace ArtinGalois.ZZ
def SpecFree2 : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n j : ℕ), ∃ cc : ℕ, 1 ≤ cc ∧ OpHyp D c W0 n (aFree D c n j) cc ∧
    ∃ (i : C.base n (Ideal.Quotient.mk (aFree D c n j)) ⟶ LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc))
      (r : LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) ⟶ C.base n (Ideal.Quotient.mk (aFree D c n j))),
      Nonempty (Homotopy (i ≫ r) (𝟙 _)) ∧
      ∀ (w : PlaceOutsideLevel D n) (k : Fin D.N), ∃ ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) ⟶
          FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc),
        IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) w.1 (k.val + 1) ψ ∧
        Nonempty (Homotopy (C.opA n (aFree D c n j) _ (C.opT_isChain n (T D c n w (k.val + 1))) ≫ i) (i ≫ cochainMapOfHom D ψ))
def NebentypusSmallLevel : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (n j cc : ℕ), 1 ≤ cc →
  ∃ J' : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)), (∀ w, IsOpen (J' w : Set (GL (Fin D.N) (w.adicCompletion D.K)))) ∧
    ∀ u ∈ LevelSubgroup D n cc, (∀ w, D.LiesAbovePlaceSet₂ (D.P ∪ D.AuxiliaryPlaceSet₂ n) w → atW D w u ∈ J' w) → inverseNebentypus D c n (aFree D c n j) u = 1
def QuotientFreeFinite : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (n j : ℕ),
  Module.Free c.O (LevelWeightDiamondAlgebra D c n ⧸ aFree D c n j) ∧ Module.Finite c.O (LevelWeightDiamondAlgebra D c n ⧸ aFree D c n j)
def NebentypusSmallAndFree : Prop := CoefficientRingProperties → WeightRingProperties → NebentypusSmallLevel ∧ QuotientFreeFinite
def TensoredLevelOfSmallNebentypus : Prop := SpecFree2 → NebentypusSmallLevel → QuotientFreeFinite → TensoredComplexIsLevel
end ArtinGalois.ZZ
