import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.LevelMatching
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam

def HeckeCosetRepresentatives₂ : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (hh : RamifiedHeckeFunction D c W0),
  ∃ Rs : Finset (FiniteAdelicGL₁₁ D), (∀ x ∈ Rs, hh.h x ≠ 0) ∧ ∀ y, hh.h y ≠ 0 → ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ LocalLevelProductSet D

def GalUp : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ),
  IsOpenLevelIdeal n 𝔞 → OpHyp D c W0 n 𝔞 cc → OpHyp D c W0 n 𝔞 (cc + 1) →
  ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ : GalK D γ) (hγ' : GalK D γ⁻¹)
    (φ : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)),
  IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' φ →
  ∃ φ' : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n (cc + 1)) (coefficientModuleRep D c W0 n 𝔞 (cc + 1))) ⟶
      FuR D (LevelSubgroup D n (cc + 1)) (coefficientModuleRep D c W0 n 𝔞 (cc + 1)),
    IsGalOpI D c W0 n 𝔞 (cc + 1) γ hγ hγ' φ' ∧
    ∀ (f : Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) (f' : Fu D (LevelSubgroup D n (cc + 1)) (coefficientModuleRep D c W0 n 𝔞 (cc + 1))),
      (∀ g, f'.1 g = f.1 g) → ∀ g, (φ'.hom.toLinearMap f').1 g = (φ.hom.toLinearMap f).1 g

def GalUProd : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D)
  (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K), (∀ w, IsUnif (D := D) (πU w)) →
  ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ), IsOpenLevelIdeal n 𝔞 → OpHyp D c W0 n 𝔞 cc →
  ∀ (ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))),
  (∀ w, IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w.1 (πU w) (normalizedActionOnCoefficients D c W0 n 𝔞 w.1 (πU w)) (ψU w)) →
  ∀ (l : List {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}), l.Nodup → (∀ w, w ∈ l) →
  ∀ (γ : DworkFamily.St.AbsGaloisRat) (hγ : GalK D γ) (hγ' : GalK D γ⁻¹)
    (φ : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)),
  IsGalOpI D c W0 n 𝔞 cc γ hγ hγ' φ →
  ∃ ν : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)ˣ, ∀ f : Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc),
    (l.foldr (fun w g => ψU w ≫ g) (𝟙 _)).hom.toLinearMap (φ.hom.toLinearMap f) =
      (ν : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) • φ.hom.toLinearMap ((l.foldr (fun w g => ψU w ≫ g) (𝟙 _)).hom.toLinearMap f)



def LevDownN : Prop := HeckeCosetRepresentatives₂ → GalUp → GalUProd → LevDown
end ArtinGalois.Fam
