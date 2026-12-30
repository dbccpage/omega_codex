import Gln.ArtinConjecture.GaloisFields.Statements.Families.SimplePoints
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
def PointRankEqLevelRank : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (rk : ℕ → ℕ) (n : ℕ) (L : Type) [Field L] (f : AbstractLevelHeckeAlgebra D c n →+* L),
  rankAtPoint (f.comp (prT D c n)) rk = rk n
def KT2 : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (rk rk' : ℕ → ℕ)
  (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (n : ℕ) (L : Type) [Field L] (f : AbstractLevelHeckeAlgebra D c n →+* L) (a b : ℕ)
  (ha : a < rankAtPoint (f.comp (prT D c n)) rk') (hb : b < rankAtPoint (f.comp (prT D c n)) rk) (ha' : a < rk' n) (hb' : b < rk n),
  matrixFamilyAtPoint (f.comp (prT D c n)) M ⟨a, ha⟩ ⟨b, hb⟩ = f (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (M n ⟨a, ha'⟩ ⟨b, hb'⟩))
def FormPointUnique : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ)
  (f f' : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), IsForm n χ φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f → EvF n χ φ f' → f = f'
end ArtinGalois.Fam
