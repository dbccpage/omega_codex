import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.ConductorBound
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
def LevDownM2 : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ πU : (∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K), (∀ w, IsUnif (D := D) (πU w)) → ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), IsOpenLevelIdeal n 𝔞 → ∀ cc, OpHyp D c W0 n 𝔞 cc → OpHyp D c W0 n 𝔞 (cc + 1) → MatchT W0 C πU n 𝔞 (cc + 1) → MatchT W0 C πU n 𝔞 cc
def UniformLevelOfTwoLevelLowering : Prop := LevDownM2 → OpUnifF → UniformLevelOperators
end ArtinGalois.Fam
