import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.UniformLevel
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
def LevDownM : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)), D.Neat → D.LevelSupportedAwayFromP →
  C.Spec2 W0 → ∀ πU, (∀ w, IsUnif (D := D) (πU w)) → ∀ (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)), IsOpenLevelIdeal n 𝔞 → ∀ cc, 1 ≤ cc →
    MatchT W0 C πU n 𝔞 (cc + 1) → MatchT W0 C πU n 𝔞 cc
def UniformLevelOfLevelLowering : Prop := OpsIn2 → LevDownM → UniformLevelOperators
end ArtinGalois.Fam
