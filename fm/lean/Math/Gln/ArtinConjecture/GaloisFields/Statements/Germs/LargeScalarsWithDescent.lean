import Gln.ArtinConjecture.GaloisFields.Statements.Germs.LargeScalars
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG ArtinGalois.Fam ArtinGalois.IntegralGermMap
open ArtinSoluble.Main (Data MiddleAt FamilyTheorems Ground Cond Middle)
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.LargeScalarFieldGivenDescent

def ExistsLargeScalarFieldOfDescent : Prop := FamilyTheorems → ArtinGalois.Fam.DescentsExistUnique → ∀ (B : ArtinGalois.Fam.Base) (d1 : I1) (d2 : I2 d1) (d3 : I3 B.p d1 d2)
  (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8), (∀ x, ArtinSoluble.Qb.toC x = d3.ι (d3.j x)) →
  ∃ E₀ : IntermediateField ℚ_[B.p] (DworkFamily.St.Ql B.p), FiniteDimensional ℚ_[B.p] E₀ ∧
    ∀ Δ : Data B, Δ.d1 = d1 → HEq Δ.d2 d2 → HEq Δ.d3 d3 → HEq Δ.d4 d4 → HEq Δ.d5 d5 → HEq Δ.d6 d6 → HEq Δ.d7 d7 →
      HEq Δ.d8 d8 → HEq Δ.d9 d9 → ∀ c : ArtinGalois.Fam.Coef B, E₀ ≤ c.Ep → LargeF2 Δ c

def LargeScalarsOfDescentScalarField : Prop := ArtinGalois.LargeScalars.DataEx → ArtinGalois.LargeScalars.LargeEx → ExistsLargeScalarFieldOfDescent → ImpAtC2 →
  ∀ C : Cond, FamilyTheorems → ArtinGalois.Fam.DescentsExistUnique → Middle C → ArtinGalois.BNodes33.ImpLargeC C

end ArtinGalois.LargeScalarFieldGivenDescent
