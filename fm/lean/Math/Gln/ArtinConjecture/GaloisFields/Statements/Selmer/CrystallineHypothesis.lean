import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.CountingLemmas
set_option autoImplicit false
open scoped Matrix Classical
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp ArtinGalois.Sel ArtinGalois.Data
namespace ArtinGalois.Sel

def R0Crys : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁,
  ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ → ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
    CrysAt d9.F P (push (toPadicAlgClosure S.E) r₀) ∧
    ∀ j, DworkFamily.St.Ind j P → ∀ γ, DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j d9.F P) (DworkFamily.St.pullbackToLocalGalois j (push (toPadicAlgClosure S.E) r₀)) γ (stepWeights d3.b d4.κ)

def SelmerVanishingOfCrystalline : Prop := R0Crys → S_zero2
end ArtinGalois.Sel
