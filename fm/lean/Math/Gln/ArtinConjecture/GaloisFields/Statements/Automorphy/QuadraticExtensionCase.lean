import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.UnramifiedCompatibility
import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.AnticyclotomicExtension

set_option autoImplicit false

open scoped Classical NumberField
open ArtinGalois.Data ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes10
open ArtinSoluble.Main (Cond)
noncomputable section
namespace ArtinGalois.BNodes31

def IsAdjoinSqrtPrime (d1 : I1) : Prop := ∃ (L1 : DworkFamily.St.Fld) (l3 : ℕ), ArtinGalois.BNodes16.L3 d1 L1 l3
def SeedsExistQuadraticExtension (k0 : ℕ → ℕ) (C : Cond) : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3)
  (d5 : I5 d4), IsAdjoinSqrtPrime d1 → k0 p ≤ d4.κ → ∃ d6 : I6 d5, ∀ d7 : I7 d6, ∃ d8 : I8 d7, C _ _ _ _ _ _ _ _ d8
def TheoremB0_1kL (k0 : ℕ → ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3)
  (K0 : DworkFamily.St.Fld), IsAdjoinSqrtPrime d1 → k0 p ≤ d4.κ → Emb d3 → d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 d1.L → ∀ [NumberField ↥(K0 ⊔ d2.k')],
  ∃ S : RamanujanSelberg.RealIsobaricSum ↥(K0 ⊔ d2.k'), ∀ (P : Ideal DworkFamily.St.Zb) (v : RamanujanSelberg.Pl ↥(K0 ⊔ d2.k')), P.IsMaximal → (p : DworkFamily.St.Zb) ∉ P →
    v.asIdeal = P.under (𝓞 ↥(K0 ⊔ d2.k')) →
    (∀ l : ℕ, l.Prime → (l : DworkFamily.St.Zb) ∈ P → UnrIn (d1.L ⊔ d2.k') l ∧
      ∀ w : RamanujanSelberg.Pl d2.k, (l : 𝓞 d2.k) ∈ w.asIdeal → ArtinGalois.Aut.Unr w d4.f.φ) →
    ArtinGalois.Aut.Matches d3.ι S d4.r P v
def LinkTheoremQuadraticExtension : Prop := ∀ (k0 : ℕ → ℕ) (C : Cond), ArtinGalois.BEnd.LemmaB9_1 → DataExist → SeedsExistQuadraticExtension k0 C → ArtinGalois.BMid.SetupLarge →
  RegularReciprocity.St.LocalComponentsWellDefined → I6ClaimsAll → PropB8_3L (ConditionConjunction (WeightLowerBound k0) C) → TheoremB0_1kL k0
def MainExistenceQuadraticExtension : Prop := ∀ k0 : ℕ → ℕ, TheoremB0_1kL k0 → ArtinGalois.BEx.TheoremB0_2V → ArtinGalois.AutomorphyLiftingGlobalData.FloorFin → DataExist → I3EmbEx →
  ArtinGalois.BNodes2.InfinitelyManyPrimesOfChebotarev → CharactersWithLocalConditions.Chebotarev → ArtinGalois.TopN.SatRec → ArtinGalois.TopN.LocExists →
  (∀ d1 : I1, ∀ d2 : I2 d1, d2.Claims) → ArtinGalois.BEnd.QuadraticCompositumIsBaseField → RegularReciprocity.St.LocalComponentsWellDefined → ArtinGalois.BEnd.TheoremB0_3'

end ArtinGalois.BNodes31
