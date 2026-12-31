import Gln.ArtinConjecture.SolubleLayers.Main.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
namespace ArtinSoluble.Main
open ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.Lift

def ImpLarge (C : Cond) : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8), C _ _ _ _ _ _ _ _ d8 → (∀ x, Qb.toC x = d3.ι (d3.j x)) →
  ∃ E₀ : LocalLiftingRing.Cf p, FiniteDimensional ℚ_[p] E₀ ∧ ∀ (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁, E₀ ≤ S.E →
  ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ → ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) →
  (∀ m, (Q m).Ok p m d9.F) → ∃ Gm : ArtinGalois.BImp.Germ S.E d11.gs, Imp d9 S r₀ Q Gm ∧
    ∀ (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ d2.k ⊔ d9.F)], d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 d1.L → ImpF2 d8 d9 S.E Gm K0

end ArtinSoluble.Main
