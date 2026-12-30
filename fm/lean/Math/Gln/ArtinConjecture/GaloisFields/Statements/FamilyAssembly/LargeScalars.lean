import Mathlib
import Gln.ArtinConjecture.SolubleLayers.Main.LargeScalars

set_option autoImplicit false

open scoped Classical
open ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.Lift
open ArtinSoluble.Main (Cond Data Middle MiddleAt FamilyTheorems ImpLarge)
noncomputable section
namespace ArtinGalois.LargeScalars

def DataEx : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (d11 : ReflectionTowerDatum d10),
  (∀ x, ArtinSoluble.Qb.toC x = d3.ι (d3.j x)) → ∃ (B : ArtinGalois.Fam.Base) (Δ : Data B), B.p = p ∧ Δ.d1 = d1 ∧ HEq Δ.d2 d2 ∧
    HEq Δ.d3 d3 ∧ HEq Δ.d4 d4 ∧ HEq Δ.d5 d5 ∧ HEq Δ.d6 d6 ∧ HEq Δ.d7 d7 ∧ HEq Δ.d8 d8 ∧ HEq Δ.d9 d9 ∧ HEq Δ.d10 d10 ∧
    HEq Δ.d11 d11
def LargeEx : Prop := FamilyTheorems → ∀ (B : ArtinGalois.Fam.Base) (d1 : I1) (d2 : I2 d1) (d3 : I3 B.p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8), (∀ x, ArtinSoluble.Qb.toC x = d3.ι (d3.j x)) →
  ∃ E₀ : IntermediateField ℚ_[B.p] (DworkFamily.St.Ql B.p), FiniteDimensional ℚ_[B.p] E₀ ∧
    ∀ Δ : Data B, Δ.d1 = d1 → HEq Δ.d2 d2 → HEq Δ.d3 d3 → HEq Δ.d4 d4 → HEq Δ.d5 d5 → HEq Δ.d6 d6 → HEq Δ.d7 d7 →
      HEq Δ.d8 d8 → HEq Δ.d9 d9 → ∀ c : ArtinGalois.Fam.Coef B, E₀ ≤ c.Ep → Δ.Large c
def ImpAt : Prop := ∀ (B : ArtinGalois.Fam.Base) (Δ : Data B), FamilyTheorems → MiddleAt Δ → ∀ c : ArtinGalois.Fam.Coef B, Δ.Large c →
  ∀ (S : NewtonLiftingData B.p) x₀ x₁ r₀ r₁, c.Ep ≤ S.E → ArtinGalois.BMid.AtData Δ.d10 S x₀ x₁ r₀ r₁ →
  ∀ (Q : ℕ → FrobeniusTameData Δ.d11.gs), (∀ m g, (Q m).P g = Δ.d11.q g m) → (∀ m, (Q m).Ok B.p m Δ.d9.F) →
  ∃ Gm : Germ S.E Δ.d11.gs, Imp Δ.d9 S r₀ Q Gm ∧
    ∀ (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ Δ.d2.k ⊔ Δ.d9.F)], Δ.d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 Δ.d1.L →
      ImpF2 Δ.d8 Δ.d9 S.E Gm K0
def LargeScalarsImplication : Prop := DataEx → LargeEx → ImpAt → ∀ C : Cond, FamilyTheorems → Middle C → ImpLarge C

end ArtinGalois.LargeScalars
