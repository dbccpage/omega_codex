import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.PointExistence

set_option autoImplicit false

open scoped Classical NumberField Polynomial
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.CompletedRingCrystallineJets
open ArtinGaloisProofs.TameLinkPieces (F2Props Rigid)

def HatCore : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁,
  ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ → ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) →
  (∀ m, (Q m).Ok p m d9.F) → Rigid d9 S r₀ d11 Q →
  PropB8_2 d10 → ∀ Gm : Germ S.E d11.gs, Imp d9 S r₀ Q Gm → ∀ ρ, IsLink S x₀ x₁ r₀ r₁ Q ρ →
  ∀ (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ d2.k ⊔ d9.F)], d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 d1.L →
  ∀ (T1 Sr : Type) [CommRing T1] [IsDomain T1] [IsLocalRing T1] [CommRing Sr] (sT : Sr →+* T1) (sO : Sr →+* Gm.O)
    (u : Sr →+* MvPowerSeries d11.gs (OE S.E)) (o : Sr →+* S.E) (t : T1 →+* Gm.O) (H1 : Ideal Zb → T1[X]),
  F2Props d8 d9 S.E Gm K0 T1 Sr sT sO u o t H1 →
  ∃ (Bh : Type) (_ : CommRing Bh) (ι : S.B.R →+* Bh) (h : T1 →+* Bh) (g : Sr →+* S.B.R), Function.Injective ι ∧
    h.comp sT = ι.comp g ∧ (∀ s : Sr, algebraMap S.E (AutomorphyLiftingStatement.Ql p) (o s) = toPadicAlgClosure S.E (x₁ (g s))) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ f₁ f₂ : ℕ,
      DworkFamily.St.qN d9.K P = DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F) P ^ f₁ → DworkFamily.St.qN (d9.K ⊔ d6.Mt) P = DworkFamily.St.qN d9.K P ^ f₂ →
      ∀ φ, DworkFamily.St.IsFrob (d9.K ⊔ d6.Mt) P φ → ((H1 P).map h).Monic ∧
        ∃ M : Matrix (Fin ((H1 P).map h).natDegree) (Fin ((H1 P).map h).natDegree) Bh, M.charpoly = (H1 P).map h ∧
          (M ^ (f₁ * f₂)).charpoly = ((ρ fun _ => φ⁻¹).val.map ι).charpoly

def CharpolyPointOfCompletedRing : Prop := HatCore → ArtinGalois.BNodes34.PointX1

end ArtinGaloisProofs.CompletedRingCrystallineJets
