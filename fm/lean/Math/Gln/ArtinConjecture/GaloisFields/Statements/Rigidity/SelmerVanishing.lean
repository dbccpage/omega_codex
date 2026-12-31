import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.ConditionalHypotheses

set_option autoImplicit false

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3
open ArtinSoluble.Main (Cond ImpLarge)
noncomputable section
namespace ArtinGaloisProofs.SelmerVanishingRigidity

def AdjointSelmerVanishes (C : Cond) : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3)
  (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8), C _ _ _ _ _ _ _ _ d8 → Emb d3 →
  ∃ E₀ : Cf p, FiniteDimensional ℚ_[p] E₀ ∧
  ∀ (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁, E₀ ≤ S.E → ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ →
  ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) → (∀ m, (Q m).Ok p m d9.F) →
  (∀ᶠ m in Filter.atTop, S.Full (Q m).φ) →
  ∀ ρ : Rep p (DualNumber S.E), IsTwistedGroupHom (chi S.δ) (Gal d9.F) ρ →
    ContinuousOn (fun g => (ρ g).val.map fun x => ((x.snd : S.E) : Ql p)) (Gal d9.F) →
    (∀ g ∈ Gal d9.F, (ρ g).val.map TrivSqZeroExt.fst = (r₀ g).val.map fun o => (⟨o, o.2.1⟩ : S.E)) →
    UnrOff S.δ d9.F (fun P => (p : Zb) ∈ P) ρ →
    (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → CrysAAt S.E (DualNumber S.E) d9.F P ρ) →
    ∃ X : GL (Fin p) (DualNumber S.E), X.val.map TrivSqZeroExt.fst = 1 ∧ ∀ g ∈ Gal d9.F,
      (ρ g).val = X.val * (r₀ g).val.map (fun o => algebraMap S.E (DualNumber S.E) ⟨o, o.2.1⟩) * (th (chi S.δ g) X⁻¹).val

end ArtinGaloisProofs.SelmerVanishingRigidity
