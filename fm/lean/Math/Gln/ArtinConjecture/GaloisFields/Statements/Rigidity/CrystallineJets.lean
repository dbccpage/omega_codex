import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.CompletedRing

set_option autoImplicit false

open scoped Classical NumberField Polynomial
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.CompletedRingCrystallineJets

def CrysLink : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁,
  ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ → ∀ (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs), (∀ m g, (Q m).P g = d11.q g m) →
  (∀ m, (Q m).Ok p m d9.F) → ∀ ρ, IsLink S x₀ x₁ r₀ r₁ Q ρ →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → IsCrystallineArtinianQuotients S.E S.B.R d9.F P (fun g => ρ fun _ => g)

def HatJets : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Cf p) (B : CompleteNoetherianLocalAlgebra E) (x₀ x₁ : B.R →ₐ[OE E] OE E), IsDomain B.R →
  ∀ (ι : Type) [Finite ι] (d : ι → B.R), (∀ i, d i - 1 ∈ RingHom.ker x₀ ⊓ RingHom.ker x₁) →
  ∀ (Gm : Germ E ι) (Sr : Type) [CommRing Sr] (sO : Sr →+* Gm.O) (u : Sr →+* MvPowerSeries ι (OE E)),
  (∀ x, Gm.e (sO x) = MvPowerSeries.map (toE E) (u x)) →
  ∃ (Bh : Type) (_ : CommRing Bh) (ιB : B.R →+* Bh) (φ : Gm.O →+* Bh) (g : Sr →+* B.R),
    Function.Injective ιB ∧ (∀ i, φ (Gm.δ i) = ιB (d i)) ∧ (∀ s, ιB (g s) = φ (sO s)) ∧
    (∀ s, toE E (x₁ (g s)) = Gm.pt0 (sO s)) ∧
    ∀ b : Bh, b ≠ 0 → ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : Algebra E A) (q : Bh →+* A),
      Jet E A ∧ q b ≠ 0 ∧ (∀ e : E, q (φ (algebraMap E Gm.O e)) = algebraMap E A e) ∧
      (∀ o : OE E, q (ιB (algebraMap (OE E) B.R o)) = algebraMap E A (toE E o)) ∧
      ∀ r : B.R, q (ιB r) - algebraMap E A (toE E (x₀ r)) ∈ IsLocalRing.maximalIdeal A

def CrystallineJetsReduction : Prop := CrysLink → HatJets → HatCore

end ArtinGaloisProofs.CompletedRingCrystallineJets
