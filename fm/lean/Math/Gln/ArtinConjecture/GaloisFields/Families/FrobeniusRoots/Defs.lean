import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.PointExistence

set_option autoImplicit false

open scoped Classical NumberField Polynomial
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.FrobeniusEigenvalueRoots₂
open ArtinGaloisProofs.TameLinkPieces

def EigPow : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (M : Matrix (Fin n) (Fin n) (AutomorphyLiftingStatement.Ql p)) (e : ℕ),
  (M ^ e).charpoly.roots = M.charpoly.roots.map (· ^ e)

def PrincipalUnitPowInjective : Prop := ∀ (p : ℕ) [Fact p.Prime] (A B : Multiset (AutomorphyLiftingStatement.Ql p)) (e : ℕ), ¬ p ∣ e →
  (∀ z ∈ A, ‖z - 1‖ < 1) → (∀ z ∈ B, ‖z - 1‖ < 1) → A.map (· ^ e) = B.map (· ^ e) → A = B

def UnitAt : Prop := ∀ (F : Type) [Field F] [NumberField F] (Sm : RamanujanSelberg.RealIsobaricSum F) (v : RamanujanSelberg.Pl F) (a : Multiset ℂ),
  ArtinGalois.Aut.IsobaricHasSatakeParameter Sm v a → (∀ z ∈ a, ‖z‖ = 1) → Sm.Unitary ∧ ∀ i, ArtinGalois.Aut.Sph (Sm.f i).φ

def R1Facts : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁,
  ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ → ∀ (K0 : DworkFamily.St.Fld), d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 d1.L →
  ∀ g ∈ DworkFamily.St.Gal (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt),
    (∀ e : ℕ, (LocalLiftingRing.push (toPadicAlgClosure S.E) r₁ (g ^ e)⁻¹).val = (LocalLiftingRing.push (toPadicAlgClosure S.E) r₁ g⁻¹).val ^ e) ∧
    ∀ z ∈ (LocalLiftingRing.push (toPadicAlgClosure S.E) r₁ g⁻¹).val.charpoly.roots, ‖z - 1‖ < 1

def RootsAtY : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (E : Cf p) {ι : Type} (Gm : Germ E ι)
  (K0 : DworkFamily.St.Fld) [NumberField ↥(K0 ⊔ d2.k ⊔ d9.F)], d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 d1.L →
  ∀ (T1 Sr : Type) [CommRing T1] [IsDomain T1] [IsLocalRing T1] [CommRing Sr] (sT : Sr →+* T1) (sO : Sr →+* Gm.O)
    (u : Sr →+* MvPowerSeries ι (OE E)) (o : Sr →+* E) (t : T1 →+* Gm.O) (H1 : Ideal Zb → T1[X]),
  F2Props d8 d9 E Gm K0 T1 Sr sT sO u o t H1 →
  ∀ y : T1 →+* Ql p, y.comp sT = (algebraMap E (AutomorphyLiftingStatement.Ql p)).comp o →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ f : ℕ,
    DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) P = DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F) P ^ f →
    ∀ z ∈ ((H1 P).map y).roots, ‖z ^ f - 1‖ < 1

def FrobUp : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (K0 : DworkFamily.St.Fld), d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 d1.L →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P →
  ∃ f1 f2 : ℕ, DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) P = DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F) P ^ f1 ∧
    DworkFamily.St.qN (d9.K ⊔ d6.Mt) P = DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) P ^ f2 ∧ ¬ p ∣ f2 ∧ 0 < f1 ∧
    1 < DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F) P ∧
    (∃ g, DworkFamily.St.IsFrob (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) P g) ∧
    ∀ g, DworkFamily.St.IsFrob (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) P g → DworkFamily.St.IsFrob (d9.K ⊔ d6.Mt) P (g ^ f2)

def TemperedFrobeniusEigenvaluesNormOne : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) x₀ x₁ r₀ r₁,
  ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁ → d4.f.Tempered → ∀ (K0 : DworkFamily.St.Fld), d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 d1.L →
  ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∉ P ∧ ∀ g, DworkFamily.St.IsFrob (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) P g →
    ∀ z ∈ (LocalLiftingRing.push (toPadicAlgClosure S.E) r₁ g⁻¹).val.charpoly.roots, ‖d3.ι z‖ = 1

end ArtinGaloisProofs.FrobeniusEigenvalueRoots₂
