import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.SymmetricPower.EllipticCurveCohomology

set_option autoImplicit false

noncomputable section

open scoped NumberField Polynomial
open IsDedekindDomain NumberField DworkFamily.St

namespace ArtinAllFieldsProofs.SatoTateObjects

open ArtinAllFieldsProofs.ST
open scoped Classical

def CyclotomicArtinMapOnInertia : Prop :=
  ∀ (K : Fld) [NumberField K] (p : ℕ) [Fact p.Prime] (art : LocalCorrespondence.ArtinMapFamily), LocalCorrespondence.IsArt art →
    ∀ (P : Ideal Zb), P.IsMaximal → (p : Zb) ∈ P → ∀ (v : RamanujanSelberg.Pl K) (i : Qb →+* (LocalCorrespondence.lf v).Kb), RegularReciprocity.St.Over v i →
      ArtinAllFieldsProofs.Top.Induces i P → ∀ (w : (LocalCorrespondence.lf v).W) (g : AbsGaloisRat), LocalCorrespondence.LF.deg w = 0 → g ∈ Gal K → RegularReciprocity.St.IsWeilGroupImage i w g →
        eps p g = ArtinAllFieldsProofs.Top.wtChar (p := p) v (fun _ => 1) (art (LocalCorrespondence.lf v) w)

def BadFinite : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    {v : HeightOneSpectrum (𝓞 K) | ¬ GoodAt E v}.Finite

def WtSymTriv : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K F : Fld) [NumberField F] (h : K ≤ F) (n : ℕ)
    (π : AutomorphicRepresentation.Rep F (n + 1)), ArtinAllFieldsProofs.Top.HasWtι ι π (ArtinAllFieldsProofs.Top.resWt h (wtSym (K := K) p n)) ↔ ArtinAllFieldsProofs.Top.HasWt π (wtTriv n)

def SymIsRep : Prop :=
  TorsStruct → ∀ (K F : Fld) [NumberField K] [NumberField F] (_ : K ≤ F) (E : WeierstrassCurve K) [E.IsElliptic]
    (p : ℕ) [Fact p.Prime] (n : ℕ), IsRep F (symPowerFirstCohomology E p n)

def SymUnrAt : Prop :=
  TorsStruct → FrobTors → ∀ (K : Fld) [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic] (p : ℕ) [Fact p.Prime]
    (n : ℕ) (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 K)), P.IsMaximal → (p : Zb) ∉ P → P.under (𝓞 K) = v.asIdeal →
    GoodAt E v → RegularReciprocity.St.UnrAt K P (symPowerFirstCohomology E p n)

def SymUnrAE : Prop :=
  TorsStruct → FrobTors → ∀ (K F : Fld) [NumberField K] [NumberField F] (_ : K ≤ F) (E : WeierstrassCurve K)
    [E.IsElliptic] (p : ℕ) [Fact p.Prime] (n : ℕ), RegularReciprocity.St.IsUnramifiedAlmostEverywhere F (symPowerFirstCohomology E p n)

def SymOrd : Prop :=
  TorsStruct → OrdFilt → CyclotomicArtinMapOnInertia → ∀ (K F : Fld) [NumberField K] [NumberField F] (_ : K ≤ F)
    (E : WeierstrassCurve K) [E.IsElliptic] (p : ℕ) [Fact p.Prime] (n : ℕ), Ordinary E p →
    ArtinAllFieldsProofs.Top.IsOrdinaryRegularWeight F (symPowerFirstCohomology E p n) (wtSym p n)

def SymIrrOpen : Prop :=
  SerreOpenImage → TorsStruct → ∀ (K F : Fld) [NumberField K] [NumberField F] (_ : K ≤ F) (E : WeierstrassCurve K)
    [E.IsElliptic] (p : ℕ) [Fact p.Prime] (n : ℕ), ¬ HasCMOver E Qb → ArtinAllFieldsProofs.Top.IrrOpen F (symPowerFirstCohomology E p n)

def SymProP : Prop :=
  TorsStruct → ∀ (K F : Fld) [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic] (p : ℕ) [Fact p.Prime] (n : ℕ),
    torsField E p ≤ F → ArtinAllFieldsProofs.Top.HasProPImage F (symPowerFirstCohomology E p n)

def TorsCyc : Prop :=
  TorsStruct → WeilDet → ∀ (K F : Fld) [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic] (p : ℕ), p.Prime →
    torsField E p ≤ F → cyc p ≤ F

def SymFrob : Prop :=
  TorsStruct → FrobTors → ∀ (K F : Fld) [NumberField K] [NumberField F] (h : K ≤ F) (E : WeierstrassCurve K)
    [E.IsElliptic] (p : ℕ) [Fact p.Prime] (n : ℕ) (ι : Ql p ≃+* ℂ) (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 F)),
    P.IsMaximal → (p : Zb) ∉ P → P.under (𝓞 F) = v.asIdeal → GoodAt (up E h) v →
    RegularReciprocity.St.MatchAt ι 0 (symPowerFirstCohomology E p n) P v (satAt (up E h) n v)

def MatchAtInj : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (F : Fld) [NumberField F] (N : ℕ) (e : ℤ) (ρ : Rep p N) (P : Ideal Zb)
    (v : RamanujanSelberg.Pl F) (a b : Multiset ℂ), P.IsMaximal → P.under (𝓞 F) = v.asIdeal →
    RegularReciprocity.St.MatchAt ι e ρ P v a → RegularReciprocity.St.MatchAt ι e ρ P v b → a = b

end ArtinAllFieldsProofs.SatoTateObjects
