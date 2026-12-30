import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.Statement
set_option autoImplicit false
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGalois.Fam.TwistedPointSystem
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescentMinimalPrime ArtinGalois.Fam.HeckeAlgebraTwist
open DworkFamily.St (Fld Ql AbsGaloisRat Gal IsFrob Zb)

def TwSys : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → BaseChangeTowerProperties → HeckeBaseChangeHom → DescentsExistUnique → DescentsToralLevelZero → DescendedOldformExists → SimplePointUniqueComponent →
  SimplePointLimitEigensystem → LiesSub → SatPow →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (A : F0 D) φ0, Seed A c φ0 →
  ∀ (K1 K2 : Fld) [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1) (h12 : K1 ≤ K2) (h2 : K2 ≤ D.K) (l : ℕ), l.Prime →
  ArtinGalois.Data.CycExt l K1 K2 → Sol K2 D.K →
  ∀ (φ1 : RamanujanSelberg.G K1 D.N → ℂ) (φ2 : RamanujanSelberg.G K2 D.N → ℂ), A.IsDesc K1 φ1 → A.IsDesc K2 φ2 → IsCuspidalBaseChange₃ φ1 φ2 →
  (∀ (w : RamanujanSelberg.Pl K1) a i, (B.p : 𝓞 K1) ∉ w.asIdeal → SatAt w φ1 a → (hp B a).coeff i ∈ Oof B c.Ep) →
  (∀ z : Ql B.p, z ^ (Gal D.K).relIndex (Gal K1) = 1 → z ∈ Oof B c.Ep) →
  ∀ (L : DatumLiesOver (D.sub K1 h1 (h12.trans h2)) (D.sub K2 (h1.trans h12) h2)), (∀ g, L.ν g = g) →
  ∀ τ τT, IsBaseChangeHeckeMap L τ τT →
  ∀ (𝔊2 : Loci (D.sub K2 (h1.trans h12) h2) c), Canon 𝔊2 →
  ∀ (T2 : Cmp (D.sub K2 (h1.trans h12) h2) c) (x2 : T2.A →+* Ql B.p), T2Data 𝔊2 φ2 T2 x2 → GaloisActsTrivially K1 𝔊2 T2 →
  ∀ (H : Type) (C : Cx (D.sub K1 h1 (h12.trans h2)) c H), C.FamilyComplexHypotheses →
  ∀ (z : bT (D.sub K1 h1 (h12.trans h2)) c →+* Ql B.p) (χ0 : Arith (D.sub K1 h1 (h12.trans h2))), χ0.IsOrigin →
    LiesOverCharacter χ0 z → C.OccursInDegree (D.sub K1 h1 (h12.trans h2)).β z →
    (∀ t, (∀ y ∈ LimitsOfDescents T2 τT, y t = 0) → z t = 0) → z.comp τT = x2.comp T2.π →
  ∃ φ : RamanujanSelberg.G K1 D.N → ℂ, IsAlmostSphericalCuspForm φ ∧ IsEigensystemOfCuspForm (D := D.sub K1 h1 (h12.trans h2)) φ (eigensystemAtPoint z) ∧ IsCuspidalBaseChange₃ φ φ2

def TwExact : Prop := AutomorphicInputs → ∀ (K : Fld) [NumberField K] (n : ℕ) (φ φ' : RamanujanSelberg.G K n → ℂ) (η : Gal K →* ℂˣ), 0 < n →
  IsOpen (η.ker : Set (Gal K)) → IsAlmostSphericalCuspForm φ → IsAlmostSphericalCuspForm φ' → Tw η φ φ' →
  ∀ (w : RamanujanSelberg.Pl K) (P : Ideal Zb) (f : Gal K) (a a' : Multiset ℂ), Lies P w → IsFrob K P f →
    SatAt w φ a → SatAt w φ' a' → a' = a.map (· * (η f⁻¹ : ℂ))

def N_join : Prop := TwSys → TwExact → ArtinGalois.Fam.HeckeAlgebraTwist.PtTw
end ArtinGalois.Fam.TwistedPointSystem
