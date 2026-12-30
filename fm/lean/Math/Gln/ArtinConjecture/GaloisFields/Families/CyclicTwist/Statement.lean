import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.LimitStatement
set_option autoImplicit false
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGalois.Fam.HeckeAlgebraTwist
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescentMinimalPrime
open DworkFamily.St (Fld Ql AbsGaloisRat Gal IsFrob Zb)

def sc {B : Base} (D : Datum B) (c : Coef B) (n : ℕ) (u : c.O) : AbstractLevelHeckeAlgebra D c n :=
  algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (algebraMap c.O (WeightIwasawaAlgebra D c) u))

def IsTh {B : Base} {D : Datum B} {c : Coef B} (η : Gal D.K →* ℂˣ) (Θ : bT D c →+* bT D c) : Prop :=
  Θ.comp (levelwiseAlgebraMap D c) = levelwiseAlgebraMap D c ∧ ∃ τ : ∀ n, AbstractLevelHeckeAlgebra D c n →+* AbstractLevelHeckeAlgebra D c n, (∀ t n, (Θ t).at n = τ n (t.at n)) ∧
    (∀ n (s : LevelWeightDiamondAlgebra D c n), τ n (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) = algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s) ∧
    ∀ n (w : PlaceOutsideLevel D n) (i : ℕ) (P : Ideal Zb) (f : Gal D.K) (z : c.O), Lies P w.1 → IsFrob D.K P f.1 →
      (z : Ql B.p) = B.iC.symm (((η f)⁻¹ : ℂˣ) : ℂ) → τ n (T D c n w i) = sc D c n (z ^ i) * T D c n w i

def TwistMapsLimitPoints : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → BaseChangeTowerProperties → HeckeBaseChangeHom → DescentsExistUnique → DescentsToralLevelZero → DescendedOldformExists → SimplePointUniqueComponent →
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
  ∀ η : Gal K1 →* ℂˣ, IsOpen (η.ker : Set (Gal K1)) → (∀ g : Gal K1, g.1 ∈ Gal K2 → η g = 1) →
    (∀ g, η g ^ (Gal D.K).relIndex (Gal K1) = 1) →
  ∀ Θ : bT (D.sub K1 h1 (h12.trans h2)) c →+* bT (D.sub K1 h1 (h12.trans h2)) c, IsTh η Θ →
  ∀ y ∈ LimitsOfDescents T2 τT, y.comp Θ ∈ LimitsOfDescents T2 τT ∧ (y.comp Θ).comp τT = y.comp τT

def PtTw : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → BaseChangeTowerProperties → HeckeBaseChangeHom → DescentsExistUnique → DescentsToralLevelZero → DescendedOldformExists → SimplePointUniqueComponent →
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
  ∀ η : Gal K1 →* ℂˣ, IsOpen (η.ker : Set (Gal K1)) → (∀ g : Gal K1, η g = 1 ↔ g.1 ∈ Gal K2) →
    (∀ g, η g ^ (Gal D.K).relIndex (Gal K1) = 1) →
  ∃ k : ℕ, ∀ Θ : bT (D.sub K1 h1 (h12.trans h2)) c →+* bT (D.sub K1 h1 (h12.trans h2)) c, IsTh (η ^ k) Θ →
    ∃ χ1 : Arith (D.sub K1 h1 (h12.trans h2)), χ1.IsOrigin ∧ IsOldFormLimitPoint χ1 (z.comp Θ) φ1

def EtaEx : Prop := ∀ (K1 K2 K : Fld) [NumberField K1] [NumberField K2] [NumberField K] (l : ℕ), K1 ≤ K2 → K2 ≤ K →
  l.Prime → ArtinGalois.Data.CycExt l K1 K2 →
  ∃ η : Gal K1 →* ℂˣ, IsOpen (η.ker : Set (Gal K1)) ∧ (∀ g : Gal K1, η g = 1 ↔ g.1 ∈ Gal K2) ∧
    ∀ g, η g ^ (Gal K).relIndex (Gal K1) = 1
def N_join : Prop := TwistMapsLimitPoints → PtTw → ArtinGalois.Fam.DescentMinimalPrime.PTwist
end ArtinGalois.Fam.HeckeAlgebraTwist
