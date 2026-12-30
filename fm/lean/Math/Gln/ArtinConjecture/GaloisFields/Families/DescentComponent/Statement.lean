import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.SimplePointComponents
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.HenselLiftStatement
set_option autoImplicit false
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGalois.Fam.SubfieldDescentStep
open ArtinGalois.Fam
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

def T2Data [CanP] {B : Base} {D2 : Datum B} {c : Coef B} (𝔊2 : Loci D2 c) (φ2 : RamanujanSelberg.G D2.K D2.N → ℂ) (T : Cmp D2 c)
    (x : T.A →+* Ql B.p) : Prop :=
  T.IsComp 𝔊2 ∧ (∃ χ, Arith.IsOrigin χ ∧ T.IsPt χ x φ2) ∧
  (∀ (T' : Cmp D2 c) (x' : T'.A →+* Ql B.p), T'.IsComp 𝔊2 → (∃ χ, Arith.IsOrigin χ ∧ T'.IsPt χ x' φ2) →
    RingHom.ker T'.π = RingHom.ker T.π) ∧
  IsLocalRing T.A ∧ Module.Finite (WeightDiamondIwasawaAlgebra D2 c) T.A ∧ Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra D2 c) T.A) ∧
  (∀ (Q : Ideal T.A) [Q.IsPrime], Q = RingHom.ker x → Algebra.IsEtaleAt (WeightDiamondIwasawaAlgebra D2 c) Q) ∧
  ∀ t : T.A, (∀ (χ : Arith D2) (x' : T.A →+* Ql B.p) Fs, IsOfFinOrder χ.μ → LimOf χ (x'.comp T.π) Fs →
    (∀ᶠ n in NatHyperfilter₂, ∀ w : RamanujanSelberg.Pl D2.K, ¬ D2.LiesAbovePlaceSet₂ (D2.P ∪ D2.AuxiliaryPlaceSet₂ n) w → UnrAt w (Fs n)) → x' t = 0) → t = 0

def GamTriv : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → BaseChangeTowerProperties → HeckeBaseChangeHom → DescentsExistUnique → DescentsToralLevelZero → DescendedOldformExists → SimplePointUniqueComponent → SimplePointLimitEigensystem →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (A : F0 D) φ0, Seed A c φ0 →
  ∀ (K1 K2 : Fld) [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1) (h12 : K1 ≤ K2) (h2 : K2 ≤ D.K) (l : ℕ), l.Prime →
  ArtinGalois.Data.CycExt l K1 K2 → Sol K2 D.K →
  ∀ (φ1 : RamanujanSelberg.G K1 D.N → ℂ) (φ2 : RamanujanSelberg.G K2 D.N → ℂ), A.IsDesc K1 φ1 → A.IsDesc K2 φ2 → IsCuspidalBaseChange₃ φ1 φ2 →
  ∀ (𝔊2 : Loci (D.sub K2 (h1.trans h12) h2) c), Canon 𝔊2 → ∀ (T : Cmp (D.sub K2 (h1.trans h12) h2) c) (x : T.A →+* Ql B.p),
  T2Data 𝔊2 φ2 T x → ∀ g : AbsGaloisRat, g ∈ Gal K1 → g ∉ Gal K2 →
  (∀ t t', ActRel g t t' → T.π t' = T.π t) ∧
  ∀ (H : Type) (C : Cx (D.sub K2 (h1.trans h12) h2) c H), 𝔊2 = C.loci → C.FamilyComplexHypotheses →
  ∀ (χ : Arith (D.sub K2 (h1.trans h12) h2)) (x' : T.A →+* Ql B.p) Fs, IsOfFinOrder χ.μ →
    C.Simple (D.sub K2 (h1.trans h12) h2).β (x'.comp T.π) → LimOf χ (x'.comp T.π) Fs →
    (∀ᶠ n in NatHyperfilter₂, ∀ w : RamanujanSelberg.Pl K2, ¬ (D.sub K2 (h1.trans h12) h2).LiesAbovePlaceSet₂ (D.P ∪ D.AuxiliaryPlaceSet₂ n) w → UnrAt w (Fs n)) →
    ∀ᶠ n in NatHyperfilter₂, IsGaloisConjugateForm g (Fs n) (Fs n)

def DescComp : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → BaseChangeTowerProperties → HeckeBaseChangeHom → DescentsExistUnique → DescentsToralLevelZero → DescendedOldformExists → SimplePointUniqueComponent → SimplePointLimitEigensystem →
  LiesSub → SatPow →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (A : F0 D) φ0, Seed A c φ0 →
  ∀ (K1 K2 : Fld) [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1) (h12 : K1 ≤ K2) (h2 : K2 ≤ D.K) (l : ℕ), l.Prime →
  ArtinGalois.Data.CycExt l K1 K2 → Sol K2 D.K →
  ∀ (φ1 : RamanujanSelberg.G K1 D.N → ℂ) (φ2 : RamanujanSelberg.G K2 D.N → ℂ), A.IsDesc K1 φ1 → A.IsDesc K2 φ2 → IsCuspidalBaseChange₃ φ1 φ2 →
  (∀ (w : RamanujanSelberg.Pl K1) a i, (B.p : 𝓞 K1) ∉ w.asIdeal → SatAt w φ1 a → (hp B a).coeff i ∈ Oof B c.Ep) →
  (∀ z : Ql B.p, z ^ (Gal D.K).relIndex (Gal K1) = 1 → z ∈ Oof B c.Ep) →
  ∀ (𝔊2 : Loci (D.sub K2 (h1.trans h12) h2) c), Canon 𝔊2 → ∀ (T : Cmp (D.sub K2 (h1.trans h12) h2) c) (x : T.A →+* Ql B.p),
  T2Data 𝔊2 φ2 T x →
  (∀ g : AbsGaloisRat, g ∈ Gal K1 → g ∉ Gal K2 → (∀ t t', ActRel g t t' → T.π t' = T.π t) ∧
    ∀ (H : Type) (C : Cx (D.sub K2 (h1.trans h12) h2) c H), 𝔊2 = C.loci → C.FamilyComplexHypotheses →
    ∀ (χ : Arith (D.sub K2 (h1.trans h12) h2)) (x' : T.A →+* Ql B.p) Fs, IsOfFinOrder χ.μ →
      C.Simple (D.sub K2 (h1.trans h12) h2).β (x'.comp T.π) → LimOf χ (x'.comp T.π) Fs →
      (∀ᶠ n in NatHyperfilter₂, ∀ w : RamanujanSelberg.Pl K2, ¬ (D.sub K2 (h1.trans h12) h2).LiesAbovePlaceSet₂ (D.P ∪ D.AuxiliaryPlaceSet₂ n) w → UnrAt w (Fs n)) →
      ∀ᶠ n in NatHyperfilter₂, IsGaloisConjugateForm g (Fs n) (Fs n)) →
  ∀ (𝔊1 : Loci (D.sub K1 h1 (h12.trans h2)) c), Canon 𝔊1 →
  ∀ (H : Type) (C : Cx (D.sub K1 h1 (h12.trans h2)) c H), 𝔊1 = C.loci → C.FamilyComplexHypotheses → C.OperatorEigenvalueHypotheses →
  ∀ (lm : bS (D.sub K1 h1 (h12.trans h2)) c →+* WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c)
    (hlm : ∀ s x, IsLimS (D.sub K1 h1 (h12.trans h2)) c s x ↔ lm s = x),
  ∃ (Q : Ideal ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C)) (y : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C →+* Ql B.p)
    (j : T.A →+* (ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ Q),
    Q ∈ minimalPrimes ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C) ∧ Q ≤ RingHom.ker y ∧
    Function.Injective ((Ideal.Quotient.mk Q).comp
      (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C))) ∧
    C.Simple (D.sub K1 h1 (h12.trans h2)).β ((ArtinGaloisProofs.F8F_rec.base lm hlm).pt C y) ∧
    (∃ χ : Arith (D.sub K1 h1 (h12.trans h2)), χ.IsOrigin ∧ IsOldFormLimitPoint χ ((ArtinGaloisProofs.F8F_rec.base lm hlm).pt C y) φ1) ∧
    (∀ a, y a ∈ Oof B c.Ep) ∧
    (∀ (χ : Arith (D.sub K1 h1 (h12.trans h2))) (y' : bT (D.sub K1 h1 (h12.trans h2)) c →+* Ql B.p), χ.IsOrigin →
      IsOldFormLimitPoint χ y' φ1 → y' = (ArtinGaloisProofs.F8F_rec.base lm hlm).pt C y) ∧
    (∀ s : WeightDiamondIwasawaAlgebra D c, j (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c) T.A s) =
      Ideal.Quotient.mk Q (algebraMap (ArtinGaloisProofs.F8F_rec.base lm hlm).A _ (show (ArtinGaloisProofs.F8F_rec.base lm hlm).A from s))) ∧
    (∀ (a : T.A) (b : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C), j a = Ideal.Quotient.mk Q b → y b = x a) ∧
    (∀ (w2 : ℕ → RamanujanSelberg.Pl K2) (w : ℕ → RamanujanSelberg.Pl K1) (f : ℕ), Off (D.sub K2 (h1.trans h12) h2) w2 →
      (∀ᶠ n in NatHyperfilter₂, LiesOverWithResidueDegree (w2 n) (w n) f) →
      PowRoots (R := (ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ Q) D.N f ((LimitHeckePolynomial₂ (D.sub K1 h1 (h12.trans h2)) c w).map ((Ideal.Quotient.mk Q).comp
        ((Ideal.Quotient.mk _).comp (ArtinGaloisProofs.F8F_rec.base lm hlm).incl))) ((T.H w2).map j)) ∧
    ∀ t : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ Q, (∀ (χ : Arith (D.sub K1 h1 (h12.trans h2))) (x' : _ →+* Ql B.p) Fs,
      IsOfFinOrder χ.μ → LimOf χ (x'.comp ((Ideal.Quotient.mk Q).comp
        ((Ideal.Quotient.mk _).comp (ArtinGaloisProofs.F8F_rec.base lm hlm).incl))) Fs →
      (∀ᶠ n in NatHyperfilter₂, ∀ w : RamanujanSelberg.Pl K1, ¬ (D.sub K1 h1 (h12.trans h2)).LiesAbovePlaceSet₂ (D.P ∪ D.AuxiliaryPlaceSet₂ n) w → UnrAt w (Fs n)) → x' t = 0) → t = 0


def N_join : Prop := GermLift → LiesSub → SatPow → SimplePointUniqueComponent → SimplePointLimitEigensystem → GamTriv → DescComp → InductionStepImplication
def PrimeDegreeStepOfParts : Prop := AxisWeightMapUnique → N_join
end ArtinGalois.Fam.SubfieldDescentStep
