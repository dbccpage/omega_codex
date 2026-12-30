import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.Statement
set_option autoImplicit false
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGalois.Fam.FamilyInductionStep
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

def DescComp2 : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → BaseChangeTowerProperties → HeckeBaseChangeHom → DescentsExistUnique → DescentsToralLevelZero → DescendedOldformExists → SimplePointUniqueComponent → SimplePointLimitEigensystem →
  LiesSub → SatPow →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (A : F0 D) φ0, Seed A c φ0 →
  ∀ (K1 K2 : Fld) [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1) (h12 : K1 ≤ K2) (h2 : K2 ≤ D.K) (l : ℕ), l.Prime →
  ArtinGalois.Data.CycExt l K1 K2 → Sol K2 D.K →
  ∀ (φ1 : RamanujanSelberg.G K1 D.N → ℂ) (φ2 : RamanujanSelberg.G K2 D.N → ℂ), A.IsDesc K1 φ1 → A.IsDesc K2 φ2 → IsCuspidalBaseChange₃ φ1 φ2 →
  (∀ (w : RamanujanSelberg.Pl K1) a i, (B.p : 𝓞 K1) ∉ w.asIdeal → SatAt w φ1 a → (hp B a).coeff i ∈ Oof B c.Ep) →
  (∀ z : Ql B.p, z ^ (Gal D.K).relIndex (Gal K1) = 1 → z ∈ Oof B c.Ep) →
  ∀ (𝔊2 : Loci (D.sub K2 (h1.trans h12) h2) c), Canon 𝔊2 → ∀ (T2 : Cmp (D.sub K2 (h1.trans h12) h2) c) (x2 : T2.A →+* Ql B.p),
  T2Data 𝔊2 φ2 T2 x2 →
  (∀ g : AbsGaloisRat, g ∈ Gal K1 → g ∉ Gal K2 → (∀ t t', ActRel g t t' → T2.π t' = T2.π t) ∧
    ∀ (H : Type) (C : Cx (D.sub K2 (h1.trans h12) h2) c H), 𝔊2 = C.loci → C.FamilyComplexHypotheses →
    ∀ (χ : Arith (D.sub K2 (h1.trans h12) h2)) (x' : T2.A →+* Ql B.p) Fs, IsOfFinOrder χ.μ →
      C.Simple (D.sub K2 (h1.trans h12) h2).β (x'.comp T2.π) → LimOf χ (x'.comp T2.π) Fs →
      (∀ᶠ n in NatHyperfilter₂, ∀ w : RamanujanSelberg.Pl K2, ¬ (D.sub K2 (h1.trans h12) h2).LiesAbovePlaceSet₂ (D.P ∪ D.AuxiliaryPlaceSet₂ n) w → UnrAt w (Fs n)) →
      ∀ᶠ n in NatHyperfilter₂, IsGaloisConjugateForm g (Fs n) (Fs n)) →
  ∀ (𝔊1 : Loci (D.sub K1 h1 (h12.trans h2)) c), Canon 𝔊1 →
  ∃ (T : Cmp (D.sub K1 h1 (h12.trans h2)) c) (x1 : T.A →+* Ql B.p) (j : T2.A →+* T.A),
    T.IsComp 𝔊1 ∧ (∃ χ, Arith.IsOrigin χ ∧ T.IsPt χ x1 φ1) ∧
    (∀ (T' : Cmp (D.sub K1 h1 (h12.trans h2)) c) (x' : T'.A →+* Ql B.p), T'.IsComp 𝔊1 →
      (∃ χ, Arith.IsOrigin χ ∧ T'.IsPt χ x' φ1) → RingHom.ker T'.π = RingHom.ker T.π) ∧
    (IsLocalRing T.A ∧ Module.Finite (WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) T.A ∧
      Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) T.A) ∧
      (∀ (Q : Ideal T.A) [Q.IsPrime], Q = RingHom.ker x1 → Algebra.IsEtaleAt (WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) Q) ∧
      ∀ t : T.A, (∀ (χ : Arith (D.sub K1 h1 (h12.trans h2))) (x : T.A →+* Ql B.p) Fs, IsOfFinOrder χ.μ →
        LimOf χ (x.comp T.π) Fs →
        (∀ᶠ n in NatHyperfilter₂, ∀ w : RamanujanSelberg.Pl K1, ¬ (D.sub K1 h1 (h12.trans h2)).LiesAbovePlaceSet₂ (D.P ∪ D.AuxiliaryPlaceSet₂ n) w → UnrAt w (Fs n)) → x t = 0) →
        t = 0) ∧
    (∀ s : WeightDiamondIwasawaAlgebra D c, j (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c) T2.A s) =
      algebraMap (WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) T.A s) ∧
    x1.comp j = x2 ∧
    ∀ (w2 : ℕ → RamanujanSelberg.Pl K2) (w : ℕ → RamanujanSelberg.Pl K1) (f : ℕ), Off (D.sub K2 (h1.trans h12) h2) w2 →
      (∀ᶠ n in NatHyperfilter₂, LiesOverWithResidueDegree (w2 n) (w n) f) → PowRoots D.N f (T.H w) ((T2.H w2).map j)
def PrimeDegreeStepOfAbstractParts : Prop := AxisWeightMapUnique → ArtinGalois.Fam.SubfieldDescentStep.GermLift → ArtinGalois.Fam.SubfieldDescentStep.LiesSub → ArtinGalois.Fam.SubfieldDescentStep.SatPow → SimplePointUniqueComponent → SimplePointLimitEigensystem →
  ArtinGalois.Fam.SubfieldDescentStep.GamTriv → DescComp2 → InductionStepImplication
def DescentComponentTheorem : Prop := ArtinGalois.Fam.SubfieldDescentStep.LiesSub → SimplePointUniqueComponent → SimplePointLimitEigensystem → SimplePointEtaleOverBase → DescComp2
end ArtinGalois.Fam.FamilyInductionStep
