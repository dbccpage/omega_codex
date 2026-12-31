import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.AbstractStatement
set_option autoImplicit false
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGalois.Fam.DescentMinimalPrime
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

def IsUnramifiedLimitOfForms {B : Base} (D' : Datum B) {c : Coef B} (χ : Arith D') (y : bT D' c →+* Ql B.p) : Prop :=
  ∃ Fs : ℕ → RamanujanSelberg.G D'.K D'.N → ℂ, LimOf χ y Fs ∧
    ∀ᶠ n in NatHyperfilter₂, ∀ w : RamanujanSelberg.Pl D'.K, ¬ D'.LiesAbovePlaceSet₂ (D'.P ∪ D'.AuxiliaryPlaceSet₂ n) w → UnrAt w (Fs n)

def LimitsOfDescents {B : Base} {D1 D2 : Datum B} {c : Coef B} (T2 : Cmp D2 c) (τT : bT D2 c →+* bT D1 c) :
    Set (bT D1 c →+* Ql B.p) :=
  {y | (∃ χ : Arith D1, IsOfFinOrder χ.μ ∧ IsUnramifiedLimitOfForms D1 χ y) ∧ ∃ x' : T2.A →+* Ql B.p, y.comp τT = x'.comp T2.π}

def IsBaseChangeHeckeMap {B : Base} {D D' : Datum B} {c : Coef B} (L : DatumLiesOver D D') (τ : ∀ n, AbstractLevelHeckeAlgebra D' c n →+* AbstractLevelHeckeAlgebra D c n)
    (τT : bT D' c →+* bT D c) : Prop :=
  (∀ t n, (τT t).at n = τ n (t.at n)) ∧
    (∀ s' x', IsLimS D' c s' x' → ∃ s, τT (levelwiseAlgebraMap D' c s') = levelwiseAlgebraMap D c s ∧ IsLimS D c s (L.sm c x')) ∧
    ∀ᶠ n in NatHyperfilter₂, (∀ (w' : PlaceOutsideLevel D' n) (w : PlaceOutsideLevel D n) e, LiesOverWithResidueDegree w'.1 w.1 e → PowRoots D.N e (LevelHeckePolynomial D c n w) ((LevelHeckePolynomial D' c n w').map (τ n))) ∧
      ∀ (χ : Arith D) (χ' : Arith D') φ φ' f, χ.Lev n →
        (∀ g, (χ'.μ g.1 : Ql B.p) * χ'.δ g.2 = χ.μ (L.ν g).1 * χ.δ (L.ν g).2) →
        (∀ (w' : PlaceOutsideLevel D' n) (w : PlaceOutsideLevel D n) e a', LiesOverWithResidueDegree w'.1 w.1 e → SatAt w'.1 φ' a' → ∃ a, SatAt w.1 φ a ∧ a' = a.map (· ^ e)) →
        EvF n χ φ f → EvF n χ' φ' (f.comp (τ n))

def GaloisActsTrivially {B : Base} {D2 : Datum B} {c : Coef B} (K1 : Fld) (𝔊2 : Loci D2 c) (T2 : Cmp D2 c) : Prop :=
  ∀ g : AbsGaloisRat, g ∈ Gal K1 → g ∉ Gal D2.K → (∀ t t', ActRel g t t' → T2.π t' = T2.π t) ∧
    ∀ (H : Type) (C : Cx D2 c H), 𝔊2 = C.loci → C.FamilyComplexHypotheses →
    ∀ (χ : Arith D2) (x' : T2.A →+* Ql B.p) Fs, IsOfFinOrder χ.μ →
      C.Simple D2.β (x'.comp T2.π) → LimOf χ (x'.comp T2.π) Fs →
      (∀ᶠ n in NatHyperfilter₂, ∀ w : RamanujanSelberg.Pl D2.K, ¬ D2.LiesAbovePlaceSet₂ (D2.P ∪ D2.AuxiliaryPlaceSet₂ n) w → UnrAt w (Fs n)) →
      ∀ᶠ n in NatHyperfilter₂, IsGaloisConjugateForm g (Fs n) (Fs n)

def LimitOfDescentsAboveSimpleLimit : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → BaseChangeTowerProperties → HeckeBaseChangeHom → DescentsExistUnique → DescentsToralLevelZero → DescendedOldformExists → SimplePointUniqueComponent →
  SimplePointLimitEigensystem → LiesSub → SatPow →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (A : F0 D) φ0, Seed A c φ0 →
  ∀ (K1 K2 : Fld) [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1) (h12 : K1 ≤ K2) (h2 : K2 ≤ D.K) (l : ℕ), l.Prime →
  ArtinGalois.Data.CycExt l K1 K2 → Sol K2 D.K →
  ∀ (φ1 : RamanujanSelberg.G K1 D.N → ℂ) (φ2 : RamanujanSelberg.G K2 D.N → ℂ), A.IsDesc K1 φ1 → A.IsDesc K2 φ2 → IsCuspidalBaseChange₃ φ1 φ2 →
  ∀ (L : DatumLiesOver (D.sub K1 h1 (h12.trans h2)) (D.sub K2 (h1.trans h12) h2)), (∀ g, L.ν g = g) →
  ∀ τ τT, IsBaseChangeHeckeMap L τ τT →
  ∀ (𝔊2 : Loci (D.sub K2 (h1.trans h12) h2) c), Canon 𝔊2 →
  ∀ (T2 : Cmp (D.sub K2 (h1.trans h12) h2) c) (x2 : T2.A →+* Ql B.p), T2Data 𝔊2 φ2 T2 x2 → GaloisActsTrivially K1 𝔊2 T2 →
  ∀ (H : Type) (C : Cx (D.sub K2 (h1.trans h12) h2) c H), 𝔊2 = C.loci → C.FamilyComplexHypotheses →
  ∀ (χ : Arith (D.sub K2 (h1.trans h12) h2)) (x' : T2.A →+* Ql B.p), IsOfFinOrder χ.μ →
    C.Simple (D.sub K2 (h1.trans h12) h2).β (x'.comp T2.π) → IsUnramifiedLimitOfForms _ χ (x'.comp T2.π) →
    ∃ (χ1 : Arith (D.sub K1 h1 (h12.trans h2))) (y : bT (D.sub K1 h1 (h12.trans h2)) c →+* Ql B.p),
      IsOfFinOrder χ1.μ ∧ IsUnramifiedLimitOfForms _ χ1 y ∧ y.comp τT = x'.comp T2.π

def PTwist : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → BaseChangeTowerProperties → HeckeBaseChangeHom → DescentsExistUnique → DescentsToralLevelZero → DescendedOldformExists → SimplePointUniqueComponent →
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
    ∃ Θ Θ' : bT (D.sub K1 h1 (h12.trans h2)) c →+* bT (D.sub K1 h1 (h12.trans h2)) c,
      (∀ t, Θ' (Θ t) = t) ∧ (∀ t, Θ (Θ' t) = t) ∧ Θ.comp (levelwiseAlgebraMap _ c) = levelwiseAlgebraMap _ c ∧
      (∀ y ∈ LimitsOfDescents T2 τT, y.comp Θ ∈ LimitsOfDescents T2 τT ∧ y.comp Θ' ∈ LimitsOfDescents T2 τT ∧ (y.comp Θ).comp τT = y.comp τT) ∧
      ∃ χ1 : Arith (D.sub K1 h1 (h12.trans h2)), χ1.IsOrigin ∧ IsOldFormLimitPoint χ1 (z.comp Θ) φ1

def OldPointSimpleIntegral : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → DescendedOldformExists →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (A : F0 D) φ0, Seed A c φ0 →
  ∀ (K1 : Fld) [NumberField K1] (h1 : D.kF ≤ K1) (h' : K1 ≤ D.K), Sol K1 D.K →
  ∀ φ1 : RamanujanSelberg.G K1 D.N → ℂ, A.IsDesc K1 φ1 →
  (∀ (w : RamanujanSelberg.Pl K1) a i, (B.p : 𝓞 K1) ∉ w.asIdeal → SatAt w φ1 a → (hp B a).coeff i ∈ Oof B c.Ep) →
  (∀ z : Ql B.p, z ^ (Gal D.K).relIndex (Gal K1) = 1 → z ∈ Oof B c.Ep) →
  ∀ (H : Type) (C : Cx (D.sub K1 h1 h') c H), C.FamilyComplexHypotheses →
  ∀ (χ1 : Arith (D.sub K1 h1 h')) (y : bT (D.sub K1 h1 h') c →+* Ql B.p), χ1.IsOrigin → IsOldFormLimitPoint χ1 y φ1 →
    C.Simple (D.sub K1 h1 h').β y ∧ ∀ t, y t ∈ Oof B c.Ep

def SimplePointsFormNeighbourhood : Prop := ∀ [CanP], Up → CoefficientRingProperties → WeightRingProperties → SimplePointEtaleOverBase → SimplePointUniqueComponent →
  ∀ (B : Base) (D2 : Datum B) (c : Coef B) (φ2 : RamanujanSelberg.G D2.K D2.N → ℂ) (𝔊2 : Loci D2 c), D2.SatisfiesStandingConditions → Canon 𝔊2 →
  ∀ (T2 : Cmp D2 c) (x2 : T2.A →+* Ql B.p), T2Data 𝔊2 φ2 T2 x2 →
  ∀ (H : Type) (C : Cx D2 c H), 𝔊2 = C.loci → C.FamilyComplexHypotheses → C.Simple D2.β (x2.comp T2.π) →
  ∃ g : T2.A, x2 g ≠ 0 ∧ ∀ x' : T2.A →+* Ql B.p, x' g ≠ 0 → C.Simple D2.β (x'.comp T2.π)

def N_join : Prop := LimitOfDescentsAboveSimpleLimit → PTwist → OldPointSimpleIntegral → SimplePointsFormNeighbourhood → ArtinGalois.Fam.FamilyInductionStep.DescentComponentTheorem
end ArtinGalois.Fam.DescentMinimalPrime
