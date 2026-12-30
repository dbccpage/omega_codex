import Gln.ArtinConjecture.GaloisFields.Statements.Families.SimplePoints
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat Gal)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

def eigensystemAtPoint {L : Type} [Field L] (y : bT D c →+* L) (w : RamanujanSelberg.Pl D.K) (j : ℕ) : L := y (heckeOperatorFamily w j)
def IsEigensystemOfCuspForm (φ : RamanujanSelberg.G D.K D.N → ℂ) (s : RamanujanSelberg.Pl D.K → ℕ → Ql B.p) : Prop :=
  ∀ᶠ w in Filter.cofinite, ∃ a, SatAt w φ a ∧ ∀ j, 0 < j → j ≤ D.N →
    s w j = B.iC.symm ((Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (j * (D.N - j)) * a.esymm j)
def Cx.EisensteinClosureIdeal (C : Cx D c H) : Ideal (bT D c) := PrimeSpectrum.vanishingIdeal C.EisensteinPointSet
def AboveN (n : ℕ) (χ : Arith D) (y : bT D c →+* Ql B.p) : Prop :=
  ∃ f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p, y = f.comp (prT D c n) ∧ EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)))
def Bse.Lvl (b : Bse D c) (n : ℕ) : Prop :=
  ∃ (bd : FiniteOrderDiamondBase D c) (e : b.A ≃+* WeightIwasawaAlgebra D bd.c') (f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D bd.c'), bd.IsTo f ∧
    (∀ x : Fin D.r → ℤ_[B.p], bd.δ (Multiplicative.ofAdd ((B.p : ℤ_[B.p]) ^ n • x)) = 1) ∧
    ∀ x : bS D c, e (b.s x) = f (liftLevelToIwasawa D c (x n))

def FormsAreSimplePoints : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses →
  (∀ (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), IsOfFinOrder χ.μ → IsForm n χ φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    C.Simple D.β (f.comp (prT D c n)) ∧ (D.IsGal → IsInv φ → C.IsUnobstructed₂ D.β (f.comp (prT D c n)))) ∧
  ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), 1 ≤ n → χ.Lev n → IsOfFinOrder χ.μ →
    EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) → C.Good (f.comp (prT D c n)) →
    ∃ φ, IsForm n χ φ ∧ ArtinGalois.Aut.Sph φ ∧ IsInv φ ∧ EvF n χ φ f

def FiniteOrderPointLemma : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses →
  ∀ (χ : Arith D) (y : bT D c →+* Ql B.p), χ.δ = 1 → IsOfFinOrder χ.μ → LiesOverCharacter χ y → C.OccursInDegree D.β y →
  (∀ f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p, EvS χ 0 f0 → ∀ i, C.OccursInDegree i y → C.OccursAtLevelZero f0 (eigensystemAtPoint y) i) ∧
  (∃ S : RamanujanSelberg.RealIsobaricSum D.K, S.rank = D.N ∧ AlgCen S ∧ SysIs S (eigensystemAtPoint y)) ∧
  ∀ φ : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → IsEigensystemOfCuspForm φ (eigensystemAtPoint y) →
    (∀ w : RamanujanSelberg.Pl D.K, ¬ D.LiesAbovePlaceSet₂ (↑D.S0) w → UnrAt w φ) ∧
    (∀ fs : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p, (∀ᶠ n in NatHyperfilter₂, EvF n χ φ (fs n)) → IsLim y fs) ∧ C.Simple D.β y ∧
    (D.IsGal → IsInv φ → C.IsUnobstructed₂ D.β y) ∧ (D.IsGal → IsInv φ → IsOld χ φ → NonAb B φ → C.Good y)

def FiniteOrderSimplePointStructure : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses →
  ∀ (χ : Arith D) (y : bT D c →+* Ql B.p), IsOfFinOrder χ.μ → LiesOverCharacter χ y → C.OccursInDegree D.β y →
  (C.Simple D.β y → ∀ f f' : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p,
    (∀ᶠ n in NatHyperfilter₂, EvS χ n ((f n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) ∧ C.OccursInDegree D.β ((f n).comp (prT D c n))) →
    (∀ᶠ n in NatHyperfilter₂, EvS χ n ((f' n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) ∧ C.OccursInDegree D.β ((f' n).comp (prT D c n))) →
    IsLim y f → IsLim y f' → ∀ᶠ n in NatHyperfilter₂, f n = f' n) ∧
  (C.Good y → ∃ Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ, LimOf χ y Fs ∧ ∀ᶠ n in NatHyperfilter₂, ArtinGalois.Aut.Sph (Fs n) ∧ IsInv (Fs n) ∧
    ∀ f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p, EvF n χ (Fs n) f → C.Good (f.comp (prT D c n)))

def ContainsEigenvalues (c : Coef B) (χ0 : Arith D) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  (∀ n (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), EvF n χ0 φ0 f → ∀ t, f t ∈ Oof B c.Ep) ∧ ∀ g, (χ0.μ g : Ql B.p) ∈ Oof B c.Ep
def Cmp.IsApproximantSequence (Z : Cmp D c) (χ : Arith D) (x : Z.A →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  LimOf χ (x.comp Z.π) Fs ∧ ∀ᶠ n in NatHyperfilter₂, ArtinGalois.Aut.Sph (Fs n) ∧ IsInv (Fs n)
def Cmp.Cls (C : Cx D c H) (Z : Cmp D c) (χ : Arith D) (x : Z.A →+* Ql B.p) : Prop :=
  C.Good (x.comp Z.π) ∧ IsOfFinOrder χ.μ ∧ EvSr χ (x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A))
def IsFamilyThroughForm (C : Cx D c H) (χ0 : Arith D) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (Z : Cmp D c) : Prop :=
  IsLocalRing Z.A ∧ Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A) ∧ Module.Finite (WeightDiamondIwasawaAlgebra D c) Z.A ∧
  (∀ g, GalK D g → ∀ t t', ActRel g t t' → Z.π t' = Z.π t) ∧
  ∃ x0 : Z.A →+* Ql B.p, Z.IsPt χ0 x0 φ0 ∧
  (∃ J : Ideal Z.A, J ≤ (Ideal.span {(B.p : Z.A)}).radical ∧ (∃ a ∈ J, x0 a ≠ 0) ∧
    (∀ (L : Type) [Field L] (y : Z.A →+* L), C.Good (y.comp Z.π) ↔ ∃ a ∈ J, y a ≠ 0) ∧
    ∀ a ∈ J, Algebra.Etale (WeightDiamondIwasawaAlgebra D c) (Localization.Away a)) ∧
  sInf {P | ∃ (χ : Arith D) (x : Z.A →+* Ql B.p), Z.Cls C χ x ∧ P = RingHom.ker x} = ⊥ ∧
  (∀ (χ : Arith D) (x : Z.A →+* Ql B.p), Z.Cls C χ x → (∃ Fs, Z.IsApproximantSequence χ x Fs) ∧
    ∀ Fs Fs', Z.IsApproximantSequence χ x Fs → Z.IsApproximantSequence χ x Fs' → ∀ᶠ n in NatHyperfilter₂, ∀ f f' : AbstractLevelHeckeAlgebra D c n →+* Ql B.p,
      EvF n χ (Fs n) f → EvF n χ (Fs' n) f' → f = f') ∧
  (∀ (χ : Arith D) (x : Z.A →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ), Z.Cls C χ x → Z.IsApproximantSequence χ x Fs → ∀ᶠ n in NatHyperfilter₂,
    (∀ f f0 : AbstractLevelHeckeAlgebra D c n →+* Ql B.p, EvF n χ (Fs n) f → EvF n χ0 φ0 f0 → ∀ (w : PlaceOutsideLevel D n) (i : ℕ),
      ‖f (T D c n w i) - f0 (T D c n w i)‖ < 1) ∧
    (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → SameInertialClass w (Fs n) φ0 ∧ (UnrAt w φ0 → UnrAt w (Fs n))) ∧
    ∀ w, Toral w (Fs n))
def NormalisedFamilyProperties (C : Cx D c H) (Z : Cmp D c) : Prop :=
  (IsNoetherianRing (integralClosure Z.A (FractionRing Z.A)) ∧
    ∃ 𝔪 : Ideal (integralClosure Z.A (FractionRing Z.A)), 𝔪.IsMaximal ∧
      (∀ 𝔪' : Ideal (integralClosure Z.A (FractionRing Z.A)), 𝔪'.IsMaximal → 𝔪' = 𝔪) ∧
      IsAdicComplete 𝔪 (integralClosure Z.A (FractionRing Z.A)) ∧
      ∀ a : integralClosure Z.A (FractionRing Z.A), ∃ o : c.O, a - algebraMap (WeightDiamondIwasawaAlgebra D c) _ (algebraMap c.O (WeightDiamondIwasawaAlgebra D c) o) ∈ 𝔪) ∧
  ∀ J : Ideal Z.A, (∀ (L : Type) [Field L] (y : Z.A →+* L), C.Good (y.comp Z.π) ↔ ∃ a ∈ J, y a ≠ 0) → ∀ a ∈ J,
    Function.Bijective (Localization.awayMap (algebraMap Z.A (integralClosure Z.A (FractionRing Z.A))) a)

def FamilyThroughBasePointExists : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses → D.SatisfiesStandingConditions → D.IsGal →
  ∀ (χ0 : Arith D) (φ0 : RamanujanSelberg.G D.K D.N → ℂ), Anchor χ0 φ0 → ArtinGalois.Aut.Sph φ0 → ContainsEigenvalues c χ0 φ0 →
  (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ¬ UnrAt w φ0 → SmallU w φ0) →
  (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → IcO c w φ0) →
  ∃ Z : Cmp D c, IsFamilyThroughForm C χ0 φ0 Z ∧ NormalisedFamilyProperties C Z ∧ ∀ Z' : Cmp D c, IsFamilyThroughForm C χ0 φ0 Z' → RingHom.ker Z'.π = RingHom.ker Z.π

def NonAbelianFiniteOrderPointTheorem : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses → D.SatisfiesStandingConditions → D.IsGal →
  ∀ (χ0 : Arith D) (φ0 : RamanujanSelberg.G D.K D.N → ℂ), Anchor χ0 φ0 → ArtinGalois.Aut.Sph φ0 → ContainsEigenvalues c χ0 φ0 → ∀ Z : Cmp D c, IsFamilyThroughForm C χ0 φ0 Z →
  (∀ (χ : Arith D) (x : Z.A →+* Ql B.p), IsOfFinOrder χ.μ → χ.δ = 1 → EvSr χ (x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A)) →
    NonAbS D.N (Z.sys x) →
    C.Good (x.comp Z.π) ∧ (∃ φ, Anchor χ φ ∧ ArtinGalois.Aut.Sph φ ∧ IsOldFormLimitPoint χ (x.comp Z.π) φ) ∧
    ∀ Z' : Cmp D c, Z'.IsComp C.loci → (∃ x' : Z'.A →+* Ql B.p, x'.comp Z'.π = x.comp Z.π) →
      RingHom.ker Z'.π = RingHom.ker Z.π) ∧
  ∃ h : WeightDiamondIwasawaAlgebra D c, h ≠ 0 ∧ ∀ (L : Type) [Field L] (y : Z.A →+* L), y (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A h) ≠ 0 → C.Good (y.comp Z.π)

def UniqueHidaFamilyThroughForm : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses → D.SatisfiesStandingConditions → D.IsGal →
  ∀ (n : ℕ) (b : Bse D c), 1 ≤ n → b.Lvl n →
  (∀ (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (y' : b.T →+* Ql B.p),
    IsOfFinOrder χ.μ → IsForm n χ φ → ArtinGalois.Aut.Sph φ → IsInv φ → EvF n χ φ f → ¬ C.InE (f.comp (prT D c n)) → y'.comp b.incl = f.comp (prT D c n) →
    ∃! Q, Q ∈ (b.OccurringPointsIdeal C).minimalPrimes ∧ Q ≤ RingHom.ker y') ∧
  ∀ Z : b.GoodFamilyComponent C C.EisensteinClosureIdeal,
    sInf {P | ∃ (χ : Arith D) (y : Z.Z →+* Ql B.p), IsOfFinOrder χ.μ ∧ AboveN n χ ((y.comp Z.π).comp b.incl) ∧
      C.Good ((y.comp Z.π).comp b.incl) ∧ P = RingHom.ker y} = ⊥ ∧
    (∀ (χ : Arith D) (y : Z.Z →+* Ql B.p), IsOfFinOrder χ.μ → AboveN n χ ((y.comp Z.π).comp b.incl) →
      C.Good ((y.comp Z.π).comp b.incl) →
      ∃ (φ : RamanujanSelberg.G D.K D.N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), IsForm n χ φ ∧ ArtinGalois.Aut.Sph φ ∧ IsInv φ ∧ EvF n χ φ f ∧
        (y.comp Z.π).comp b.incl = f.comp (prT D c n)) ∧
    ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w →
      (∃ (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (y : Z.Z →+* Ql B.p), IsOfFinOrder χ.μ ∧ IsForm n χ φ ∧ ArtinGalois.Aut.Sph φ ∧ EvF n χ φ f ∧
        C.Good ((y.comp Z.π).comp b.incl) ∧ (y.comp Z.π).comp b.incl = f.comp (prT D c n) ∧ UnrAt w φ) →
      ∀ (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (y : Z.Z →+* Ql B.p), IsOfFinOrder χ.μ → IsForm n χ φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
        C.Good ((y.comp Z.π).comp b.incl) → (y.comp Z.π).comp b.incl = f.comp (prT D c n) → UnrAt w φ

def SimplePointsOfStrongMultiplicityOne : Prop := StrongMultiplicityOneHypothesis → InTw → ArtinGalois.CuspidalCohomologyInputs.L1b → FormsAreSimplePoints
def FiniteOrderPointStructureReduction : Prop := OccurringPointsClosed → SimplePointLifting → FormsAreSimplePoints → FiniteOrderSimplePointStructure
def MainFamilyTheoremReduction : Prop := StrongMultiplicityOneHypothesis → OccurringPointsClosed → SimplePointLifting → SimplePointIdealCorollary → FamilyRecognition → FormsAreSimplePoints → FiniteOrderPointLemma → FiniteOrderSimplePointStructure → FamilyThroughBasePointExists
def GoodPointFamilyImplication : Prop := SimplePointLifting → SimplePointIdealCorollary → FormsAreSimplePoints → FiniteOrderSimplePointStructure → UniqueHidaFamilyThroughForm
end ArtinGalois.Fam
