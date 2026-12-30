import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPoints
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat Gal)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}
def IsLocalFiniteAnchorFamily (C : Cx D c H) (χ0 : Arith D) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (Z : Cmp D c) : Prop :=
  IsLocalRing Z.A ∧ Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A) ∧ Module.Finite (WeightDiamondIwasawaAlgebra D c) Z.A ∧
  (∀ g, GalK D g → ∀ t t', ActRel g t t' → Z.π t' = Z.π t) ∧
  ∃ x0 : Z.A →+* Ql B.p, Z.IsPt χ0 x0 φ0 ∧
  (∃ J : Ideal Z.A, J ≤ (Ideal.span {(B.p : Z.A)}).radical ∧ (∃ a ∈ J, x0 a ≠ 0) ∧
    (∀ (L : Type) [Field L] (y : Z.A →+* L), C.Good (y.comp Z.π) ↔ ∃ a ∈ J, y a ≠ 0) ∧
    ∀ a ∈ J, Algebra.Etale (WeightDiamondIwasawaAlgebra D c) (Localization.Away a))
def HasDenseClassicalPoints (C : Cx D c H) (Z : Cmp D c) : Prop :=
  sInf {P | ∃ (χ : Arith D) (x : Z.A →+* Ql B.p), Z.Cls C χ x ∧ P = RingHom.ker x} = ⊥ ∧
  (∀ (χ : Arith D) (x : Z.A →+* Ql B.p), Z.Cls C χ x → (∃ Fs, Z.IsApproximantSequence χ x Fs) ∧
    ∀ Fs Fs', Z.IsApproximantSequence χ x Fs → Z.IsApproximantSequence χ x Fs' → ∀ᶠ n in NatHyperfilter₂, ∀ f f' : AbstractLevelHeckeAlgebra D c n →+* Ql B.p,
      EvF n χ (Fs n) f → EvF n χ (Fs' n) f' → f = f')
def HasToralClassicalPoints (C : Cx D c H) (χ0 : Arith D) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (Z : Cmp D c) : Prop :=
  (∀ (χ : Arith D) (x : Z.A →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ), Z.Cls C χ x → Z.IsApproximantSequence χ x Fs → ∀ᶠ n in NatHyperfilter₂,
    (∀ f f0 : AbstractLevelHeckeAlgebra D c n →+* Ql B.p, EvF n χ (Fs n) f → EvF n χ0 φ0 f0 → ∀ (w : PlaceOutsideLevel D n) (i : ℕ),
      ‖f (T D c n w i) - f0 (T D c n w i)‖ < 1) ∧
    (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → SameInertialClass w (Fs n) φ0 ∧ (UnrAt w φ0 → UnrAt w (Fs n))) ∧
    ∀ w, Toral w (Fs n))

def AnchorFamilyWithNormalisation : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses → D.SatisfiesStandingConditions → D.IsGal →
  ∀ (χ0 : Arith D) (φ0 : RamanujanSelberg.G D.K D.N → ℂ), Anchor χ0 φ0 → ArtinGalois.Aut.Sph φ0 → ContainsEigenvalues c χ0 φ0 →
  (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ¬ UnrAt w φ0 → SmallU w φ0) →
  (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → IcO c w φ0) →
  ∃ Z : Cmp D c, IsLocalFiniteAnchorFamily C χ0 φ0 Z ∧ NormalisedFamilyProperties C Z ∧ ∀ Z' : Cmp D c, IsLocalFiniteAnchorFamily C χ0 φ0 Z' → RingHom.ker Z'.π = RingHom.ker Z.π
def DenseClassicalOfLocalFinite : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses → D.SatisfiesStandingConditions → D.IsGal →
  ∀ (χ0 : Arith D) (φ0 : RamanujanSelberg.G D.K D.N → ℂ), Anchor χ0 φ0 → ArtinGalois.Aut.Sph φ0 → ContainsEigenvalues c χ0 φ0 →
  (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ¬ UnrAt w φ0 → SmallU w φ0) →
  (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → IcO c w φ0) →
  ∀ Z : Cmp D c, IsLocalFiniteAnchorFamily C χ0 φ0 Z → HasDenseClassicalPoints C Z
def ToralClassicalOfDense : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses → D.SatisfiesStandingConditions → D.IsGal →
  ∀ (χ0 : Arith D) (φ0 : RamanujanSelberg.G D.K D.N → ℂ), Anchor χ0 φ0 → ArtinGalois.Aut.Sph φ0 → ContainsEigenvalues c χ0 φ0 →
  (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ¬ UnrAt w φ0 → SmallU w φ0) →
  (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → IcO c w φ0) →
  ∀ Z : Cmp D c, IsLocalFiniteAnchorFamily C χ0 φ0 Z → HasDenseClassicalPoints C Z → HasToralClassicalPoints C χ0 φ0 Z
def FamilyNormalisationOfLifting : Prop := StrongMultiplicityOneHypothesis → OccurringPointsClosed → SimplePointLifting → SimplePointIdealCorollary → FamilyRecognition → FormsAreSimplePoints → FiniteOrderPointLemma → AnchorFamilyWithNormalisation
def DenseClassicalOfInputs : Prop := StrongMultiplicityOneHypothesis → OccurringPointsClosed → SimplePointLifting → SimplePointIdealCorollary → FiniteOrderSimplePointStructure → DenseClassicalOfLocalFinite
def ToralClassicalOfInputs : Prop := StrongMultiplicityOneHypothesis → SimplePointLifting → FormsAreSimplePoints → FiniteOrderSimplePointStructure → ToralClassicalOfDense
def AnchorFamilyTheoremOfParts : Prop := AnchorFamilyWithNormalisation → DenseClassicalOfLocalFinite → ToralClassicalOfDense → FamilyThroughBasePointExists
end ArtinGalois.Fam
