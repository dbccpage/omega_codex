import Gln.ArtinConjecture.GaloisFields.Statements.FamilyThroughBasePoint.Parts
import Gln.ArtinConjecture.GaloisFields.Statements.Families.CommutativeAlgebraLemmas
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.Statements.Families.PointOfForm
import Gln.ArtinConjecture.GaloisFields.Statements.EtaleLocalStructure.FinitenessAndEtale
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat Gal)
def FamilyRankConstancy : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses → D.SatisfiesStandingConditions → D.IsGal →
  ∀ (χ0 : Arith D) (φ0 : RamanujanSelberg.G D.K D.N → ℂ), Anchor χ0 φ0 → ArtinGalois.Aut.Sph φ0 → ContainsEigenvalues c χ0 φ0 →
  ∀ Z : Cmp D c, IsLocalFiniteAnchorFamily C χ0 φ0 Z → HasDenseClassicalPoints C Z →
  ∀ (χ : Arith D) (x : Z.A →+* Ql B.p) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ), Z.Cls C χ x → Z.IsApproximantSequence χ x Fs →
  ∀ (h : H) (k : ℕ), (∀ n, ChainHomotopic (C.d n) (fun i => C.opH n h i * C.opH n h i) (fun i => ((B.p : LevelWeightDiamondAlgebra D c n) ^ k) • C.opH n h i)) →
  ∀ᶠ n in NatHyperfilter₂, ∀ f f0 : AbstractLevelHeckeAlgebra D c n →+* Ql B.p, EvF n χ (Fs n) f → EvF n χ0 φ0 f0 →
    ((∃ v ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) D.β, C.hY (f.comp (prT D c n)) h D.β *ᵥ v ∉ C.Bc (f.comp (prT D c n)) D.β) ↔
      (∃ v ∈ C.GeneralizedEigenvectorsAtPoint (f0.comp (prT D c n)) D.β, C.hY (f0.comp (prT D c n)) h D.β *ᵥ v ∉ C.Bc (f0.comp (prT D c n)) D.β)) ∧
    C.hdim (f.comp (prT D c n)) D.β = C.hdim (f0.comp (prT D c n)) D.β
def RankConstancyOfInputs : Prop := StrongMultiplicityOneHypothesis → OccurringPointsClosed → SimplePointLifting → SimplePointIdealCorollary → FiniteOrderSimplePointStructure → BoundedSeqSimpleRootLift → FamilyRankConstancy
def FamilyToralOfRankConstancy : Prop := StrongMultiplicityOneHypothesis → SimplePointLifting → FormsAreSimplePoints → FiniteOrderSimplePointStructure → FamilyRankConstancy → ToralClassicalOfDense

def AnchorFamilyExistsUnique : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses → D.SatisfiesStandingConditions → D.IsGal →
  ∀ (χ0 : Arith D) (φ0 : RamanujanSelberg.G D.K D.N → ℂ), Anchor χ0 φ0 → ArtinGalois.Aut.Sph φ0 → ContainsEigenvalues c χ0 φ0 →
  (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ¬ UnrAt w φ0 → SmallU w φ0) →
  (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → IcO c w φ0) →
  ∃ Z : Cmp D c, IsLocalFiniteAnchorFamily C χ0 φ0 Z ∧ ∀ Z' : Cmp D c, IsLocalFiniteAnchorFamily C χ0 φ0 Z' → RingHom.ker Z'.π = RingHom.ker Z.π
def AnchorFamilyNormalisation : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses → D.SatisfiesStandingConditions → D.IsGal →
  ∀ (χ0 : Arith D) (φ0 : RamanujanSelberg.G D.K D.N → ℂ), Anchor χ0 φ0 → ArtinGalois.Aut.Sph φ0 → ContainsEigenvalues c χ0 φ0 →
  (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ¬ UnrAt w φ0 → SmallU w φ0) →
  (∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → IcO c w φ0) →
  ∀ Z : Cmp D c, IsLocalFiniteAnchorFamily C χ0 φ0 Z → NormalisedFamilyProperties C Z
def AnchorIsHeckePoint : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (χ0 : Arith D) (φ0 : RamanujanSelberg.G D.K D.N → ℂ),
  Anchor χ0 φ0 → ArtinGalois.Aut.Sph φ0 → ContainsEigenvalues c χ0 φ0 → ∃ y0 : bT D c →+* Ql B.p, IsOldFormLimitPoint χ0 y0 φ0
def NormalWhereEtale : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (A : Type) [CommRing A] [IsDomain A] [Algebra (WeightDiamondIwasawaAlgebra D c) A],
  Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra D c) A) → Module.Finite (WeightDiamondIwasawaAlgebra D c) A → ∀ a : A,
  a ∈ (Ideal.span {(B.p : A)}).radical → Algebra.Etale (WeightDiamondIwasawaAlgebra D c) (Localization.Away a) → IsIntegrallyClosed (Localization.Away a)
def AnchorFamilyUniqueOfInputs : Prop := StrongMultiplicityOneHypothesis → WeightRingProperties → AnchorIsHeckePoint → OccurringPointsClosed → SimplePointIdealCorollary → FamilyRecognition → FiniteOrderPointLemma → AnchorFamilyExistsUnique
def NormalisationOfNormalWhereEtale : Prop := WeightRingProperties → NormalWhereEtale → SimplePointIdealCorollary → AnchorFamilyNormalisation
def AnchorPointOfInputs : Prop := StrongMultiplicityOneHypothesis → WeightRingProperties → AnchorIsHeckePoint
def NormalWhereEtaleOfIwasawa : Prop := WeightRingProperties → NormalWhereEtale
def ClassicalPointsOfIwasawa : Prop := WeightRingProperties → FormPointUnique → BoundedSeqSimpleRootLift → OccurringPointsClosed → SimplePointLifting → FormsAreSimplePoints → FiniteOrderSimplePointStructure
def EtaleOverNormalUnibranch : Prop := ∀ (A A' : Type) [CommRing A] [CommRing A'] [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A]
  [Algebra A A'] [Algebra.Etale A A'] (𝔭 : Ideal A') [𝔭.IsPrime], ∃ h : A', h ∉ 𝔭 ∧ IsDomain (Localization.Away h)
def EtaleComponentOfUnibranch : Prop := HeckeSupportFiniteOverBase → SeparableResidueExtEtaleLift → EtaleBaseChangeReduced → EtaleDescentAlongEtale → EtaleOverNormalUnibranch → OccurringPointsClosed → SimplePointLifting → SimplePointEtaleOverBase
def AnchorFamilyWithNormalisationOfParts : Prop := AnchorFamilyExistsUnique → AnchorFamilyNormalisation → AnchorFamilyWithNormalisation
end ArtinGalois.Fam
