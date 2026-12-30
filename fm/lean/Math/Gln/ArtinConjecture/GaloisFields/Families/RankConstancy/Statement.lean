import Gln.ArtinConjecture.GaloisFields.Statements.FamilyThroughBasePoint.RankComparison
import Gln.ArtinConjecture.GaloisFields.Statements.EtaleLocalStructure.FinitenessAndEtale
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat Gal)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}
def Cx.hnz (C : Cx D c H) {L : Type} [Field L] (y : bT D c →+* L) (h : H) : Prop :=
  ∃ v ∈ C.GeneralizedEigenvectorsAtPoint y D.β, C.hY y h D.β *ᵥ v ∉ C.Bc y D.β
def Cx.hk (C : Cx D c H) (h : H) (k : ℕ) : Prop :=
  ∀ n, ChainHomotopic (C.d n) (fun i => C.opH n h i * C.opH n h i) (fun i => ((B.p : LevelWeightDiamondAlgebra D c n) ^ k) • C.opH n h i)
def RkLim : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses →
  ∀ (y : bT D c →+* Ql B.p) (fs : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p), C.Good y → IsLim y fs →
  (∀ᶠ n in NatHyperfilter₂, C.OccursInDegree D.β ((fs n).comp (prT D c n))) → ∀ (h : H) (k : ℕ), C.hk h k →
  ∀ᶠ n in NatHyperfilter₂, (C.hnz ((fs n).comp (prT D c n)) h ↔ C.hnz y h) ∧ C.hdim ((fs n).comp (prT D c n)) D.β = C.hdim y D.β
def RkCon : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses →
  ∀ (χ0 : Arith D) (φ0 : RamanujanSelberg.G D.K D.N → ℂ) (Z : Cmp D c), IsLocalFiniteAnchorFamily C χ0 φ0 Z → ∀ x x' : Z.A →+* Ql B.p,
  C.Good (x.comp Z.π) → C.Good (x'.comp Z.π) → ∀ (h : H) (k : ℕ), C.hk h k →
  (C.hnz (x.comp Z.π) h ↔ C.hnz (x'.comp Z.π) h) ∧ C.hdim (x.comp Z.π) D.β = C.hdim (x'.comp Z.π) D.β
def UnobstructedDescends : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses →
  ∀ (L L' : Type) [Field L] [Field L'] (ι : L →+* L') (y : bT D c →+* L), C.IsUnobstructed₂ D.β (ι.comp y) → C.IsUnobstructed₂ D.β y
def EtaleComponentOfUnobstructedDescent : Prop := HeckeSupportFiniteOverBase → SeparableResidueExtEtaleLift → EtaleBaseChangeReduced → EtaleDescentAlongEtale → EtaleOverNormalUnibranch → UnobstructedDescends → OccurringPointsClosed → SimplePointLifting → SimplePointEtaleOverBase
def RankLimitConstancyOfInputs : Prop := OccurringPointsClosed → SimplePointLifting → BoundedSeqSimpleRootLift → RkLim
def RkConn : Prop := SimplePointLifting → SimplePointIdealCorollary → RkCon
def RankConstancyOfLimit : Prop := FormPointUnique → RkLim → RkCon → FamilyRankConstancy
end ArtinGalois.Fam
