import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InverseLimit.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricReconstruction.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Defs

noncomputable section

namespace PadicSections
namespace G
namespace CurveSequenceStatements

open B FrattiniFrame LabelledGroupData LevelPointProjections InverseLimitStatements

def AppendedPlaces {k L : Type} [Field k] [Field L] [Algebra k L] {s : ℕ} (P : Fin s → HPlace k L)
    (z : ℕ → HPlace k L) : (N : ℕ) → Fin (s + N) → HPlace k L
  | 0 => P
  | N + 1 => Fin.snoc (α := fun _ => HPlace k L) (AppendedPlaces P z N) (z N)

structure Curve (p l m b n s : ℕ) (Q : Type) [Group Q] where
  k : Type
  L : Type
  A : Type
  [fk : Field k]
  [fL : Field L]
  [akL : Algebra k L]
  [fA : Field A]
  [aLA : Algebra L A]
  S : Fin n → HPlace k L
  nu : towerGaloisGroup₂ k L A l (Set.range S) →* Q
  ze : k
  P : Fin s → HPlace k L
  hyp : FramedObjectHypotheses (A := A) l m b S nu ze P ∧ CharP k p ∧ p.Prime

attribute [instance] Curve.fk Curve.fL Curve.akL Curve.fA Curve.aLA

variable {p l m b n s : ℕ} {Q : Type} [Group Q]

def addedPointsDatum (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (j N : ℕ) : Dat Q :=
  dat c.k c.L c.A l m b j c.S c.nu c.ze (AppendedPlaces c.P z N)

def NewSeq (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) : Prop :=
  Function.Injective z ∧ ∀ N, z N ∉ labelledPlaces c.S c.P

def Covers (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) : Prop :=
  labelledPlaces c.S c.P ∪ Set.range z = Set.univ

def Cmp (c c' : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (z' : ℕ → HPlace c'.k c'.L)
    (al : fullTowerGaloisGroup c.k c.L c.A l ≃ₜ* fullTowerGaloisGroup c'.k c'.L c'.A l) : Prop :=
  ∀ N, ∃ e ∈ IsoSet (addedPointsDatum c z N N) (addedPointsDatum c' z' N N), ∀ g : fullTowerGaloisGroup c.k c.L c.A l,
    e (QuotientGroup.mk (res l (labelledPlaces c.S (AppendedPlaces c.P z N)) Set.univ g)) =
      QuotientGroup.mk (res l (labelledPlaces c'.S (AppendedPlaces c'.P z' N)) Set.univ (al g))

def TowerExhaustedByLevels : Prop :=
  ∀ (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L), NewSeq c z → Covers c z →
    ∀ y : maximalProLExtension c.k c.L c.A l, ∃ N, ∀ N', N ≤ N' →
      ∃ y' : twT c.k c.L c.A l (labelledPlaces c.S (AppendedPlaces c.P z N')), (y' : c.A) = (y : c.A) ∧
        y' ∈ UltralimitFunctionField.FrattiniLayerField c.k c.L c.A l N' (labelledPlaces c.S (AppendedPlaces c.P z N'))

def LimitIsomorphismExists : Prop :=
  ∀ (c c' : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (z' : ℕ → HPlace c'.k c'.L),
    NewSeq c z → Covers c z → NewSeq c' z' → Covers c' z' →
    (∀ N, Same (addedPointsDatum c z N N) (addedPointsDatum c' z' N N)) →
    ∃ al : fullTowerGaloisGroup c.k c.L c.A l ≃ₜ* fullTowerGaloisGroup c'.k c'.L c'.A l, Cmp c c' z z' al

def sequenceLabelPlace (c : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (N i : ℕ) : Option (HPlace c.k c.L) :=
  labAt c.S (AppendedPlaces c.P z N) i

def FirstAuxiliaryGroupStatement : Prop :=
  ∀ (c c' : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (z' : ℕ → HPlace c'.k c'.L)
    (al : fullTowerGaloisGroup c.k c.L c.A l ≃ₜ* fullTowerGaloisGroup c'.k c'.L c'.A l),
    NewSeq c z → Covers c z → NewSeq c' z' → Covers c' z' → Cmp c c' z z' al →
    ∀ N i (V : HPlace c.k c.L) (V' : HPlace c'.k c'.L), sequenceLabelPlace c z N i = some V →
      sequenceLabelPlace c' z' N i = some V' →
      (∀ W : fullTowerPlace c.k c.L c.A l, W.1.comap (algebraMap c.L _) = V.1 →
        ∃ W' : fullTowerPlace c'.k c'.L c'.A l, W'.1.comap (algebraMap c'.L _) = V'.1 ∧
          (twStab W).map al.toMonoidHom = twStab W') ∧
      (∀ W' : fullTowerPlace c'.k c'.L c'.A l, W'.1.comap (algebraMap c'.L _) = V'.1 →
        ∃ W : fullTowerPlace c.k c.L c.A l, W.1.comap (algebraMap c.L _) = V.1 ∧
          (twStab W).map al.toMonoidHom = twStab W')

def SecondAuxiliaryProposition : Prop :=
  ∀ (c c' : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (z' : ℕ → HPlace c'.k c'.L)
    (al : fullTowerGaloisGroup c.k c.L c.A l ≃ₜ* fullTowerGaloisGroup c'.k c'.L c'.A l),
    NewSeq c z → Covers c z → NewSeq c' z' → Covers c' z' → Cmp c c' z z' al →
    l ≠ p → towerPairHypotheses p l c.k c.L c.A c'.k c'.L c'.A al

def TransportAuxiliaryStatement : Prop :=
  ∀ (c c' : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (z' : ℕ → HPlace c'.k c'.L)
    (al : fullTowerGaloisGroup c.k c.L c.A l ≃ₜ* fullTowerGaloisGroup c'.k c'.L c'.A l)
    (th : maximalProLExtension c.k c.L c.A l ≃+* maximalProLExtension c'.k c'.L c'.A l),
    NewSeq c z → Covers c z → NewSeq c' z' → Covers c' z' → Cmp c c' z z' al →
    isEquivariantTowerIso al th →
    ∃ (thK : c.k ≃+* c'.k) (thL : c.L ≃+* c'.L) (thA : c.A ≃+* c'.A),
      TrH l c.S c.nu c.ze c.P c'.S c'.nu c'.ze c'.P thK thL thA

end CurveSequenceStatements
end G
end PadicSections
