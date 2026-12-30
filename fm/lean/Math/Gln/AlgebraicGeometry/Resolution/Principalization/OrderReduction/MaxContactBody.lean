import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.ForMathlib.OpensCoprod
import Gln.AlgebraicGeometry.Resolution.MaximalContact.BalancedInvariant
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.OrderReduction
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open scoped Classical

noncomputable section

namespace Hironaka

namespace MaxContactBody

def emptySeq (T : MarkedTriple.{u}) : T.Seq :=
  (emptyMarkedData T.structMap T.ideal T.mult T.boundary).toMarkedSeq

def IsMaxContactCoord (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) {U : X.Opens} {n : ℕ}
    (c : EtaleChart p U n) (j : Fin n) : Prop :=
  c.coordIdeal {j} ≤ restrictIdeal (maxContactIdeal k p I m) U

structure CoverData (T : MarkedTriple.{u}) : Type (u + 1) where
  idx : Type u
  finiteIdx : Finite idx
  opens : idx → T.scheme.Opens
  localIdeal : (i : idx) → (opens i).toScheme.IdealSheafData

instance instFiniteCoverIdx {T : MarkedTriple.{u}} (D : CoverData T) : Finite D.idx :=
  D.finiteIdx

structure IsGoodCover (T : MarkedTriple.{u}) (D : CoverData T)
    (hft : LocallyOfFiniteType T.structMap) (W : T.scheme.IdealSheafData) (μ : ℕ) : Prop where
  covers : iSup D.opens = ⊤
  isAffine : ∀ i : D.idx, IsAffineOpen (D.opens i)
  dichotomy : ∀ i : D.idx,
    (Disjoint (coSupport W μ) ((D.opens i : T.scheme.Opens) : Set ↥T.scheme) ∧
      D.localIdeal i = ⊤) ∨
    (∃ (n : ℕ) (c : EtaleChart T.structMap (D.opens i) n) (j : Fin n),
      D.localIdeal i = c.coordIdeal {j} ∧
        @IsMaxContactCoord T.base _ T.scheme T.structMap hft W μ (D.opens i) n c j)

def trivialCover (T : MarkedTriple.{u}) : CoverData T where
  idx := PUnit.{u + 1}
  finiteIdx := inferInstance
  opens := fun _ => ⊤
  localIdeal := fun _ => ⊤

def chosenCover (T : MarkedTriple.{u}) (hft : LocallyOfFiniteType T.structMap)
    (W : T.scheme.IdealSheafData) (μ : ℕ) : CoverData T :=
  if h : ∃ D : CoverData T, IsGoodCover T D hft W μ then h.choose else trivialCover T

def CoverData.total {T : MarkedTriple.{u}} (D : CoverData T) : Scheme.{u} :=
  opensCoprod T.scheme D.opens

def CoverData.totalMap {T : MarkedTriple.{u}} (D : CoverData T) : D.total ⟶ T.scheme :=
  opensCoprodDesc T.scheme D.opens

def CoverData.ι {T : MarkedTriple.{u}} (D : CoverData T) (i : D.idx) :
    (D.opens i).toScheme ⟶ D.total :=
  Sigma.ι (fun i => (D.opens i).toScheme) i

def CoverData.glueIdeal {T : MarkedTriple.{u}} (D : CoverData T) : D.total.IdealSheafData :=
  ⨅ i : D.idx, imageIdeal (D.ι i) (D.localIdeal i)

def CoverData.triple {T : MarkedTriple.{u}} (D : CoverData T) (W : T.scheme.IdealSheafData)
    (μ : ℕ) : MarkedTriple.{u} where
  base := T.base
  instField := T.instField
  scheme := D.total
  structMap := D.totalMap ≫ T.structMap
  ideal := W.comap D.totalMap
  mult := μ
  boundary := T.boundary.map (fun Dv => Dv.comap D.totalMap)

section Tracking

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def trackedIdeal (s : MarkedBlowupData p I m E) (H : X.IdealSheafData) :
    (i : ℕ) → (s.obj i).IdealSheafData
  | 0 => H.comap s.isoZero.hom
  | i + 1 => strictTransform (s.map i) (s.center i) (trackedIdeal s H i)

theorem trackedIdeal_zero (s : MarkedBlowupData p I m E) (H : X.IdealSheafData) :
    trackedIdeal s H 0 = H.comap s.isoZero.hom := rfl

theorem trackedIdeal_succ (s : MarkedBlowupData p I m E) (H : X.IdealSheafData) (i : ℕ) :
    trackedIdeal s H (i + 1) =
      strictTransform (s.map i) (s.center i) (trackedIdeal s H i) := rfl

def finalTracked (s : MarkedBlowupData p I m E) (H : X.IdealSheafData) :
    (s.obj s.length).IdealSheafData :=
  trackedIdeal s H s.length

theorem finalTracked_eq (s : MarkedBlowupData p I m E) (H : X.IdealSheafData) :
    finalTracked s H = trackedIdeal s H s.length := rfl

def remarkData (s : MarkedBlowupData p I m E) (d : BlowupData (s.obj s.length)) :
    Option (MarkedBlowupData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :=
  if h : d.IsMarked (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) then
    some (d.toMarkedData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) h)
  else
    none

def appendData (hinv : IsoInvariance.{u}) (s : MarkedBlowupData p I m E)
    (d : BlowupData (s.obj s.length)) : MarkedBlowupData p I m E :=
  match remarkData s d with
  | some t => s.concat t hinv
  | none => s

end Tracking

def tunedOf (S : MarkedTriple.{u}) (hft : LocallyOfFiniteType S.structMap) :
    S.scheme.IdealSheafData :=
  @tuned S.base _ _ S.scheme S.structMap hft S.ideal S.mult

def derivedTriple (S : MarkedTriple.{u})
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) : MarkedTriple.{u} where
  base := S.base
  instField := S.instField
  scheme := s.obj s.length
  structMap := s.proj s.length ≫ S.structMap
  ideal :=
    @tuned S.base _ _ (s.obj s.length) (s.proj s.length ≫ S.structMap) hft
      (s.ideal s.length) S.mult
  mult := tuneExp S.mult
  boundary := extra ++ (s.boundary s.length).drop keep

def callStep (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → ℕ → S.Seq)
    (S : MarkedTriple.{u}) (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (callIdx : ℕ) :
    MarkedBlowupData S.structMap S.ideal S.mult S.boundary :=
  if hft : LocallyOfFiniteType (s.proj s.length ≫ S.structMap) then
    if hdim : (derivedTriple S s hft extra keep).dim ≤ T.dim then
      appendData hinv s
        (BlowupData.ofSeq (rc (derivedTriple S s hft extra keep) hdim callIdx).toBlowupSeq)
    else s
  else s

def stepTwoLoop (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → ℕ → S.Seq) (S : MarkedTriple.{u}) :
    ℕ → MarkedBlowupData S.structMap S.ideal S.mult S.boundary
  | 0 => emptyMarkedData S.structMap S.ideal S.mult S.boundary
  | j + 1 => callStep hinv T rc S (stepTwoLoop hinv T rc S j) [] 0 j

def stepTwo (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → ℕ → S.Seq) (S : MarkedTriple.{u})
    (H : S.scheme.IdealSheafData) : MarkedBlowupData S.structMap S.ideal S.mult S.boundary :=
  callStep hinv T rc S (stepTwoLoop hinv T rc S S.boundary.length)
    [finalTracked (stepTwoLoop hinv T rc S S.boundary.length) H] S.boundary.length 0

def descend (T S : MarkedTriple.{u}) (φ : S.scheme ⟶ T.scheme)
    (s : MarkedBlowupData S.structMap S.ideal S.mult S.boundary) :
    Option (BlowupData T.scheme) :=
  if h : ∃ d : BlowupData T.scheme,
      IsStrictPullbackSeq φ s.toBlowupData.toSeq d.toSeq then
    some h.choose
  else
    none

def remarkTriple (T : MarkedTriple.{u}) (d : BlowupData T.scheme) : T.Seq :=
  if h : d.IsMarked T.structMap T.ideal T.mult T.boundary then
    (d.toMarkedData T.structMap T.ideal T.mult T.boundary h).toMarkedSeq
  else
    emptySeq T

def trim (T : MarkedTriple.{u}) : MarkedTriple.{u} :=
  T.withBoundary (T.boundary.filter (fun D => decide (D ≠ ⊤)))

theorem trim_def (T : MarkedTriple.{u}) :
    trim T = T.withBoundary (T.boundary.filter (fun D => decide (D ≠ ⊤))) := rfl

@[simp] theorem trim_base (T : MarkedTriple.{u}) : (trim T).base = T.base := rfl

@[simp] theorem trim_scheme (T : MarkedTriple.{u}) : (trim T).scheme = T.scheme := rfl

@[simp] theorem trim_structMap (T : MarkedTriple.{u}) : (trim T).structMap = T.structMap := rfl

@[simp] theorem trim_ideal (T : MarkedTriple.{u}) : (trim T).ideal = T.ideal := rfl

@[simp] theorem trim_mult (T : MarkedTriple.{u}) : (trim T).mult = T.mult := rfl

@[simp] theorem trim_dim (T : MarkedTriple.{u}) : (trim T).dim = T.dim := rfl

theorem trim_boundary (T : MarkedTriple.{u}) :
    (trim T).boundary = T.boundary.filter (fun D => decide (D ≠ ⊤)) := rfl

def bodyMain (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → ℕ → S.Seq) (hv : T.Valid) : T.Seq :=
  have hft : LocallyOfFiniteType (trim T).structMap := hv.locallyOfFiniteType
  let W := tunedOf (trim T) hft
  let μ := tuneExp (trim T).mult
  let D := chosenCover (trim T) hft W μ
  let S := D.triple W μ
  match descend (trim T) S D.totalMap (stepTwo hinv (trim T) rc S D.glueIdeal) with
  | some d => remarkTriple T d
  | none => emptySeq T

def body (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → ℕ → S.Seq) : T.Seq :=
  if hv : T.Valid then
    if coSupport T.ideal T.mult = ∅ then emptySeq T else bodyMain hinv T rc hv
  else
    emptySeq T

theorem body_of_coSupport_eq_empty (hinv : IsoInvariance.{u}) (T : MarkedTriple.{u})
    (rc : ∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → ℕ → S.Seq) (hv : T.Valid)
    (h : coSupport T.ideal T.mult = ∅) : body hinv T rc = emptySeq T := by
  unfold body
  rw [dif_pos hv, if_pos h]

def bodyFun (hinv : IsoInvariance.{u}) :
    ∀ T : MarkedTriple.{u}, (∀ S : MarkedTriple.{u}, S.dim ≤ T.dim → ℕ → S.Seq) → T.Seq :=
  fun T rc => body hinv T rc

end MaxContactBody

end Hironaka

end
