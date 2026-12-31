import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

def dimShift : WithBot ℕ∞ → ℕ
  | ⊥ => 0
  | (n : ℕ∞) => n.toNat + 1

theorem dimShift_bot : dimShift ⊥ = 0 := rfl

theorem dimShift_coe (n : ℕ∞) : dimShift (n : WithBot ℕ∞) = n.toNat + 1 := rfl

def schemeDim (X : Scheme.{u}) : ℕ := dimShift (topologicalKrullDim ↥X)

theorem schemeDim_eq (X : Scheme.{u}) : schemeDim X = dimShift (topologicalKrullDim ↥X) := rfl

theorem schemeDim_le_schemeDim_of_topologicalKrullDim_le (X Y : Scheme.{u})
    (h : topologicalKrullDim ↥X ≤ topologicalKrullDim ↥Y)
    (hY : topologicalKrullDim ↥Y < ⊤) :
    schemeDim X ≤ schemeDim Y := by
  rcases eq_or_ne (topologicalKrullDim ↥X) ⊥ with hX | hX
  · simp [schemeDim_eq, hX, dimShift_bot]
  · obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hX
    have hYne : topologicalKrullDim ↥Y ≠ ⊥ := by
      intro hb0
      rw [hb0, le_bot_iff] at h
      exact hX h
    obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.mp hYne
    have hab : a ≤ b := by
      rw [← ha, ← hb] at h
      exact_mod_cast h
    have hbtop : b ≠ ⊤ := by
      intro hbt
      rw [← hb, hbt] at hY
      exact lt_irrefl _ hY
    have hatop : a ≠ ⊤ := by
      intro hat
      rw [hat, top_le_iff] at hab
      exact hbtop hab
    have hle : a.toNat ≤ b.toNat := by
      lift a to ℕ using hatop
      lift b to ℕ using hbtop
      simpa using hab
    rw [schemeDim_eq X, schemeDim_eq Y, ← ha, ← hb, dimShift_coe, dimShift_coe]
    omega

structure MarkedTriple : Type (u + 1) where
  base : Type u
  [instField : Field base]
  scheme : Scheme.{u}
  structMap : scheme ⟶ Spec (CommRingCat.of base)
  ideal : scheme.IdealSheafData
  mult : ℕ
  boundary : List scheme.IdealSheafData

attribute [instance] MarkedTriple.instField

theorem MarkedTriple.mk_eq_mk {k : Type u} [instk : Field k] (X : Scheme.{u}) (m : ℕ)
    {p p' : X ⟶ Spec (CommRingCat.of k)} {I I' : X.IdealSheafData}
    {E E' : List X.IdealSheafData} (hp : p = p') (hI : I = I') (hE : E = E') :
    @MarkedTriple.mk k instk X p I m E = @MarkedTriple.mk k instk X p' I' m E' := by
  subst hp
  subst hI
  subst hE
  rfl

abbrev MarkedTriple.dim (T : MarkedTriple.{u}) : ℕ := schemeDim T.scheme

theorem MarkedTriple.dim_eq (T : MarkedTriple.{u}) : T.dim = schemeDim T.scheme := rfl

structure MarkedTriple.Valid (T : MarkedTriple.{u}) : Prop where
  charZero : CharZero T.base
  locallyOfFiniteType : AlgebraicGeometry.LocallyOfFiniteType T.structMap
  nonzeroOnComponents : NonzeroOnComponents T.ideal
  one_le_mult : 1 ≤ T.mult
  quasiCompact : AlgebraicGeometry.QuasiCompact T.structMap
  smooth : AlgebraicGeometry.Smooth T.structMap
  snc : CoordinatesDef2 T.structMap T.boundary

theorem MarkedTriple.Valid.charZero_base {T : MarkedTriple.{u}} (h : T.Valid) :
    CharZero T.base := h.charZero

theorem MarkedTriple.Valid.smooth_structMap {T : MarkedTriple.{u}} (h : T.Valid) :
    AlgebraicGeometry.Smooth T.structMap := h.smooth

theorem MarkedTriple.Valid.locallyOfFiniteType_structMap {T : MarkedTriple.{u}} (h : T.Valid) :
    AlgebraicGeometry.LocallyOfFiniteType T.structMap := h.locallyOfFiniteType

theorem MarkedTriple.Valid.quasiCompact_structMap {T : MarkedTriple.{u}} (h : T.Valid) :
    AlgebraicGeometry.QuasiCompact T.structMap := h.quasiCompact

theorem MarkedTriple.Valid.nonzeroOnComponents_ideal {T : MarkedTriple.{u}} (h : T.Valid) :
    NonzeroOnComponents T.ideal := h.nonzeroOnComponents

theorem MarkedTriple.Valid.seq_lemma14 {T : MarkedTriple.{u}} (h : T.Valid) :
    CoordinatesDef2 T.structMap T.boundary := h.snc

theorem MarkedTriple.Valid.one_le_mult' {T : MarkedTriple.{u}} (h : T.Valid) :
    1 ≤ T.mult := h.one_le_mult

structure MarkedBlowupSeq {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) extends BlowupSeq X where
  ideal : ∀ i : ℕ, (toBlowupSeq.obj i).IdealSheafData
  boundary : ∀ i : ℕ, List (toBlowupSeq.obj i).IdealSheafData
  ideal_zero : ideal 0 = I.comap toBlowupSeq.isoZero.hom
  boundary_zero : boundary 0 = E.map (fun D => D.comap toBlowupSeq.isoZero.hom)
  center_smooth : ∀ i, i < toBlowupSeq.length →
    AlgebraicGeometry.Smooth
      ((toBlowupSeq.center i).subschemeι ≫ toBlowupSeq.structMap i ≫ p)
  markedOrderReductionField1 : ∀ i, i < toBlowupSeq.length →
    CoordinatesDef1 (toBlowupSeq.structMap i ≫ p) (toBlowupSeq.center i) (boundary i)
  center_order : ∀ i, i < toBlowupSeq.length →
    ((toBlowupSeq.center i).support : Set ↥(toBlowupSeq.obj i)) ⊆ coSupport (ideal i) m
  ideal_succ : ∀ i, i < toBlowupSeq.length →
    exceptionalIdeal (toBlowupSeq.blowupMap i) (toBlowupSeq.center i) ^ m * ideal (i + 1) =
      (ideal i).comap (toBlowupSeq.blowupMap i)
  boundary_succ : ∀ i, i < toBlowupSeq.length →
    boundary (i + 1) =
      (boundary i).map (strictTransform (toBlowupSeq.blowupMap i) (toBlowupSeq.center i)) ++
        [exceptionalIdeal (toBlowupSeq.blowupMap i) (toBlowupSeq.center i)]

namespace MarkedBlowupSeq

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def stageMap (s : MarkedBlowupSeq p I m E) (i : ℕ) :
    s.toBlowupSeq.obj i ⟶ Spec (CommRingCat.of k) :=
  s.toBlowupSeq.structMap i ≫ p

theorem stageMap_eq (s : MarkedBlowupSeq p I m E) (i : ℕ) :
    s.stageMap i = s.toBlowupSeq.structMap i ≫ p := rfl

def exceptional (s : MarkedBlowupSeq p I m E) (i : ℕ) :
    (s.toBlowupSeq.obj (i + 1)).IdealSheafData :=
  exceptionalIdeal (s.toBlowupSeq.blowupMap i) (s.toBlowupSeq.center i)

theorem exceptional_eq (s : MarkedBlowupSeq p I m E) (i : ℕ) :
    s.exceptional i = (s.toBlowupSeq.center i).comap (s.toBlowupSeq.blowupMap i) := rfl

def finalIdeal (s : MarkedBlowupSeq p I m E) :
    (s.toBlowupSeq.obj s.toBlowupSeq.length).IdealSheafData :=
  s.ideal s.toBlowupSeq.length

theorem finalIdeal_eq (s : MarkedBlowupSeq p I m E) :
    s.finalIdeal = s.ideal s.toBlowupSeq.length := rfl

def finalBoundary (s : MarkedBlowupSeq p I m E) :
    List (s.toBlowupSeq.obj s.toBlowupSeq.length).IdealSheafData :=
  s.boundary s.toBlowupSeq.length

theorem finalBoundary_eq (s : MarkedBlowupSeq p I m E) :
    s.finalBoundary = s.boundary s.toBlowupSeq.length := rfl

def Resolves (s : MarkedBlowupSeq p I m E) : Prop :=
  coSupport s.finalIdeal m = ∅

theorem resolves_iff (s : MarkedBlowupSeq p I m E) :
    s.Resolves ↔ coSupport s.finalIdeal m = ∅ := Iff.rfl

end MarkedBlowupSeq

def emptyBlowupSeq (X : Scheme.{u}) : BlowupSeq X where
  length := 0
  tower := (CategoryTheory.Functor.const ℕᵒᵖ).obj X
  isoZero := Iso.refl X
  center := fun _ => ⊥
  isBlowup := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem emptyBlowupSeq_length (X : Scheme.{u}) : (emptyBlowupSeq X).length = 0 := rfl

def emptyMarkedSeq {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) : MarkedBlowupSeq p I m E where
  toBlowupSeq := emptyBlowupSeq X
  ideal := fun _ => I.comap (emptyBlowupSeq X).isoZero.hom
  boundary := fun _ => E.map (fun D => D.comap (emptyBlowupSeq X).isoZero.hom)
  ideal_zero := rfl
  boundary_zero := rfl
  center_smooth := fun i hi => absurd hi (Nat.not_lt_zero i)
  markedOrderReductionField1 := fun i hi => absurd hi (Nat.not_lt_zero i)
  center_order := fun i hi => absurd hi (Nat.not_lt_zero i)
  ideal_succ := fun i hi => absurd hi (Nat.not_lt_zero i)
  boundary_succ := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem emptyMarkedSeq_length {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (emptyMarkedSeq p I m E).toBlowupSeq.length = 0 := rfl

abbrev MarkedTriple.Seq (T : MarkedTriple.{u}) : Type (u + 1) :=
  MarkedBlowupSeq T.structMap T.ideal T.mult T.boundary

def Principalization : Type (u + 1) := ∀ T : MarkedTriple.{u}, T.Seq

theorem Principalization.toBlowupSeq_heq_of_eq (L : Principalization.{u})
    {T T' : MarkedTriple.{u}} (h : T = T') :
    HEq (L T).toBlowupSeq (L T').toBlowupSeq := by
  subst h; rfl

def trivialPrincipalization : Principalization.{u} :=
  fun (T : MarkedTriple.{u}) => emptyMarkedSeq T.structMap T.ideal T.mult T.boundary

structure LevelData : Type (u + 1) where
  maxOrderRed : Principalization.{u}
  orderRed : Principalization.{u}

def trivialLevelData : LevelData.{u} where
  maxOrderRed := trivialPrincipalization
  orderRed := trivialPrincipalization

section ToMarkedSeq

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def RadicalCenters (s : MarkedBlowupSeq p I m E) : Prop :=
  ∀ i, i < s.toBlowupSeq.length → ∀ J : (s.toBlowupSeq.obj i).IdealSheafData,
    ((s.toBlowupSeq.center i).support : Set ↥(s.toBlowupSeq.obj i)) ⊆
        (J.support : Set ↥(s.toBlowupSeq.obj i)) →
      J ≤ s.toBlowupSeq.center i

theorem markedSeq_ideal_zero (s : MarkedBlowupSeq p I m E) :
    s.ideal 0 = I.comap (s.toBlowupSeq.structMap 0) := by
  rw [s.ideal_zero, s.toBlowupSeq.structMap_zero]

theorem markedSeq_boundary_zero (s : MarkedBlowupSeq p I m E) :
    s.boundary 0 = E.map (fun D => D.comap (s.toBlowupSeq.structMap 0)) := by
  rw [s.boundary_zero, s.toBlowupSeq.structMap_zero]

theorem markedSeq_ideal_succ_one (s : MarkedBlowupSeq p I 1 E) (i : ℕ)
    (h : i < s.toBlowupSeq.length) :
    exceptionalIdeal (s.toBlowupSeq.blowupMap i) (s.toBlowupSeq.center i) * s.ideal (i + 1) =
      (s.ideal i).comap (s.toBlowupSeq.blowupMap i) := by
  have hs := s.ideal_succ i h
  rwa [pow_one] at hs

theorem markedSeq_ideal_vanishes_one (s : MarkedBlowupSeq p I 1 E)
    (hmax : RadicalCenters s) (i : ℕ) (h : i < s.toBlowupSeq.length) :
    VanishesAlong (s.ideal i) (s.toBlowupSeq.center i) := by
  rw [vanishesAlong_iff]
  refine hmax i h (s.ideal i) ?_
  intro x hx
  have hx' := s.center_order i h hx
  rw [mem_coSupport_one_iff] at hx'
  exact hx'

def MarkedBlowupSeq.toMarkedSeq (s : MarkedBlowupSeq p I 1 E) (hmax : RadicalCenters s) :
    MarkedSeq p I E where
  toBlowupSeq := s.toBlowupSeq
  ideal := s.ideal
  boundary := s.boundary
  ideal_zero := markedSeq_ideal_zero s
  boundary_zero := markedSeq_boundary_zero s
  center_smooth := s.center_smooth
  markedOrderReductionField1 := s.markedOrderReductionField1
  ideal_vanishes := fun i h => markedSeq_ideal_vanishes_one s hmax i h
  ideal_succ := fun i h => markedSeq_ideal_succ_one s i h
  boundary_succ := s.boundary_succ

@[simp]
theorem MarkedBlowupSeq.toMarkedSeq_toBlowupSeq (s : MarkedBlowupSeq p I 1 E)
    (hmax : RadicalCenters s) :
    (s.toMarkedSeq hmax).toBlowupSeq = s.toBlowupSeq := rfl

@[simp]
theorem MarkedBlowupSeq.toMarkedSeq_finalIdeal (s : MarkedBlowupSeq p I 1 E)
    (hmax : RadicalCenters s) :
    (s.toMarkedSeq hmax).finalIdeal = s.finalIdeal := rfl

end ToMarkedSeq

end Hironaka
