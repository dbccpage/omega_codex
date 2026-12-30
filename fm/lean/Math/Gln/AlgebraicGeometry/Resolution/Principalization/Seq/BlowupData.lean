import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace Hironaka

structure BlowupData (X : Scheme.{u}) : Type (u + 1) where
  length : ℕ
  obj : ℕ → Scheme.{u}
  map : ∀ i : ℕ, obj (i + 1) ⟶ obj i
  isoZero : obj 0 ≅ X
  center : ∀ i : ℕ, (obj i).IdealSheafData
  isBlowup : ∀ i, i < length → IsBlowup (map i) (center i)

namespace BlowupData

variable {X : Scheme.{u}}

def proj (d : BlowupData X) : ∀ i : ℕ, d.obj i ⟶ X
  | 0 => d.isoZero.hom
  | (i + 1) => d.map i ≫ proj d i

@[simp]
theorem proj_zero (d : BlowupData X) : proj d 0 = d.isoZero.hom := rfl

@[simp]
theorem proj_succ (d : BlowupData X) (i : ℕ) :
    proj d (i + 1) = d.map i ≫ proj d i := rfl

private def stepDown (d : BlowupData X) (i : ℕ) : ∀ k : ℕ, d.obj (i + k) ⟶ d.obj i
  | 0 => 𝟙 (d.obj i)
  | (k + 1) => d.map (i + k) ≫ stepDown d i k

private def towerMap (d : BlowupData X) {i j : ℕ} (h : i ≤ j) : d.obj j ⟶ d.obj i :=
  eqToHom (congrArg d.obj (Nat.add_sub_cancel' h).symm) ≫ stepDown d i (j - i)

private theorem eqToHom_comp_stepDown_of_eq_zero (d : BlowupData X) (i k : ℕ)
    (h : d.obj i = d.obj (i + k)) (hk : k = 0) :
    eqToHom h ≫ stepDown d i k = 𝟙 (d.obj i) := by
  subst hk
  have h1 : stepDown d i 0 = 𝟙 (d.obj i) := rfl
  have h2 : eqToHom h = 𝟙 (d.obj i) := rfl
  rw [h1, h2]
  exact Category.id_comp (𝟙 (d.obj i))

private theorem towerMap_refl (d : BlowupData X) (i : ℕ) :
    towerMap d (le_refl i) = 𝟙 (d.obj i) :=
  eqToHom_comp_stepDown_of_eq_zero d i (i - i)
    (congrArg d.obj (Nat.add_sub_cancel' (le_refl i)).symm) (Nat.sub_self i)

private theorem stepDown_zero (d : BlowupData X) (i : ℕ) :
    stepDown d i 0 = 𝟙 (d.obj i) := rfl

private theorem stepDown_succ (d : BlowupData X) (i k : ℕ) :
    stepDown d i (k + 1) = d.map (i + k) ≫ stepDown d i k := rfl

private theorem map_comp_eqToHom (d : BlowupData X) {n m : ℕ} (h : n = m) :
    d.map n ≫ eqToHom (congrArg d.obj h) =
      eqToHom (show d.obj (n + 1) = d.obj (m + 1) by rw [h]) ≫ d.map m := by
  subst h
  simp

private theorem stepDown_congr_steps (d : BlowupData X) (i : ℕ) {k k' : ℕ} (h : k = k') :
    stepDown d i k =
      eqToHom (show d.obj (i + k) = d.obj (i + k') by rw [h]) ≫ stepDown d i k' := by
  subst h
  simp

private theorem stepDown_congr_start (d : BlowupData X) {i i' : ℕ} (h : i = i') (k : ℕ) :
    stepDown d i k =
      eqToHom (show d.obj (i + k) = d.obj (i' + k) by rw [h]) ≫ stepDown d i' k ≫
        eqToHom (show d.obj i' = d.obj i by rw [h]) := by
  subst h
  simp

private theorem stepDown_comp_stepDown (d : BlowupData X) (i a b : ℕ) :
    stepDown d (i + a) b ≫ stepDown d i a =
      eqToHom (congrArg d.obj (Nat.add_assoc i a b)) ≫ stepDown d i (a + b) := by
  induction b with
  | zero =>
      show stepDown d (i + a) 0 ≫ stepDown d i a
          = eqToHom (rfl : d.obj (i + a) = d.obj (i + a)) ≫ stepDown d i a
      rw [stepDown_zero, eqToHom_refl, Category.id_comp]
      exact Category.id_comp _
  | succ b ih =>
      rw [stepDown_succ, Category.assoc, ih, ← Category.assoc,
        map_comp_eqToHom d (Nat.add_assoc i a b), Category.assoc]
      rfl

private theorem towerMap_eq_stepDown (d : BlowupData X) {i j : ℕ} (h : i ≤ j) (k : ℕ)
    (hk : j = i + k) :
    towerMap d h = eqToHom (congrArg d.obj hk) ≫ stepDown d i k := by
  subst hk
  unfold towerMap
  rw [stepDown_congr_steps d i (show i + k - i = k by omega)]
  simp

private theorem towerMap_comp (d : BlowupData X) {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) :
    towerMap d hjl ≫ towerMap d hij = towerMap d (hij.trans hjl) := by
  rw [towerMap_eq_stepDown d hjl (l - j) (by omega), towerMap_eq_stepDown d hij (j - i) (by omega),
    towerMap_eq_stepDown d (hij.trans hjl) ((j - i) + (l - j)) (by omega),
    stepDown_congr_start d (show j = i + (j - i) by omega) (l - j)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [stepDown_comp_stepDown d i (j - i) (l - j)]
  simp

def tower (d : BlowupData X) : ℕᵒᵖ ⥤ Scheme.{u} where
  obj n := d.obj n.unop
  map f := towerMap d (leOfHom f.unop)
  map_id n := towerMap_refl d n.unop
  map_comp f g := (towerMap_comp d (leOfHom g.unop) (leOfHom f.unop)).symm

@[simp]
theorem tower_obj (d : BlowupData X) (i : ℕ) : d.tower.obj (op i) = d.obj i := rfl

private theorem stepDown_one (d : BlowupData X) (i : ℕ) :
    stepDown d i 1 = d.map i := by
  show d.map (i + 0) ≫ stepDown d i 0 = d.map i
  exact Category.comp_id _

private theorem eqToHom_comp_stepDown (d : BlowupData X) (i : ℕ) {k k' : ℕ} (h : k = k')
    (hobj : d.obj (i + k) = d.obj (i + k')) :
    eqToHom hobj ≫ stepDown d i k' = stepDown d i k := by
  subst h
  simp

private theorem towerMap_succ (d : BlowupData X) (i : ℕ) (h : i ≤ i + 1) :
    towerMap d h = d.map i := by
  have h1 : i + 1 - i = 1 := by omega
  have h2 := eqToHom_comp_stepDown d i h1
    (show d.obj (i + (i + 1 - i)) = d.obj (i + 1) by rw [h1])
  unfold towerMap
  rw [← h2, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  exact stepDown_one d i

@[simp]
theorem tower_map_succ (d : BlowupData X) (i : ℕ) :
    d.tower.map (homOfLE (Nat.le_succ i)).op = d.map i :=
  towerMap_succ d i (Nat.le_succ i)

theorem isBlowup_tower_map (d : BlowupData X) (i : ℕ) (hi : i < d.length) :
    IsBlowup (d.tower.map (homOfLE (Nat.le_succ i)).op) (d.center i) := by
  have h := d.isBlowup i hi
  rw [tower_map_succ]
  exact h

def toSeq (d : BlowupData X) : BlowupSeq X where
  length := d.length
  tower := d.tower
  isoZero := d.isoZero
  center := d.center
  isBlowup := fun i hi => isBlowup_tower_map d i hi

@[simp]
theorem toSeq_length (d : BlowupData X) : d.toSeq.length = d.length := rfl

@[simp]
theorem toSeq_tower (d : BlowupData X) : d.toSeq.tower = d.tower := rfl

theorem toSeq_obj (d : BlowupData X) (i : ℕ) : d.toSeq.obj i = d.obj i := rfl

@[simp]
theorem toSeq_center (d : BlowupData X) (i : ℕ) : d.toSeq.center i = d.center i := rfl

@[simp]
theorem toSeq_isoZero (d : BlowupData X) : d.toSeq.isoZero = d.isoZero := rfl

@[simp]
theorem toSeq_blowupMap (d : BlowupData X) (i : ℕ) : d.toSeq.blowupMap i = d.map i :=
  tower_map_succ d i

@[simp]
theorem toSeq_structMap (d : BlowupData X) (i : ℕ) : d.toSeq.structMap i = proj d i := by
  induction i with
  | zero =>
      have h0 : d.toSeq.down (Nat.zero_le 0) = 𝟙 (d.toSeq.obj 0) :=
        d.toSeq.tower.map_id (op 0)
      have h1 : d.toSeq.structMap 0 = d.toSeq.down (Nat.zero_le 0) ≫ d.toSeq.isoZero.hom :=
        BlowupSeq.structMap_def d.toSeq 0
      have h2 : d.toSeq.structMap 0 = d.toSeq.isoZero.hom := by
        rw [h1, h0, Category.id_comp]
      exact h2
  | succ j ih =>
      have h2 : d.toSeq.down (Nat.le_succ j) = d.map j :=
        (BlowupSeq.down_def d.toSeq (Nat.le_succ j)).trans (tower_map_succ d j)
      have h3 : d.toSeq.down (Nat.le_succ j) ≫ d.toSeq.structMap j
          = d.toSeq.structMap (j + 1) :=
        BlowupSeq.structMap_down d.toSeq (Nat.le_succ j)
      have h5 : d.toSeq.down (Nat.le_succ j) ≫ d.toSeq.structMap j
          = d.map j ≫ proj d j := by
        rw [h2, ih]
        exact rfl
      exact h3.symm.trans h5

def ofSeq (s : BlowupSeq X) : BlowupData X where
  length := s.length
  obj := s.obj
  map := s.blowupMap
  isoZero := s.isoZero
  center := s.center
  isBlowup := fun i hi => s.isBlowup_blowupMap i hi

@[simp]
theorem ofSeq_length (s : BlowupSeq X) : (ofSeq s).length = s.length := rfl

@[simp]
theorem ofSeq_obj (s : BlowupSeq X) (i : ℕ) : (ofSeq s).obj i = s.obj i := rfl

@[simp]
theorem ofSeq_map (s : BlowupSeq X) (i : ℕ) : (ofSeq s).map i = s.blowupMap i := rfl

@[simp]
theorem ofSeq_center (s : BlowupSeq X) (i : ℕ) : (ofSeq s).center i = s.center i := rfl

@[simp]
theorem ofSeq_isoZero (s : BlowupSeq X) : (ofSeq s).isoZero = s.isoZero := rfl

theorem ofSeq_proj (s : BlowupSeq X) (i : ℕ) : proj (ofSeq s) i = s.structMap i := by
  induction i with
  | zero =>
    have h1 : s.tower.map (homOfLE (le_refl (0 : ℕ))).op = 𝟙 (s.tower.obj (Opposite.op 0)) :=
      s.tower.map_id (Opposite.op 0)
    have h2 : s.structMap 0 = s.isoZero.hom := by
      rw [BlowupSeq.structMap_def, BlowupSeq.down_def, h1, Category.id_comp]
    exact h2.symm
  | succ i ih =>
    show (ofSeq s).map i ≫ proj (ofSeq s) i = s.structMap (i + 1)
    rw [ih]
    show s.blowupMap i ≫ s.structMap i = s.structMap (i + 1)
    rw [BlowupSeq.blowupMap_eq_down, BlowupSeq.structMap_down]

end BlowupData

def emptyBlowupData (X : Scheme.{u}) : BlowupData X where
  length := 0
  obj := fun _ => X
  map := fun _ => 𝟙 X
  isoZero := Iso.refl X
  center := fun _ => ⊤
  isBlowup := fun i hi => absurd hi (Nat.not_lt_zero i)

@[simp]
theorem emptyBlowupData_length (X : Scheme.{u}) : (emptyBlowupData X).length = 0 := rfl

@[simp]
theorem emptyBlowupData_obj (X : Scheme.{u}) (i : ℕ) : (emptyBlowupData X).obj i = X := rfl

@[simp]
theorem emptyBlowupData_map (X : Scheme.{u}) (i : ℕ) : (emptyBlowupData X).map i = 𝟙 X := rfl

@[simp]
theorem emptyBlowupData_center (X : Scheme.{u}) (i : ℕ) : (emptyBlowupData X).center i = ⊤ := rfl

@[simp]
theorem emptyBlowupData_isoZero (X : Scheme.{u}) :
    (emptyBlowupData X).isoZero = Iso.refl X := rfl

structure MarkedBlowupData {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) extends BlowupData X where
  proj : ∀ i : ℕ, toBlowupData.obj i ⟶ X
  proj_zero : proj 0 = toBlowupData.isoZero.hom
  proj_succ : ∀ i : ℕ, proj (i + 1) = toBlowupData.map i ≫ proj i
  ideal : ∀ i : ℕ, (toBlowupData.obj i).IdealSheafData
  boundary : ∀ i : ℕ, List (toBlowupData.obj i).IdealSheafData
  ideal_zero : ideal 0 = I.comap toBlowupData.isoZero.hom
  boundary_zero : boundary 0 = E.map (fun D => D.comap toBlowupData.isoZero.hom)
  center_order : ∀ i, i < toBlowupData.length →
    ((toBlowupData.center i).support : Set ↥(toBlowupData.obj i)) ⊆ coSupport (ideal i) m
  center_smooth : ∀ i, i < toBlowupData.length →
    AlgebraicGeometry.Smooth ((toBlowupData.center i).subschemeι ≫ proj i ≫ p)
  markedOrderReductionField1 : ∀ i, i < toBlowupData.length →
    CoordinatesDef1 (proj i ≫ p) (toBlowupData.center i) (boundary i)
  ideal_succ : ∀ i, i < toBlowupData.length →
    exceptionalIdeal (toBlowupData.map i) (toBlowupData.center i) ^ m * ideal (i + 1) =
      (ideal i).comap (toBlowupData.map i)
  boundary_succ : ∀ i, i < toBlowupData.length →
    boundary (i + 1) =
      (boundary i).map (strictTransform (toBlowupData.map i) (toBlowupData.center i)) ++
        [exceptionalIdeal (toBlowupData.map i) (toBlowupData.center i)]

namespace MarkedBlowupData

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem proj_eq (d : MarkedBlowupData p I m E) (i : ℕ) :
    d.proj i = BlowupData.proj d.toBlowupData i := by
  induction i with
  | zero =>
      rw [BlowupData.proj_zero]
      exact d.proj_zero
  | succ i ih =>
      rw [d.proj_succ i, BlowupData.proj_succ, ih]

theorem proj_eq_structMap (d : MarkedBlowupData p I m E) (i : ℕ) :
    d.proj i = d.toBlowupData.toSeq.structMap i :=
  (d.proj_eq i).trans (BlowupData.toSeq_structMap d.toBlowupData i).symm

private theorem toMarkedSeq_center_order_aux (d : MarkedBlowupData p I m E) (i : ℕ)
    (hi : i < d.toBlowupData.length) :
    ((d.toBlowupData.center i).support : Set ↥(d.toBlowupData.obj i)) ⊆
      coSupport (d.ideal i) m :=
  d.center_order i hi

private theorem toMarkedSeq_center_smooth_aux (d : MarkedBlowupData p I m E) (i : ℕ)
    (hi : i < d.toBlowupData.length) :
    AlgebraicGeometry.Smooth
      ((d.toBlowupData.center i).subschemeι ≫ d.toBlowupData.toSeq.structMap i ≫ p) := by
  have h := d.center_smooth i hi
  rw [proj_eq_structMap d i] at h
  exact h

private theorem seq_lemma15 (d : MarkedBlowupData p I m E) (i : ℕ)
    (hi : i < d.toBlowupData.length) :
    CoordinatesDef1 (d.toBlowupData.toSeq.structMap i ≫ p) (d.toBlowupData.center i)
      (d.boundary i) := by
  have h := d.markedOrderReductionField1 i hi
  rw [d.proj_eq_structMap i] at h
  exact h

private theorem toMarkedSeq_ideal_succ_aux (d : MarkedBlowupData p I m E) (i : ℕ)
    (hi : i < d.toBlowupData.length) :
    exceptionalIdeal (d.toBlowupData.toSeq.blowupMap i)
          (show (d.toBlowupData.toSeq.obj i).IdealSheafData from d.toBlowupData.center i) ^ m *
        (show (d.toBlowupData.toSeq.obj (i + 1)).IdealSheafData from d.ideal (i + 1)) =
      (show (d.toBlowupData.toSeq.obj i).IdealSheafData from d.ideal i).comap
        (d.toBlowupData.toSeq.blowupMap i) := by
  have key := d.ideal_succ i hi
  have h : d.toBlowupData.toSeq.blowupMap i = d.toBlowupData.map i :=
    BlowupData.toSeq_blowupMap d.toBlowupData i
  rw [h]
  exact key

private theorem toMarkedSeq_boundary_succ_aux (d : MarkedBlowupData p I m E) (i : ℕ)
    (hi : i < d.toBlowupData.length) :
    d.boundary (i + 1) =
      (d.boundary i).map
          (strictTransform (d.toBlowupData.toSeq.blowupMap i) (d.toBlowupData.center i)) ++
        [exceptionalIdeal (d.toBlowupData.toSeq.blowupMap i) (d.toBlowupData.center i)] := by
  have key := d.boundary_succ i hi
  have h : d.toBlowupData.toSeq.blowupMap i = d.toBlowupData.map i :=
    BlowupData.toSeq_blowupMap d.toBlowupData i
  rw [h]
  exact key

def toMarkedSeq (d : MarkedBlowupData p I m E) : MarkedBlowupSeq p I m E where
  toBlowupSeq := d.toBlowupData.toSeq
  ideal := d.ideal
  boundary := d.boundary
  ideal_zero := d.ideal_zero
  boundary_zero := d.boundary_zero
  center_smooth := fun i hi => toMarkedSeq_center_smooth_aux d i hi
  markedOrderReductionField1 := fun i hi => seq_lemma15 d i hi
  center_order := fun i hi => toMarkedSeq_center_order_aux d i hi
  ideal_succ := fun i hi => toMarkedSeq_ideal_succ_aux d i hi
  boundary_succ := fun i hi => toMarkedSeq_boundary_succ_aux d i hi

@[simp]
theorem toMarkedSeq_toBlowupSeq (d : MarkedBlowupData p I m E) :
    d.toMarkedSeq.toBlowupSeq = d.toBlowupData.toSeq := rfl

@[simp]
theorem toMarkedSeq_length (d : MarkedBlowupData p I m E) :
    d.toMarkedSeq.toBlowupSeq.length = d.toBlowupData.length := rfl

theorem toMarkedSeq_obj (d : MarkedBlowupData p I m E) (i : ℕ) :
    d.toMarkedSeq.toBlowupSeq.obj i = d.toBlowupData.obj i := rfl

@[simp]
theorem toMarkedSeq_ideal (d : MarkedBlowupData p I m E) (i : ℕ) :
    d.toMarkedSeq.ideal i = d.ideal i := rfl

@[simp]
theorem toMarkedSeq_boundary (d : MarkedBlowupData p I m E) (i : ℕ) :
    d.toMarkedSeq.boundary i = d.boundary i := rfl

@[simp]
theorem toMarkedSeq_center (d : MarkedBlowupData p I m E) (i : ℕ) :
    d.toMarkedSeq.toBlowupSeq.center i = d.toBlowupData.center i := rfl

theorem toMarkedSeq_blowupMap (d : MarkedBlowupData p I m E) (i : ℕ) :
    d.toMarkedSeq.toBlowupSeq.blowupMap i = d.toBlowupData.map i :=
  BlowupData.toSeq_blowupMap d.toBlowupData i

theorem toMarkedSeq_structMap (d : MarkedBlowupData p I m E) (i : ℕ) :
    d.toMarkedSeq.toBlowupSeq.structMap i = d.proj i :=
  (BlowupData.toSeq_structMap d.toBlowupData i).trans (d.proj_eq i).symm

@[simp]
theorem toMarkedSeq_stageMap (d : MarkedBlowupData p I m E) (i : ℕ) :
    d.toMarkedSeq.stageMap i = d.proj i ≫ p := by
  rw [MarkedBlowupSeq.stageMap_eq, toMarkedSeq_structMap]
  rfl

@[simp]
theorem toMarkedSeq_finalIdeal (d : MarkedBlowupData p I m E) :
    d.toMarkedSeq.finalIdeal = d.ideal d.toBlowupData.length := rfl

private theorem ofMarkedSeq_proj_zero_aux (s : MarkedBlowupSeq p I m E) :
    s.toBlowupSeq.structMap 0 = (BlowupData.ofSeq s.toBlowupSeq).isoZero.hom := by
  have h1 : s.toBlowupSeq.tower.map (homOfLE (le_refl (0 : ℕ))).op
      = 𝟙 (s.toBlowupSeq.tower.obj (Opposite.op 0)) :=
    s.toBlowupSeq.tower.map_id (Opposite.op 0)
  show s.toBlowupSeq.structMap 0 = s.toBlowupSeq.isoZero.hom
  rw [BlowupSeq.structMap_def, BlowupSeq.down_def, h1, Category.id_comp]

private theorem ofMarkedSeq_proj_succ_aux (s : MarkedBlowupSeq p I m E) (i : ℕ) :
    s.toBlowupSeq.structMap (i + 1) =
      (BlowupData.ofSeq s.toBlowupSeq).map i ≫ s.toBlowupSeq.structMap i := by
  show s.toBlowupSeq.structMap (i + 1)
      = s.toBlowupSeq.blowupMap i ≫ s.toBlowupSeq.structMap i
  rw [BlowupSeq.blowupMap_eq_down, BlowupSeq.structMap_down]

def ofMarkedSeq (s : MarkedBlowupSeq p I m E) : MarkedBlowupData p I m E where
  toBlowupData := BlowupData.ofSeq s.toBlowupSeq
  proj := fun i => s.toBlowupSeq.structMap i
  proj_zero := ofMarkedSeq_proj_zero_aux s
  proj_succ := fun i => ofMarkedSeq_proj_succ_aux s i
  ideal := s.ideal
  boundary := s.boundary
  ideal_zero := s.ideal_zero
  boundary_zero := s.boundary_zero
  center_order := fun i hi => s.center_order i hi
  center_smooth := fun i hi => s.center_smooth i hi
  markedOrderReductionField1 := fun i hi => s.markedOrderReductionField1 i hi
  ideal_succ := fun i hi => s.ideal_succ i hi
  boundary_succ := fun i hi => s.boundary_succ i hi

@[simp]
theorem ofMarkedSeq_toBlowupData (s : MarkedBlowupSeq p I m E) :
    (ofMarkedSeq s).toBlowupData = BlowupData.ofSeq s.toBlowupSeq := rfl

@[simp]
theorem ofMarkedSeq_length (s : MarkedBlowupSeq p I m E) :
    (ofMarkedSeq s).toBlowupData.length = s.toBlowupSeq.length := rfl

@[simp]
theorem ofMarkedSeq_proj (s : MarkedBlowupSeq p I m E) (i : ℕ) :
    (ofMarkedSeq s).proj i = s.toBlowupSeq.structMap i := rfl

@[simp]
theorem ofMarkedSeq_map (s : MarkedBlowupSeq p I m E) (i : ℕ) :
    (ofMarkedSeq s).toBlowupData.map i = s.toBlowupSeq.blowupMap i := rfl

@[simp]
theorem ofMarkedSeq_ideal (s : MarkedBlowupSeq p I m E) (i : ℕ) :
    (ofMarkedSeq s).ideal i = s.ideal i := rfl

@[simp]
theorem ofMarkedSeq_boundary (s : MarkedBlowupSeq p I m E) (i : ℕ) :
    (ofMarkedSeq s).boundary i = s.boundary i := rfl

@[simp]
theorem ofMarkedSeq_center (s : MarkedBlowupSeq p I m E) (i : ℕ) :
    (ofMarkedSeq s).toBlowupData.center i = s.toBlowupSeq.center i := rfl

end MarkedBlowupData

def emptyMarkedData {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) : MarkedBlowupData p I m E where
  toBlowupData := emptyBlowupData X
  proj := fun _ => 𝟙 X
  proj_zero := rfl
  proj_succ := fun _ => (Category.id_comp _).symm
  ideal := fun _ => I
  boundary := fun _ => E
  ideal_zero := (Scheme.IdealSheafData.comap_id I).symm
  boundary_zero := by simp [Scheme.IdealSheafData.comap_id]
  center_order := fun i hi => absurd hi (Nat.not_lt_zero i)
  center_smooth := fun i hi => absurd hi (Nat.not_lt_zero i)
  markedOrderReductionField1 := fun i hi => absurd hi (Nat.not_lt_zero i)
  ideal_succ := fun i hi => absurd hi (Nat.not_lt_zero i)
  boundary_succ := fun i hi => absurd hi (Nat.not_lt_zero i)

@[simp]
theorem emptyMarkedData_toBlowupData {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (emptyMarkedData p I m E).toBlowupData = emptyBlowupData X := rfl

@[simp]
theorem emptyMarkedData_length {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (emptyMarkedData p I m E).toBlowupData.length = 0 := rfl

@[simp]
theorem emptyMarkedData_obj {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (emptyMarkedData p I m E).toBlowupData.obj i = X := rfl

@[simp]
theorem emptyMarkedData_center {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (emptyMarkedData p I m E).toBlowupData.center i = ⊤ := rfl

@[simp]
theorem emptyMarkedData_proj {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (emptyMarkedData p I m E).proj i = 𝟙 X := rfl

@[simp]
theorem emptyMarkedData_ideal {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (emptyMarkedData p I m E).ideal i = I := rfl

@[simp]
theorem emptyMarkedData_boundary {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (i : ℕ) :
    (emptyMarkedData p I m E).boundary i = E := rfl

@[simp]
theorem emptyMarkedData_toMarkedSeq_length {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (emptyMarkedData p I m E).toMarkedSeq.toBlowupSeq.length = 0 := rfl

end Hironaka
