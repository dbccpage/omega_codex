import Aleph.«1.2.0.0.47.TorsorAndOperations»

/-!
# Finite groupoid coordinates: Hom(x, y) is in bijection with Aut(root)

Sources (read-only):
* TFQM at revision `127b1519ded2786543d727ecb666dcdf079c1795`, path
  `code/rust/quality/category_homology/proofs/FiniteGroupoid.lean` (a Mathlib file built on
  `Mathlib.CategoryTheory.Groupoid`, with `classical` in its checks and a noncomputable
  `coordinateEquiv`).
* PFP at revision `8050c66900899771766f33e8f5fdd200b7dd9120`, path
  `code/rust/core_category_theory/src/finite_groupoid.rs` (`components`,
  `component_arrow_coordinate`, `matrix_coordinates`, `is_connected_thin`).

This module is a Lean 4.33 core-only reconstruction from the statements, not a copy. There is
no Mathlib category, no `Classical.choice` and no choice of connectors: connectors are data,
as in the Rust code.

Layer: formal distinction. A groupoid with chosen connectors `p x : R ⟶ x` from a root `R`
identifies every arrow set `Hom x y` with the isotropy group `Aut R`, compatibly with
identities, composition and inverses. It is not an operational specification (the Rust
component search is not carried), not a structural obstruction and not a performed
witnessing.

Content.
* `Grpd`: a groupoid with dependent arrow types, diagrammatic composition `comp f g`
  (first `f`, then `g`, the convention of the Rust `compose(f, g)` and of Mathlib `≫`), and
  the five laws. `related_equivalence`: being joined by an arrow is an equivalence relation.
* `coordinate px py f = (px ≫ f) ≫ py⁻¹` and `reconstruct px py h = (px⁻¹ ≫ h) ≫ py`;
  `reconstruct_coordinate`, `coordinate_reconstruct` and `coordinateBij` give the bijection
  `Hom x y ≃ Aut R` as a pair of functions with both inverse laws;
  `coordinate_identity`, `coordinate_composition`, `coordinate_inverse` give the identity,
  composition and inverse laws; `coordinate_change_connectors` gives the effect of
  changing connectors (left and right translation in `Aut R`).
* `thin_from_root`, `root_from_thin`: all parallel arrows `x ⟶ y` are equal iff `Aut R` is a
  subsingleton. `ConnectedThin` (nonempty, every arrow set has exactly one element);
  `connectedThin_iff_root`: with connectors from `R` to every object, the groupoid is
  connected-thin iff `Aut R` is a subsingleton; `not_connectedThin_of_empty`.
* `Table`: a groupoid presented by finite tables (objects `Fin nObj`, arrows `Fin nArr`,
  `src`, `tgt`, `ident`, `comp`, `inv`), its decidable law set `Table.Laws`, the groupoid
  `Table.toGrpd` built from a lawful table, the admission `Table.accept` with
  `accept_isSome_iff`, the table coordinate `Table.coord` (the Rust `p_y^-1 g p_x`) with
  `table_coord_isotropy` and `table_coord_injective`, and `table_connectedThin_iff` (connected-thin iff the root has a
  single endo-arrow, the Rust `is_connected_thin` criterion, with connectors as data).
* `c2Action`: the action groupoid of `C2` on `Bool` from `TorsorAndOperations`;
  `c2Action_connectedThin` from `c2Act_free` through `connectedThin_iff_root`, and
  `c2Action_hom_eq_displacement` recovering the forward direction of
  `c2Displacement_unique` (DER-02) from thinness. This is the sense in which the module
  generalises the two-position C2 torsor.

Fixtures (table laws, connectors, counts and coordinates decided by `decide`):
* `s3` (one object, `Aut = S3`), lawful and non-abelian (`s3_laws`, `s3_nonabelian`).
* `s3Pair` (two objects, every arrow set a copy of `S3`): lawful, connectors `0 ⟶ x`,
  `|Hom 0 1| = |Aut 0| = 6`, the six coordinates of `Hom 0 1` are the six distinct elements
  of `Aut 0`, composition law instance with a non-commuting pair, not connected-thin.
* `pair3` (three objects, one arrow between any two): lawful and connected-thin.
* `c3` lawful and not connected-thin (three endo-arrows, the Rust C3 test).
Negative fixtures: `discrete2` (two objects, identities only) has a trivial `Aut 0` but is
not connected-thin, so connectors cannot be dropped from `connectedThin_iff_root`;
`monoidZ` (the idempotent monoid `{1, z}` with identity dagger) and `c3BadInv` (C3 with the
identity as inverse) are refused by `accept`.

Admissions: `S0_lean_core_host`; the chosen carrier (objects and arrows are `Fin`
indices, composition is a total table read only on composable pairs); connectors are
supplied as data and checked, never selected; the five groupoid laws as the definition of a
groupoid; `DecidableEq` on `Fin`.

Restated: (1) the legacy `coordinate px py f = px ≫ f ≫ inv py` is kept with the same
orientation; the Rust `p_y^-1 g p_x` is the same arrow in composition-after notation.
(2) The legacy `coordinateEquiv` is noncomputable over Mathlib `Equiv`; here `coordinateBij`
is a computable pair of functions with two inverse laws. (3) The legacy `checks` and
`checks_true_iff` decide the inverse laws by `classical`; here `Table.Laws` is decidable
by construction and the admission returns the groupoid exactly when it holds. (4) The legacy
`empty_not_connected_thin` states `¬ (0 = 1 ∧ isotropy = 1)`, which carries no groupoid
content; it is restated as `not_connectedThin_of_empty` on an actual groupoid with no
objects. (5) The legacy `removal_progress` is a fact about natural numbers used by the
component loop; it is not carried. (6) `thin_from_root` is extended to an iff
(`root_from_thin`) and to `connectedThin_iff_root`.

Left out: the Rust deterministic component search (least remaining root, least
connector), `matrix_coordinates` as a full map, the 64-arrow budget, the dagger structure
from which the Rust groupoid is built, the legacy `groupoidOfLaws` into Mathlib, and the
statement that connected-thin is the criterion for a simple complex groupoid algebra (no
algebra is built here; that is standard mathematics, not checked).

No minimum or bound is claimed.
-/

namespace WitnessedDifference.GroupoidCoordinates

open OmegaCodex.TorsorAndOperations

/-! ## Groupoids with dependent arrow types -/

/-- A groupoid: objects, arrow types, identities, diagrammatic composition `comp f g`
(first `f`, then `g`), inverses, and the five laws. -/
structure Grpd where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (x : Obj) → Hom x x
  comp : {x y z : Obj} → Hom x y → Hom y z → Hom x z
  inv : {x y : Obj} → Hom x y → Hom y x
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id x) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id y) = f
  assoc : ∀ {w x y z : Obj} (f : Hom w x) (g : Hom x y) (h : Hom y z),
    comp (comp f g) h = comp f (comp g h)
  comp_inv : ∀ {x y : Obj} (f : Hom x y), comp f (inv f) = id x
  inv_comp : ∀ {x y : Obj} (f : Hom x y), comp (inv f) f = id y

variable (G : Grpd)

theorem inv_comp_cancel {x y z : G.Obj} (f : G.Hom x y) (g : G.Hom y z) :
    G.comp (G.inv f) (G.comp f g) = g := by
  rw [← G.assoc, G.inv_comp, G.id_comp]

theorem comp_inv_cancel {x y z : G.Obj} (f : G.Hom x y) (g : G.Hom x z) :
    G.comp f (G.comp (G.inv f) g) = g := by
  rw [← G.assoc, G.comp_inv, G.id_comp]

/-- Inverses are unique: a right inverse is the inverse. -/
theorem inv_eq_of_comp_eq_id {x y : G.Obj} (f : G.Hom x y) (g : G.Hom y x)
    (h : G.comp f g = G.id x) : g = G.inv f := by
  have e : G.comp (G.inv f) (G.comp f g) = G.comp (G.inv f) (G.id x) := by rw [h]
  rw [inv_comp_cancel, G.comp_id] at e
  exact e

theorem inv_comp_rev {x y z : G.Obj} (f : G.Hom x y) (g : G.Hom y z) :
    G.inv (G.comp f g) = G.comp (G.inv g) (G.inv f) := by
  apply Eq.symm
  apply inv_eq_of_comp_eq_id
  rw [G.assoc, comp_inv_cancel, G.comp_inv]

/-! ## Being joined by an arrow -/

def Related (x y : G.Obj) : Prop := Nonempty (G.Hom x y)

theorem related_refl (x : G.Obj) : Related G x x := ⟨G.id x⟩

theorem related_symm {x y : G.Obj} (h : Related G x y) : Related G y x := by
  obtain ⟨f⟩ := h
  exact ⟨G.inv f⟩

theorem related_trans {x y z : G.Obj} (h : Related G x y) (k : Related G y z) :
    Related G x z := by
  obtain ⟨f⟩ := h
  obtain ⟨g⟩ := k
  exact ⟨G.comp f g⟩

theorem related_equivalence : Equivalence (Related G) :=
  ⟨related_refl G, related_symm G, related_trans G⟩

/-! ## Coordinates in the isotropy group of a root -/

/-- `coordinate px py f = (px ≫ f) ≫ py⁻¹`, an endo-arrow of the root `R`. -/
def coordinate {R x y : G.Obj} (px : G.Hom R x) (py : G.Hom R y) (f : G.Hom x y) :
    G.Hom R R :=
  G.comp (G.comp px f) (G.inv py)

/-- `reconstruct px py h = (px⁻¹ ≫ h) ≫ py`, an arrow `x ⟶ y`. -/
def reconstruct {R x y : G.Obj} (px : G.Hom R x) (py : G.Hom R y) (h : G.Hom R R) :
    G.Hom x y :=
  G.comp (G.comp (G.inv px) h) py

theorem reconstruct_coordinate {R x y : G.Obj} (px : G.Hom R x) (py : G.Hom R y)
    (f : G.Hom x y) : reconstruct G px py (coordinate G px py f) = f := by
  unfold reconstruct coordinate
  simp only [G.assoc, G.inv_comp, G.comp_id, inv_comp_cancel]

theorem coordinate_reconstruct {R x y : G.Obj} (px : G.Hom R x) (py : G.Hom R y)
    (h : G.Hom R R) : coordinate G px py (reconstruct G px py h) = h := by
  unfold reconstruct coordinate
  simp only [G.assoc, G.comp_inv, G.comp_id, comp_inv_cancel]

/-- A bijection as a pair of functions with both inverse laws. -/
structure Bij (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- `Hom x y` is in bijection with `Aut R`, computably, from the connectors. -/
def coordinateBij {R x y : G.Obj} (px : G.Hom R x) (py : G.Hom R y) :
    Bij (G.Hom x y) (G.Hom R R) where
  toFun := coordinate G px py
  invFun := reconstruct G px py
  left_inv := reconstruct_coordinate G px py
  right_inv := coordinate_reconstruct G px py

theorem coordinate_injective {R x y : G.Obj} (px : G.Hom R x) (py : G.Hom R y)
    (f g : G.Hom x y) (h : coordinate G px py f = coordinate G px py g) : f = g := by
  rw [← reconstruct_coordinate G px py f, h, reconstruct_coordinate]

theorem coordinate_surjective {R x y : G.Obj} (px : G.Hom R x) (py : G.Hom R y)
    (h : G.Hom R R) : ∃ f : G.Hom x y, coordinate G px py f = h :=
  ⟨reconstruct G px py h, coordinate_reconstruct G px py h⟩

theorem coordinate_identity {R x : G.Obj} (px : G.Hom R x) :
    coordinate G px px (G.id x) = G.id R := by
  unfold coordinate
  rw [G.comp_id, G.comp_inv]

theorem coordinate_composition {R x y z : G.Obj} (px : G.Hom R x) (py : G.Hom R y)
    (pz : G.Hom R z) (f : G.Hom x y) (g : G.Hom y z) :
    coordinate G px pz (G.comp f g) =
      G.comp (coordinate G px py f) (coordinate G py pz g) := by
  unfold coordinate
  simp only [G.assoc, inv_comp_cancel]

theorem coordinate_inverse {R x y : G.Obj} (px : G.Hom R x) (py : G.Hom R y)
    (f : G.Hom x y) :
    coordinate G py px (G.inv f) = G.inv (coordinate G px py f) := by
  apply inv_eq_of_comp_eq_id
  unfold coordinate
  simp only [G.assoc, inv_comp_cancel, comp_inv_cancel, G.comp_inv]

/-- Changing the connectors by `a ≫ px`, `b ≫ py` translates coordinates on the left by
`a` and on the right by `b⁻¹`. -/
theorem coordinate_change_connectors {R' R x y : G.Obj} (a b : G.Hom R' R)
    (px : G.Hom R x) (py : G.Hom R y) (f : G.Hom x y) :
    coordinate G (G.comp a px) (G.comp b py) f =
      G.comp (G.comp a (coordinate G px py f)) (G.inv b) := by
  unfold coordinate
  rw [inv_comp_rev]
  simp only [G.assoc]

/-! ## Thinness and the connected-thin criterion -/

theorem thin_from_root {R x y : G.Obj} (px : G.Hom R x) (py : G.Hom R y)
    (h : ∀ a b : G.Hom R R, a = b) (f g : G.Hom x y) : f = g :=
  coordinate_injective G px py f g (h _ _)

theorem root_from_thin {R x y : G.Obj} (px : G.Hom R x) (py : G.Hom R y)
    (h : ∀ f g : G.Hom x y, f = g) (a b : G.Hom R R) : a = b := by
  rw [← coordinate_reconstruct G px py a, ← coordinate_reconstruct G px py b,
    h (reconstruct G px py a) (reconstruct G px py b)]

/-- Connected-thin: some object exists and every arrow set has exactly one element. -/
def ConnectedThin : Prop :=
  Nonempty G.Obj ∧ ∀ x y : G.Obj, Nonempty (G.Hom x y) ∧ ∀ f g : G.Hom x y, f = g

/-- With connectors from a root to every object, connected-thin is equivalent to a
subsingleton isotropy group at the root. -/
theorem connectedThin_iff_root (R : G.Obj) (p : (x : G.Obj) → G.Hom R x) :
    ConnectedThin G ↔ ∀ a b : G.Hom R R, a = b := by
  constructor
  · intro h
    exact (h.2 R R).2
  · intro h
    refine ⟨⟨R⟩, fun x y => ⟨⟨reconstruct G (p x) (p y) (G.id R)⟩, ?_⟩⟩
    exact thin_from_root G (p x) (p y) h

theorem not_connectedThin_of_empty (h : G.Obj → False) : ¬ ConnectedThin G := by
  intro c
  obtain ⟨x⟩ := c.1
  exact h x

/-! ## Groupoids presented by finite tables -/

/-- A table presentation: objects `Fin nObj`, arrows `Fin nArr`, and total tables for
source, target, identity, composition (read on composable pairs only) and inverse. -/
structure Table where
  nObj : Nat
  nArr : Nat
  src : Fin nArr → Fin nObj
  tgt : Fin nArr → Fin nObj
  ident : Fin nObj → Fin nArr
  comp : Fin nArr → Fin nArr → Fin nArr
  inv : Fin nArr → Fin nArr

/-- The groupoid laws of a table, as a decidable proposition. -/
@[reducible] def Table.Laws (T : Table) : Prop :=
  (∀ x, T.src (T.ident x) = x ∧ T.tgt (T.ident x) = x) ∧
  (∀ f g, T.tgt f = T.src g → T.src (T.comp f g) = T.src f ∧ T.tgt (T.comp f g) = T.tgt g) ∧
  (∀ f, T.comp (T.ident (T.src f)) f = f ∧ T.comp f (T.ident (T.tgt f)) = f) ∧
  (∀ f g h, T.tgt f = T.src g → T.tgt g = T.src h →
    T.comp (T.comp f g) h = T.comp f (T.comp g h)) ∧
  (∀ f, T.src (T.inv f) = T.tgt f ∧ T.tgt (T.inv f) = T.src f) ∧
  (∀ f, T.comp f (T.inv f) = T.ident (T.src f) ∧ T.comp (T.inv f) f = T.ident (T.tgt f))

/-- The groupoid of a lawful table: `Hom x y` is the set of arrow indices from `x` to `y`. -/
def Table.toGrpd (T : Table) (h : T.Laws) : Grpd where
  Obj := Fin T.nObj
  Hom x y := {f : Fin T.nArr // T.src f = x ∧ T.tgt f = y}
  id x := ⟨T.ident x, h.1 x⟩
  comp f g := ⟨T.comp f.1 g.1,
    (h.2.1 f.1 g.1 (f.2.2.trans g.2.1.symm)).1.trans f.2.1,
    (h.2.1 f.1 g.1 (f.2.2.trans g.2.1.symm)).2.trans g.2.2⟩
  inv f := ⟨T.inv f.1, (h.2.2.2.2.1 f.1).1.trans f.2.2, (h.2.2.2.2.1 f.1).2.trans f.2.1⟩
  id_comp := by
    intro x y f
    obtain ⟨f, hs, ht⟩ := f
    subst hs; subst ht
    exact Subtype.ext (h.2.2.1 f).1
  comp_id := by
    intro x y f
    obtain ⟨f, hs, ht⟩ := f
    subst hs; subst ht
    exact Subtype.ext (h.2.2.1 f).2
  assoc := by
    intro w x y z f g k
    exact Subtype.ext (h.2.2.2.1 f.1 g.1 k.1 (f.2.2.trans g.2.1.symm)
      (g.2.2.trans k.2.1.symm))
  comp_inv := by
    intro x y f
    obtain ⟨f, hs, ht⟩ := f
    subst hs; subst ht
    exact Subtype.ext (h.2.2.2.2.2 f).1
  inv_comp := by
    intro x y f
    obtain ⟨f, hs, ht⟩ := f
    subst hs; subst ht
    exact Subtype.ext (h.2.2.2.2.2 f).2

/-- Admission: the table's groupoid exactly when the laws hold, otherwise a refusal. -/
def Table.accept (T : Table) : Option Grpd :=
  if h : T.Laws then some (T.toGrpd h) else none

theorem accept_isSome_iff (T : Table) : (T.accept).isSome = true ↔ T.Laws := by
  unfold Table.accept
  constructor
  · intro h
    by_cases hl : T.Laws
    · exact hl
    · rw [dif_neg hl] at h
      cases h
  · intro hl
    rw [dif_pos hl]
    rfl

theorem accept_eq_none (T : Table) (h : ¬ T.Laws) : T.accept = none := by
  unfold Table.accept
  rw [dif_neg h]

/-- Connectors from a root `r` as data: `p x` is an arrow index from `r` to `x`. -/
@[reducible] def Table.Connectors (T : Table) (r : Fin T.nObj) (p : Fin T.nObj → Fin T.nArr) :
    Prop :=
  ∀ x, T.src (p x) = r ∧ T.tgt (p x) = x

instance (T : Table) (r : Fin T.nObj) (p : Fin T.nObj → Fin T.nArr) :
    Decidable (T.Connectors r p) :=
  inferInstanceAs (Decidable (∀ x, T.src (p x) = r ∧ T.tgt (p x) = x))

def Table.conn (T : Table) (h : T.Laws) (r : Fin T.nObj) (p : Fin T.nObj → Fin T.nArr)
    (hp : T.Connectors r p) (x : Fin T.nObj) : (T.toGrpd h).Hom r x :=
  ⟨p x, hp x⟩

/-- The table coordinate of an arrow index `g`: `(px ≫ g) ≫ py⁻¹` (the Rust
`p_y^-1 g p_x`). -/
def Table.coord (T : Table) (px py g : Fin T.nArr) : Fin T.nArr :=
  T.comp (T.comp px g) (T.inv py)

/-- On a lawful table the coordinate of an arrow `x ⟶ y` is an endo-arrow of the root: the
Rust refusal `MissingStructure` for a coordinate outside the isotropy cannot occur. -/
theorem table_coord_isotropy (T : Table) (h : T.Laws) {R x y : Fin T.nObj}
    (px py g : Fin T.nArr) (hpx : T.src px = R ∧ T.tgt px = x)
    (hpy : T.src py = R ∧ T.tgt py = y) (hg : T.src g = x ∧ T.tgt g = y) :
    T.src (T.coord px py g) = R ∧ T.tgt (T.coord px py g) = R :=
  (coordinate (T.toGrpd h) ⟨px, hpx⟩ ⟨py, hpy⟩ ⟨g, hg⟩).2

/-- On a lawful table, distinct arrows `x ⟶ y` have distinct table coordinates. -/
theorem table_coord_injective (T : Table) (h : T.Laws) {R x y : Fin T.nObj}
    (px py g g' : Fin T.nArr) (hpx : T.src px = R ∧ T.tgt px = x)
    (hpy : T.src py = R ∧ T.tgt py = y) (hg : T.src g = x ∧ T.tgt g = y)
    (hg' : T.src g' = x ∧ T.tgt g' = y) (e : T.coord px py g = T.coord px py g') :
    g = g' :=
  congrArg Subtype.val (coordinate_injective (T.toGrpd h) ⟨px, hpx⟩ ⟨py, hpy⟩ ⟨g, hg⟩ ⟨g', hg'⟩
    (Subtype.ext e))

/-- The root has a single endo-arrow. -/
@[reducible] def Table.RootThin (T : Table) (r : Fin T.nObj) : Prop :=
  ∀ a b : Fin T.nArr, T.src a = r → T.tgt a = r → T.src b = r → T.tgt b = r → a = b

instance (T : Table) (r : Fin T.nObj) : Decidable (T.RootThin r) :=
  inferInstanceAs (Decidable (∀ a b : Fin T.nArr,
    T.src a = r → T.tgt a = r → T.src b = r → T.tgt b = r → a = b))

/-- The Rust `is_connected_thin` criterion with connectors as data: a lawful table with
connectors from `r` is connected-thin iff `r` has a single endo-arrow. -/
theorem table_connectedThin_iff (T : Table) (h : T.Laws) (r : Fin T.nObj)
    (p : Fin T.nObj → Fin T.nArr) (hp : T.Connectors r p) :
    ConnectedThin (T.toGrpd h) ↔ T.RootThin r := by
  rw [connectedThin_iff_root (T.toGrpd h) r (T.conn h r p hp)]
  constructor
  · intro k a b sa ta sb tb
    have e := k ⟨a, sa, ta⟩ ⟨b, sb, tb⟩
    exact congrArg Subtype.val e
  · intro k a b
    exact Subtype.ext (k a.1 b.1 a.2.1 a.2.2 b.2.1 b.2.2)

/-- Number of arrow indices from `x` to `y`. -/
def Table.homCount (T : Table) (x y : Fin T.nObj) : Nat :=
  (List.finRange T.nArr).countP (fun f => decide (T.src f = x ∧ T.tgt f = y))

/-! ## The action groupoid of C2 on Bool -/

theorem c2Act_back {g : C2} {x y : Bool} (h : c2Act g x = y) : c2Act g y = x := by
  subst h
  rw [← c2Act_mul, c2Mul_self_inv]
  rfl

def c2Action : Grpd where
  Obj := Bool
  Hom x y := {g : C2 // c2Act g x = y}
  id _ := ⟨.e, rfl⟩
  comp f g := ⟨c2Mul g.1 f.1, by rw [c2Act_mul, f.2, g.2]⟩
  inv f := ⟨f.1, c2Act_back f.2⟩
  id_comp f := Subtype.ext (c2Mul_id_right f.1)
  comp_id f := Subtype.ext (c2Mul_id_left f.1)
  assoc f g k := Subtype.ext (c2Mul_assoc k.1 g.1 f.1).symm
  comp_inv f := Subtype.ext (c2Mul_self_inv f.1)
  inv_comp f := Subtype.ext (c2Mul_self_inv f.1)

/-- The action groupoid is connected-thin: connectors are the displacements from `false`,
and the isotropy at `false` is trivial because the action is free. -/
theorem c2Action_connectedThin : ConnectedThin c2Action := by
  refine (connectedThin_iff_root c2Action false
    (fun x => ⟨c2Displacement false x, c2Displacement_spec false x⟩)).2 ?_
  intro a b
  apply Subtype.ext
  exact (c2Act_free a.1 false a.2).trans (c2Act_free b.1 false b.2).symm

/-- Every arrow `x ⟶ y` of the action groupoid is the displacement from `x` to `y`. -/
theorem c2Action_hom_eq_displacement (x y : Bool) (f : c2Action.Hom x y) :
    f.1 = c2Displacement x y :=
  congrArg Subtype.val
    ((c2Action_connectedThin.2 x y).2 f ⟨c2Displacement x y, c2Displacement_spec x y⟩)

/-! ## Fixtures -/

def fin6 (n : Nat) : Fin 6 := ⟨n % 6, Nat.mod_lt _ (by decide)⟩

/-- S3 multiplication, diagrammatic order, on the permutations of `{0,1,2}` listed as
012, 021, 102, 120, 201, 210. -/
def s3mulTable : List Nat :=
  [0, 1, 2, 3, 4, 5,
   1, 0, 3, 2, 5, 4,
   2, 4, 0, 5, 1, 3,
   3, 5, 1, 4, 0, 2,
   4, 2, 5, 0, 3, 1,
   5, 3, 4, 1, 2, 0]

def s3mul (a b : Fin 6) : Fin 6 := fin6 (s3mulTable.getD (a.val * 6 + b.val) 0)

def s3inv (a : Fin 6) : Fin 6 := fin6 ([0, 1, 2, 4, 3, 5].getD a.val 0)

/-- S3 as a one-object groupoid. -/
abbrev s3 : Table where
  nObj := 1
  nArr := 6
  src _ := 0
  tgt _ := 0
  ident _ := 0
  comp := s3mul
  inv := s3inv

theorem s3_laws : s3.Laws := by decide

theorem s3_nonabelian : ∃ a b : Fin 6, s3.comp a b ≠ s3.comp b a := ⟨1, 2, by decide⟩

def fin24 (n : Nat) : Fin 24 := ⟨n % 24, Nat.mod_lt _ (by decide)⟩

/-- Arrow `(i, j, g)` of the two-object S3 groupoid, index `(2 i + j) 6 + g`. -/
def s3PairMk (i j : Nat) (g : Fin 6) : Fin 24 := fin24 ((2 * i + j) * 6 + g.val)

def s3PairSrc (f : Fin 24) : Fin 2 := ⟨f.val / 12 % 2, Nat.mod_lt _ (by decide)⟩
def s3PairTgt (f : Fin 24) : Fin 2 := ⟨f.val / 6 % 2, Nat.mod_lt _ (by decide)⟩
def s3PairEl (f : Fin 24) : Fin 6 := fin6 f.val

/-- Two objects, each arrow set a copy of S3. -/
abbrev s3Pair : Table where
  nObj := 2
  nArr := 24
  src := s3PairSrc
  tgt := s3PairTgt
  ident x := s3PairMk x.val x.val 0
  comp f g := if s3PairTgt f = s3PairSrc g then
      s3PairMk (s3PairSrc f).val (s3PairTgt g).val (s3mul (s3PairEl f) (s3PairEl g))
    else f
  inv f := s3PairMk (s3PairTgt f).val (s3PairSrc f).val (s3inv (s3PairEl f))

theorem s3Pair_laws : s3Pair.Laws := by decide

/-- Connectors from object 0: the identity of 0 and the arrow `(0, 1, e)`. -/
def s3PairConn (x : Fin 2) : Fin 24 := s3PairMk 0 x.val 0

theorem s3Pair_connectors : s3Pair.Connectors (0 : Fin 2) s3PairConn := by decide

theorem s3Pair_counts : s3Pair.homCount (0 : Fin 2) (1 : Fin 2) = 6 ∧ s3Pair.homCount (0 : Fin 2) (0 : Fin 2) = 6 := by decide

/-- The six arrows `0 ⟶ 1` (indices 6 to 11) have six distinct coordinates, each an
endo-arrow of the root 0. -/
theorem s3Pair_coordinates_distinct :
    (List.map (fun k : Nat => (s3Pair.coord (s3PairConn 0) (s3PairConn 1) (fin24 k)).val)
      [6, 7, 8, 9, 10, 11]) = [0, 1, 2, 3, 4, 5] := by decide

/-- A composition-law instance on non-commuting arrows: for `f = (0,1,g1)` and
`g = (1,0,g2)`, the coordinate of `f ≫ g` is the product of the coordinates, and that
product does not commute. -/
theorem s3Pair_composition_instance :
    s3Pair.coord (s3PairConn 0) (s3PairConn 0) (s3Pair.comp (fin24 7) (fin24 14)) =
        s3Pair.comp (s3Pair.coord (s3PairConn 0) (s3PairConn 1) (fin24 7))
          (s3Pair.coord (s3PairConn 1) (s3PairConn 0) (fin24 14)) ∧
      s3Pair.comp (s3Pair.coord (s3PairConn 0) (s3PairConn 1) (fin24 7))
          (s3Pair.coord (s3PairConn 1) (s3PairConn 0) (fin24 14)) ≠
        s3Pair.comp (s3Pair.coord (s3PairConn 1) (s3PairConn 0) (fin24 14))
          (s3Pair.coord (s3PairConn 0) (s3PairConn 1) (fin24 7)) := by
  constructor
  · decide
  · decide

theorem s3Pair_not_connectedThin : ¬ ConnectedThin (s3Pair.toGrpd s3Pair_laws) := by
  rw [table_connectedThin_iff s3Pair s3Pair_laws (0 : Fin 2) s3PairConn s3Pair_connectors]
  decide

def fin9 (n : Nat) : Fin 9 := ⟨n % 9, Nat.mod_lt _ (by decide)⟩
def fin3 (n : Nat) : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by decide)⟩

/-- Three objects, exactly one arrow `i ⟶ j` for each pair, index `3 i + j`. -/
abbrev pair3 : Table where
  nObj := 3
  nArr := 9
  src f := fin3 (f.val / 3)
  tgt f := fin3 f.val
  ident x := fin9 (3 * x.val + x.val)
  comp f g := fin9 (3 * (f.val / 3) + g.val % 3)
  inv f := fin9 (3 * (f.val % 3) + f.val / 3)

theorem pair3_laws : pair3.Laws := by decide

def pair3Conn (x : Fin 3) : Fin 9 := fin9 x.val

theorem pair3_connectors : pair3.Connectors (0 : Fin 3) pair3Conn := by decide

theorem pair3_connectedThin : ConnectedThin (pair3.toGrpd pair3_laws) := by
  rw [table_connectedThin_iff pair3 pair3_laws (0 : Fin 3) pair3Conn pair3_connectors]
  decide

def fin3add (a b : Fin 3) : Fin 3 := fin3 (a.val + b.val)

/-- C3 as a one-object groupoid (the Rust C3 test). -/
abbrev c3 : Table where
  nObj := 1
  nArr := 3
  src _ := 0
  tgt _ := 0
  ident _ := 0
  comp := fin3add
  inv a := fin3 (3 - a.val)

theorem c3_laws : c3.Laws := by decide

theorem c3_not_connectedThin : ¬ ConnectedThin (c3.toGrpd c3_laws) := by
  rw [table_connectedThin_iff c3 c3_laws (0 : Fin 1) (fun _ => (0 : Fin 3)) (by decide)]
  decide

/-- C3 with the identity table as inverse: refused. -/
abbrev c3BadInv : Table := { c3 with inv := fun a => a }

theorem c3BadInv_refused : c3BadInv.accept = none := accept_eq_none _ (by decide)

/-- The idempotent monoid `{1, z}`, `z ≫ z = z`, with the identity as inverse: refused,
since `z` has no inverse. -/
abbrev monoidZ : Table where
  nObj := 1
  nArr := 2
  src _ := 0
  tgt _ := 0
  ident _ := 0
  comp a b := if a = 0 then b else if b = 0 then a else 1
  inv a := a

theorem monoidZ_refused : monoidZ.accept = none := accept_eq_none _ (by decide)

/-- Two objects with identities only. -/
abbrev discrete2 : Table where
  nObj := 2
  nArr := 2
  src f := f
  tgt f := f
  ident x := x
  comp f _ := f
  inv f := f

theorem discrete2_laws : discrete2.Laws := by decide

/-- `discrete2` has a single endo-arrow at 0 but is not connected-thin: no connector reaches
object 1, so the connector data in `connectedThin_iff_root` cannot be dropped. -/
theorem discrete2_rootThin_not_connectedThin :
    discrete2.RootThin (0 : Fin 2) ∧ ¬ ConnectedThin (discrete2.toGrpd discrete2_laws) := by
  refine ⟨by decide, ?_⟩
  intro c
  obtain ⟨⟨f, hs, ht⟩⟩ := (c.2 (0 : Fin 2) (1 : Fin 2)).1
  have e : (0 : Fin 2) = 1 := hs.symm.trans ht
  exact absurd e (by decide)

/-- The empty table is lawful and its groupoid is not connected-thin. -/
abbrev emptyTable : Table where
  nObj := 0
  nArr := 0
  src f := f
  tgt f := f
  ident x := x
  comp f _ := f
  inv f := f

theorem emptyTable_laws : emptyTable.Laws := by decide

theorem empty_not_connectedThin : ¬ ConnectedThin (emptyTable.toGrpd emptyTable_laws) :=
  not_connectedThin_of_empty _ (fun x => x.elim0)

end WitnessedDifference.GroupoidCoordinates
