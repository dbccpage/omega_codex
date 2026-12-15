/-
Recomposed into Aleph (Slice C, AuthorityEffect: None; not pushed).
Origin: fm/lean/Sciences/Physics/Relativity/BoxReggeAction.lean at dbccpage/omega_codex pin 5eb6fab6adefea30ec142e2a336baf157911a226.
Mechanical changes only: this banner and import rewriting to Aleph.Sciences.* where applicable.
-/
/-!
# A Regge action on box cells and its exact finite Euler–Lagrange step (Milestone 7.3)

`DiscreteGaussBonnet` (DER-53) separates cochain curvature from the Regge hinge deficit, and
`CornerHolonomy` (DER-11301) reads a two-dimensional deficit as the turn a frame brings back.
Neither varies anything. This module declares a finite complex, its geometry, its hinge
measures, a variation and boundary data, and only then varies a sum of hinge deficits times
hinge sizes.

## Terms, declared before anything is varied

* **Complex.** A finite list of hinges (the edges of a three-dimensional complex of box cells).
  Each hinge records `cells`, the number of box cells that meet around it, and `zone`, the
  index of the length it carries.
* **Geometry.** Every cell is a rectangular box. The four edges of a box that are parallel carry
  one length, so lengths live on zones: the classes of edges tied together by being parallel
  in a common cell. A geometry is a map `L : Nat → Int` from zones to lengths; it is
  nondegenerate when every length is positive (`Nondegenerate`).
* **Coefficient host.** Integers; no reals, no floats, no square roots.
* **Hinge deficit.** In quarter turns, `4 − cells` (`deficit`). That each box contributes one
  quarter turn at each of its edges whatever its side lengths is the box-angle term
  (`box_angle_terms`, OWE-10700). This module checks the integer part of it: the two face
  normals at an edge of a box are coordinate axes that do not depend on the side lengths and
  have dot product zero (`box_normals_orthogonal`); the reading of that as one quarter turn is
  the term.
* **Hinge measure.** The length of the edge, `L h.zone`.
* **Action.** `action hs L = Σ_h deficit h · L h.zone` (quarter turns times length).
* **Variation and boundary data.** A variation is `δ : Nat → Int` added to the lengths; zones
  marked `fixed` are boundary data and are not varied (`δ z = 0` there).

## Results

* `action_add`: `action (L + δ) = action L + action δ` exactly. Because no deficit reads a
  length, there is no second-order remainder and no Schläfli term: the finite step is exact.
* `first_variation`: moving one zone by `e` changes the action by exactly `e · zoneTotal z`,
  where `zoneTotal z` is the sum of the deficits of the hinges in zone `z`.
* `action_regroup`: the action is `Σ_{z<m} δ z · zoneTotal z` for any bound `m` on the zones.
* `stationary_iff`: the action is stationary under every variation that keeps the boundary
  zones fixed exactly when every free zone has zone total zero. This is the finite
  Euler–Lagrange equation of this action: one equation per free zone, not one per hinge.
* `flat_stationary`, `flat_action_zero`: when every hinge has four cells, the action is zero for
  every geometry and stationary for every boundary choice: the equation fixes no length.
* `per_zone_weaker`: on a declared hinge table (not shown to come from a closed box complex)
  with deficits `+1` and `−1` in one zone, the action is stationary while no hinge is flat. So
  stationarity under box variations is weaker than flatness at every hinge.
* Fixture, the boundary of the four-cube (`tess`): 32 hinges generated from the 8 cubical
  facets, every hinge in three facets (`tess_cells`), zones by axis with total 8 each
  (`tess_zone_totals`); the action is `8 (L₀ + L₁ + L₂ + L₃)` (`tess_action`), it is not
  stationary (`tess_not_stationary`), and on every nondegenerate geometry shrinking a zone by 1
  while it stays positive lowers it by 8 (`tess_shrinks`). So this closed box complex has no
  stationary nondegenerate geometry (`tess_no_stationary_geometry`).

Layer: a structural statement on a declared finite variational problem; no physical reading.
Not claimed: the Einstein equations, a simplicial (triangulated) Regge step with angles that
depend on lengths (that needs the Schläfli identity, OWE-10701), a continuum limit, units,
coupling to matter, or that the lengths are dynamical in any physical sense (IMG-08, OWE-46).
Core Lean only; no imports.
-/

namespace WitnessedDifference.BoxReggeAction

/-- A hinge of a complex of box cells: how many cells meet around it, and which length
(zone) it carries. -/
structure Hinge where
  cells : Nat
  zone : Nat
deriving DecidableEq, Repr

/-- Deficit in quarter turns: four box cells close up flat around an edge. -/
def deficit (h : Hinge) : Int := 4 - (h.cells : Int)

/-- The action: sum over hinges of deficit times hinge measure. -/
def action : List Hinge → (Nat → Int) → Int
  | [], _ => 0
  | h :: hs, L => deficit h * L h.zone + action hs L

/-- Sum of the deficits of the hinges in zone `z`. -/
def zoneTotal : List Hinge → Nat → Int
  | [], _ => 0
  | h :: hs, z => (if h.zone = z then deficit h else 0) + zoneTotal hs z

/-- `Σ_{z < n} f z`. -/
def sumBelow : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumBelow n f + f n

/-- The unit move of zone `z`. -/
def unit (z : Nat) : Nat → Int := fun w => if w = z then 1 else 0

/-- Every length positive. -/
def Nondegenerate (L : Nat → Int) : Prop := ∀ z, 0 < L z

/-- Stationary under every variation that leaves the boundary zones fixed. -/
def Stationary (hs : List Hinge) (fixed : Nat → Bool) : Prop :=
  ∀ δ : Nat → Int, (∀ z, fixed z = true → δ z = 0) → action hs δ = 0

/-! ## The box-angle check -/

/-- A vector of the box frame. -/
structure V3 where
  x : Int
  y : Int
  z : Int
deriving DecidableEq, Repr

def dot (u v : V3) : Int := u.x * v.x + u.y * v.y + u.z * v.z

/-- Outward normals of the faces of the box `[0,a] × [0,b] × [0,c]` at its edge along `x`
through the corner `(0,0,0)`: the faces `y = 0` and `z = 0`. They do not read `a`, `b`, `c`. -/
def normalsAtXEdge (_a _b _c : Int) : V3 × V3 := (⟨0, -1, 0⟩, ⟨0, 0, -1⟩)
def normalsAtYEdge (_a _b _c : Int) : V3 × V3 := (⟨-1, 0, 0⟩, ⟨0, 0, -1⟩)
def normalsAtZEdge (_a _b _c : Int) : V3 × V3 := (⟨-1, 0, 0⟩, ⟨0, -1, 0⟩)

/-- At each edge direction of a box with any sides, the two face normals are orthogonal and
are the same for all sides. The reading "one quarter turn per cell" is the term OWE-10700. -/
theorem box_normals_orthogonal (a b c a' b' c' : Int) :
    dot (normalsAtXEdge a b c).1 (normalsAtXEdge a b c).2 = 0 ∧
    dot (normalsAtYEdge a b c).1 (normalsAtYEdge a b c).2 = 0 ∧
    dot (normalsAtZEdge a b c).1 (normalsAtZEdge a b c).2 = 0 ∧
    normalsAtXEdge a b c = normalsAtXEdge a' b' c' ∧
    normalsAtYEdge a b c = normalsAtYEdge a' b' c' ∧
    normalsAtZEdge a b c = normalsAtZEdge a' b' c' := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The exact step -/

theorem action_add (hs : List Hinge) (L δ : Nat → Int) :
    action hs (fun z => L z + δ z) = action hs L + action hs δ := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    simp only [action, ih, Int.mul_add]
    omega

theorem action_smul (hs : List Hinge) (e : Int) (f : Nat → Int) :
    action hs (fun z => e * f z) = e * action hs f := by
  induction hs with
  | nil => simp [action]
  | cons h hs ih =>
    simp only [action, ih, Int.mul_add, Int.mul_left_comm]

theorem action_unit (hs : List Hinge) (z : Nat) : action hs (unit z) = zoneTotal hs z := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    simp only [action, zoneTotal, ih, unit]
    by_cases hz : h.zone = z <;> simp [hz]

/-- Moving zone `z` by `e` changes the action by exactly `e` times the zone total. -/
theorem first_variation (hs : List Hinge) (L : Nat → Int) (z : Nat) (e : Int) :
    action hs (fun w => L w + e * unit z w) = action hs L + e * zoneTotal hs z := by
  rw [action_add, action_smul, action_unit]

theorem sumBelow_add (n : Nat) (f g : Nat → Int) :
    sumBelow n (fun z => f z + g z) = sumBelow n f + sumBelow n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumBelow, ih]; omega

theorem sumBelow_single (n a : Nat) (c : Int) (ha : a < n) :
    sumBelow n (fun z => if a = z then c else 0) = c := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumBelow]
    by_cases hn : a = n
    · subst hn
      have : sumBelow a (fun z => if a = z then c else 0) = 0 := by
        clear ih ha
        have key : ∀ m, m ≤ a → sumBelow m (fun z => if a = z then c else 0) = 0 := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ihm =>
            simp only [sumBelow]
            have hne : a ≠ m := by omega
            simp [hne, ihm (by omega)]
        exact key a (Nat.le_refl a)
      simp [this]
    · have : a < n := by omega
      simp [ih this, hn]

theorem sumBelow_zero (n : Nat) (f : Nat → Int) (hf : ∀ z, z < n → f z = 0) :
    sumBelow n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumBelow]
    rw [ih (fun z hz => hf z (by omega)), hf n (by omega)]
    rfl

/-- The action regroups by zone. -/
theorem action_regroup (hs : List Hinge) (δ : Nat → Int) (m : Nat)
    (hm : ∀ h ∈ hs, h.zone < m) :
    action hs δ = sumBelow m (fun z => δ z * zoneTotal hs z) := by
  induction hs with
  | nil => exact (sumBelow_zero m _ (fun z _ => by simp [zoneTotal])).symm
  | cons h hs ih =>
    have hh : h.zone < m := hm h (List.mem_cons_self ..)
    have ht : ∀ h' ∈ hs, h'.zone < m := fun h' hh' => hm h' (List.mem_cons_of_mem _ hh')
    have split : (fun z => δ z * zoneTotal (h :: hs) z) =
        (fun z => (if h.zone = z then δ h.zone * deficit h else 0) + δ z * zoneTotal hs z) := by
      funext z
      simp only [zoneTotal, Int.mul_add]
      by_cases hz : h.zone = z
      · subst hz; simp
      · simp [hz]
    rw [split, sumBelow_add, sumBelow_single m h.zone _ hh, ← ih ht, action, Int.mul_comm]

/-- The finite Euler–Lagrange equation: stationary under every variation that keeps the
boundary zones fixed exactly when every free zone has zone total zero. -/
theorem stationary_iff (hs : List Hinge) (fixed : Nat → Bool) (m : Nat)
    (hm : ∀ h ∈ hs, h.zone < m) :
    Stationary hs fixed ↔ ∀ z, fixed z = false → zoneTotal hs z = 0 := by
  constructor
  · intro hst z hz
    have := hst (unit z) (by
      intro w hw
      have : w ≠ z := by intro e; subst e; simp [hz] at hw
      simp [unit, this])
    rwa [action_unit] at this
  · intro hz δ hδ
    rw [action_regroup hs δ m hm]
    apply sumBelow_zero
    intro z _
    cases hf : fixed z
    · simp [hz z hf]
    · simp [hδ z hf]

/-! ## Flat complexes: the equation fixes no length -/

theorem flat_action_zero (hs : List Hinge) (hflat : ∀ h ∈ hs, h.cells = 4) (L : Nat → Int) :
    action hs L = 0 := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    have h4 : h.cells = 4 := hflat h (List.mem_cons_self ..)
    simp [action, deficit, h4, ih (fun h' hh' => hflat h' (List.mem_cons_of_mem _ hh'))]

theorem flat_stationary (hs : List Hinge) (hflat : ∀ h ∈ hs, h.cells = 4)
    (fixed : Nat → Bool) : Stationary hs fixed :=
  fun δ _ => flat_action_zero hs hflat δ

/-! ## One equation per zone is weaker than flatness per hinge -/

/-- A declared hinge table: two hinges of zone 0 with five and three cells. It is a table
only; that a closed box complex realises it is not claimed. -/
def mixedTable : List Hinge := [⟨5, 0⟩, ⟨3, 0⟩]

theorem per_zone_weaker :
    Stationary mixedTable (fun _ => false) ∧ ∀ h ∈ mixedTable, deficit h ≠ 0 := by
  refine ⟨(stationary_iff mixedTable _ 1 (by decide)).2 ?_, by decide⟩
  intro z _
  by_cases hz : z = 0
  · subst hz; decide
  · simp [mixedTable, zoneTotal, Ne.symm hz]

/-! ## Fixture: the boundary of the four-cube -/

/-- A vertex code of the four-cube: four bits. -/
abbrev Code := Fin 4 → Bool

/-- An edge of the four-cube: its axis and the values of the coordinates off that axis
(read from the bits at the three other axes; the bit at the axis itself is ignored). -/
structure Edge4 where
  axis : Fin 4
  pos : Fin 16
deriving DecidableEq, Repr

/-- A facet (cubical cell) of the four-cube boundary: the axis it is cut by and the side. -/
structure Facet4 where
  axis : Fin 4
  side : Bool
deriving DecidableEq, Repr

def bit (p : Fin 16) (i : Fin 4) : Bool := (p.val / 2 ^ i.val) % 2 = 1

/-- The edge lies in the facet when the facet's axis is off the edge's axis and the edge's
coordinate there equals the facet's side. -/
def inFacet (e : Edge4) (f : Facet4) : Bool := e.axis ≠ f.axis && bit e.pos f.axis == f.side

def allFacets : List Facet4 :=
  [⟨0, false⟩, ⟨0, true⟩, ⟨1, false⟩, ⟨1, true⟩, ⟨2, false⟩, ⟨2, true⟩, ⟨3, false⟩, ⟨3, true⟩]

/-- Positions with the bit at the edge's own axis cleared: one per edge. -/
def edgePositions (i : Fin 4) : List (Fin 16) :=
  (List.finRange 16).filter (fun p => !bit p i)

def allEdges : List Edge4 :=
  (List.finRange 4).flatMap (fun i => (edgePositions i).map (fun p => ⟨i, p⟩))

/-- The hinge of an edge: the number of facets containing it, and its axis as its zone. -/
def hingeOf (e : Edge4) : Hinge := ⟨(allFacets.filter (inFacet e)).length, e.axis.val⟩

def tess : List Hinge := allEdges.map hingeOf

theorem tess_edges_and_facets : allEdges.length = 32 ∧ allFacets.length = 8 := by decide

/-- Zones are taken by axis, so two parallel edges carry the same zone; in particular two
parallel edges of a common facet do, which is the box condition. This holds by construction
(the facet hypotheses are not used). That the axis classes are the finest classes the box
condition forces is checked in Rust, which computes the zones from the cells and finds four. -/
theorem tess_zones_respect_boxes :
    ∀ e ∈ allEdges, ∀ e' ∈ allEdges, ∀ f ∈ allFacets,
      inFacet e f = true → inFacet e' f = true → e.axis = e'.axis →
        (hingeOf e).zone = (hingeOf e').zone := by
  intro e _ e' _ f _ _ _ hax
  simp [hingeOf, hax]

theorem tess_cells : ∀ h ∈ tess, h.cells = 3 := by decide

theorem tess_zones : ∀ h ∈ tess, h.zone < 4 := by decide

theorem tess_zone_totals :
    zoneTotal tess 0 = 8 ∧ zoneTotal tess 1 = 8 ∧ zoneTotal tess 2 = 8 ∧
      zoneTotal tess 3 = 8 := by decide

theorem tess_action (L : Nat → Int) : action tess L = 8 * (L 0 + L 1 + L 2 + L 3) := by
  rw [action_regroup tess L 4 tess_zones]
  simp only [sumBelow, tess_zone_totals]
  omega

theorem tess_not_stationary : ¬ Stationary tess (fun _ => false) := by
  rw [stationary_iff tess _ 4 tess_zones]
  intro h
  have := h 0 rfl
  rw [tess_zone_totals.1] at this
  exact absurd this (by decide)

/-- Shrinking any zone by one lowers the action by eight. -/
theorem tess_shrinks (L : Nat → Int) (z : Nat) (hz : z < 4) :
    action tess (fun w => L w + (-1) * unit z w) = action tess L - 8 := by
  rw [first_variation]
  have : zoneTotal tess z = 8 := by
    rcases tess_zone_totals with ⟨h0, h1, h2, h3⟩
    match z, hz with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
  rw [this]; omega

/-- No nondegenerate geometry of the four-cube boundary is stationary, with or without
boundary data on any proper set of zones: every free zone has total 8. -/
theorem tess_no_stationary_geometry (fixed : Nat → Bool) (z : Nat) (hz : z < 4)
    (hfree : fixed z = false) : ¬ Stationary tess fixed := by
  rw [stationary_iff tess fixed 4 tess_zones]
  intro h
  have := h z hfree
  rcases tess_zone_totals with ⟨h0, h1, h2, h3⟩
  match z, hz with
  | 0, _ => rw [h0] at this; exact absurd this (by decide)
  | 1, _ => rw [h1] at this; exact absurd this (by decide)
  | 2, _ => rw [h2] at this; exact absurd this (by decide)
  | 3, _ => rw [h3] at this; exact absurd this (by decide)

/-- On a nondegenerate geometry the action of the four-cube boundary is positive. -/
theorem tess_action_positive (L : Nat → Int) (hL : Nondegenerate L) : 0 < action tess L := by
  rw [tess_action]
  have := hL 0; have := hL 1; have := hL 2; have := hL 3
  omega

end WitnessedDifference.BoxReggeAction
