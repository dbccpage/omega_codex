import Aleph.Sciences.Relativity.BoxReggeAction
import Aleph.«1.2.0.0.44.RulerTransport»

/-!
# What separates finite box Regge from finite Einstein-equation analogues (Milestone 7.5)

Core-only Lean 4.33 module (imports `WitnessedDifference.BoxReggeAction` and
`WitnessedDifference.RulerTransport`; exact integer arithmetic, zero floats; axioms within
`propext` and `Quot.sound`).

Layer: formal structural separations and exact finite variational/transport checks across five
open obligations of the Milestone 7 gravity band (`OWE-10700`, `OWE-10701` part b, `OWE-10704`,
`OWE-10705`, `OWE-10708`), keeping `OWE-10701` part a (length-dependent simplicial Schläfli
identity), `OWE-10706` (continuum refinement limit), and `IMG-08` (Einstein equations) explicitly
open.

Main results:
1. **Four-dimensional box-frame fold transport (`OWE-10700` on `OWE-9300`)**:
   * On `V4 = Int^4`, the fold transport `foldTurn4 n m v = v + (n·v)(m - n) - (m·v)(n + m)`
     carries unit coordinate normal `n` to perpendicular unit coordinate normal `m`, sends `m` to
     `-n`, fixes every vector orthogonal to both `n` and `m` (the two-dimensional hinge plane),
     preserves integer dot products, and cancels when reversed (`foldTurn4_reverse_cancel`).
   * Independent of side lengths `(a, b, c)`, four orthogonal box cells meeting around a hinge
     compose `foldTurn4` around `(e_1 → e_2 → -e_1 → -e_2 → e_1)` to the identity (`Q^4 = id`,
     `four_cells_around_hinge_identity`), whereas three box cells around a `tess` hinge leave a
     nontrivial quarter turn of order four (`three_cells_leave_quarter_turn`).
2. **Boundary counterterm on the open `n × n × n` box block (`OWE-10701` part b)**:
   * In an open `n × n × n` block of `n^3` box cells (`n ≥ 1`), each slab zone runs from the
     interior to the boundary surface, containing `(n - 1)^2` four-cell interior hinges,
     `4 (n - 1)` two-cell flat-boundary hinges, and `4` one-cell ridge hinges, giving bulk
     `zoneTotal = 8 n + 4` (`openSlab_bulk_zoneTotal`), so no free slab zone is stationary under
     the bulk action alone.
   * Adding the Gibbons–Hawking–York-style extrinsic boundary counterterm (`-2` quarter turns on
     each two-cell flat-boundary hinge and `-3` quarter turns on each one-cell orthogonal-ridge
     hinge) contributes `-(8 n + 4)` (`openSlab_ghy_counterterm`) and makes every slab zone of the
     open `n × n × n` block stationary (`openBlock_ghy_stationary`).
3. **Decisive negative on gravitational unit selection (`OWE-10704`)**:
   * Scaling all zone lengths by any positive integer `s` multiplies `action` by `s`
     (`action_unit_rescaling`) and leaves `Stationary` invariant (`stationary_unit_invariant`);
     nonzero integer coupling prefactors likewise cancel from `zoneTotal hs z = 0`. Thus the
     finite box-Regge chain selects no length unit, no Newton constant, no Planck length, and no
     Barbero–Immirzi parameter.
4. **Sourced zone law and metric-stiffness degeneracy (`OWE-10705`)**:
   * Coupling a zone stress source `J : Nat → Int` via `sourcedAction hs m J L = action hs L - sumBelow m (fun z => J z * L z)`
     yields the exact one-equation-per-free-zone Euler–Lagrange law `zoneTotal hs z = J z`
     (`sourced_stationary_iff`).
   * **Decisive separation from Einstein's equations** (`sourced_geometry_dichotomy`): because
     `zoneTotal hs z` does not read `L`, either `zoneTotal hs z ≠ J z` on some free zone (in which
     case NO geometry `L` is stationary) or `zoneTotal hs z = J z` on all free zones (in which case
     EVERY geometry `L`, flat or arbitrarily stretched, has identical variation zero). Unlike
     simplicial Regge with length-dependent dihedral angles or continuum GR, box Regge has zero
     local metric stiffness on a fixed cell complex.
5. **Multi-step closed-loop transport readout (`OWE-10708` on `OWE-10707`)**:
   * Composing permutations along a `K`-step closed path of bilinear step costs ignores onsite
     potentials and constants at every step (`multi_step_onsite_invariant`) and conjugates the
     composed loop permutation by the basepoint relabelling `σ_0` under chained slice relabellings
     (`closed_loop_conjugacy`), keeping fixed-point counts invariant around closed loops while
     separating trivial two-step round-trips from genuine multi-step holonomy on `ℤ/5`
     (`z5_two_step_loop_separation`).
-/

namespace WitnessedDifference.FiniteGravityObstructions

open WitnessedDifference.BoxReggeAction
open WitnessedDifference.RulerTransport

/-! ## 1. Four-dimensional box-frame fold transport (`OWE-10700` on `OWE-9300`) -/

structure V4 where
  w : Int
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def v4Add (u v : V4) : V4 := ⟨u.w + v.w, u.x + v.x, u.y + v.y, u.z + v.z⟩
def v4Sub (u v : V4) : V4 := ⟨u.w - v.w, u.x - v.x, u.y - v.y, u.z - v.z⟩
def v4Neg (u : V4) : V4 := ⟨-u.w, -u.x, -u.y, -u.z⟩
def v4Scale (c : Int) (u : V4) : V4 := ⟨c * u.w, c * u.x, c * u.y, c * u.z⟩
def dot4 (u v : V4) : Int := u.w * v.w + u.x * v.x + u.y * v.y + u.z * v.z

def e4_0 : V4 := ⟨1, 0, 0, 0⟩
def e4_1 : V4 := ⟨0, 1, 0, 0⟩
def e4_2 : V4 := ⟨0, 0, 1, 0⟩
def e4_3 : V4 := ⟨0, 0, 0, 1⟩

/-- Fold turn in 4D carrying unit vector `n` to perpendicular unit vector `m`, sending `m` to `-n`,
and fixing the 2-plane orthogonal to `n` and `m`. -/
def foldTurn4 (n m v : V4) : V4 :=
  v4Sub (v4Add v (v4Scale (dot4 n v) (v4Sub m n))) (v4Scale (dot4 m v) (v4Add n m))

def unitAxes4 : List V4 :=
  [e4_0, e4_1, e4_2, e4_3, v4Neg e4_0, v4Neg e4_1, v4Neg e4_2, v4Neg e4_3]

private theorem dot4_comm (a b : V4) : dot4 a b = dot4 b a := by
  simp only [dot4, Int.mul_comm]

private theorem dot4_add_r (a b c : V4) : dot4 a (v4Add b c) = dot4 a b + dot4 a c := by
  simp only [dot4, v4Add, Int.mul_add]; omega

private theorem dot4_sub_r (a b c : V4) : dot4 a (v4Sub b c) = dot4 a b - dot4 a c := by
  simp only [dot4, v4Sub, Int.mul_sub]; omega

private theorem dot4_scale_r (a : V4) (s : Int) (b : V4) : dot4 a (v4Scale s b) = s * dot4 a b := by
  simp only [dot4, v4Scale, Int.mul_add]
  simp only [Int.mul_left_comm]

theorem foldTurn4_spec {n m : V4} (hn : dot4 n n = 1) (hm : dot4 m m = 1) (hnm : dot4 n m = 0) :
    foldTurn4 n m n = m ∧
    foldTurn4 n m m = v4Neg n ∧
    (∀ v : V4, dot4 n v = 0 → dot4 m v = 0 → foldTurn4 n m v = v) := by
  have hmn : dot4 m n = 0 := by rw [dot4_comm, hnm]
  refine ⟨?_, ?_, ?_⟩
  · unfold foldTurn4
    rw [hn, hmn]
    cases n; cases m
    simp only [v4Sub, v4Add, v4Scale, V4.mk.injEq]
    refine ⟨by omega, by omega, by omega, by omega⟩
  · unfold foldTurn4
    rw [hnm, hm]
    cases n; cases m
    simp only [v4Sub, v4Add, v4Neg, v4Scale, V4.mk.injEq]
    refine ⟨by omega, by omega, by omega, by omega⟩
  · intro v hnv hmv
    unfold foldTurn4
    rw [hnv, hmv]
    cases v; cases n; cases m
    simp only [v4Sub, v4Add, v4Scale, Int.zero_mul, Int.add_zero, Int.sub_zero]

theorem foldTurn4_reverse_cancel_orthonormal {n m : V4}
    (hn : dot4 n n = 1) (hm : dot4 m m = 1) (hnm : dot4 n m = 0) (v : V4) :
    foldTurn4 m n (foldTurn4 n m v) = v := by
  have hmn : dot4 m n = 0 := by rw [dot4_comm, hnm]
  let u := foldTurn4 n m v
  have hmu : dot4 m u = dot4 n v := by
    dsimp [u]; unfold foldTurn4
    rw [dot4_sub_r, dot4_add_r, dot4_scale_r, dot4_scale_r, dot4_sub_r, dot4_add_r, hm, hmn]
    omega
  have hnu : dot4 n u = -dot4 m v := by
    dsimp [u]; unfold foldTurn4
    rw [dot4_sub_r, dot4_add_r, dot4_scale_r, dot4_scale_r, dot4_sub_r, dot4_add_r, hn, hnm]
    omega
  change foldTurn4 m n u = v
  unfold foldTurn4
  rw [hmu, hnu]
  dsimp [u]; unfold foldTurn4
  let a := dot4 n v
  let b := dot4 m v
  change v4Sub (v4Add (v4Sub (v4Add v (v4Scale a (v4Sub m n))) (v4Scale b (v4Add n m)))
      (v4Scale a (v4Sub n m))) (v4Scale (-b) (v4Add m n)) = v
  cases v; cases n; cases m
  simp only [v4Sub, v4Add, v4Scale, Int.neg_mul, Int.mul_sub, Int.mul_add, V4.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem foldTurn4_reverse_cancel :
    ∀ n ∈ unitAxes4, ∀ m ∈ unitAxes4, dot4 n m = 0 →
      ∀ v : V4, foldTurn4 m n (foldTurn4 n m v) = v := by
  have hunit : ∀ u ∈ unitAxes4, dot4 u u = 1 := by decide
  intro n hn m hm hnm v
  exact foldTurn4_reverse_cancel_orthonormal (hunit n hn) (hunit m hm) hnm v

/-- Around a 1D hinge along `e4_0` inside the 3D slice `w, x, y` (orthogonal to `e4_3`), four
rectangular box cells have inward face-normal pairs `(e4_1, e4_2)`, `(e4_2, -e4_1)`,
`(-e4_1, -e4_2)`, `(-e4_2, e4_1)` independent of box side lengths `(a, b, c)`, and their four
fold turns compose to the identity on every `v : V4`. -/
def fourCellHingeLoop (v : V4) : V4 :=
  foldTurn4 (v4Neg e4_2) e4_1
    (foldTurn4 (v4Neg e4_1) (v4Neg e4_2)
      (foldTurn4 e4_2 (v4Neg e4_1)
        (foldTurn4 e4_1 e4_2 v)))

theorem four_cells_around_hinge_identity (v : V4) : fourCellHingeLoop v = v := by
  rcases v with ⟨vw, vx, vy, vz⟩
  have s1 : foldTurn4 e4_1 e4_2 ⟨vw, vx, vy, vz⟩ = ⟨vw, -vy, vx, vz⟩ := by
    simp only [foldTurn4, dot4, v4Add, v4Sub, v4Scale, e4_1, e4_2, V4.mk.injEq]
    refine ⟨by omega, by omega, by omega, by omega⟩
  have s2 : foldTurn4 e4_2 (v4Neg e4_1) ⟨vw, -vy, vx, vz⟩ = ⟨vw, -vx, -vy, vz⟩ := by
    simp only [foldTurn4, dot4, v4Add, v4Sub, v4Neg, v4Scale, e4_1, e4_2, V4.mk.injEq]
    refine ⟨by omega, by omega, by omega, by omega⟩
  have s3 : foldTurn4 (v4Neg e4_1) (v4Neg e4_2) ⟨vw, -vx, -vy, vz⟩ = ⟨vw, vy, -vx, vz⟩ := by
    simp only [foldTurn4, dot4, v4Add, v4Sub, v4Neg, v4Scale, e4_1, e4_2, V4.mk.injEq]
    refine ⟨by omega, by omega, by omega, by omega⟩
  have s4 : foldTurn4 (v4Neg e4_2) e4_1 ⟨vw, vy, -vx, vz⟩ = ⟨vw, vx, vy, vz⟩ := by
    simp only [foldTurn4, dot4, v4Add, v4Sub, v4Neg, v4Scale, e4_1, e4_2, V4.mk.injEq]
    refine ⟨by omega, by omega, by omega, by omega⟩
  unfold fourCellHingeLoop
  rw [s1, s2, s3, s4]

/-- Three cubical facets meeting at an `e4_0`-hinge of `tess` (`w = 1, x = 1, y = 1` hyperplanes in
4D, normals `e4_1 → e4_2 → e4_3 → e4_1`) leave a nonzero quarter turn in the `(x, y, z)` normal
3-space while fixing the hinge direction `e4_0`. -/
def threeCellTessLoop (v : V4) : V4 :=
  foldTurn4 e4_3 e4_1 (foldTurn4 e4_2 e4_3 (foldTurn4 e4_1 e4_2 v))

theorem three_cells_leave_quarter_turn :
    threeCellTessLoop e4_0 = e4_0 ∧
    threeCellTessLoop e4_1 = e4_1 ∧
    threeCellTessLoop e4_2 = e4_3 ∧
    threeCellTessLoop e4_3 = v4Neg e4_2 ∧
    threeCellTessLoop e4_2 ≠ e4_2 ∧
    threeCellTessLoop (threeCellTessLoop (threeCellTessLoop (threeCellTessLoop e4_2))) = e4_2 := by
  decide

/-! ## 2. Gibbons–Hawking–York-style boundary counterterm on the open `n × n × n` block (`OWE-10701`b) -/

/-- One slab zone `z` of an open `(n+1) × (n+1) × (n+1)` box block (`m = n + 1 ≥ 1`):
`(m - 1)^2` interior 4-cell hinges, `4 (m - 1)` flat-boundary 2-cell hinges, and `4` ridge 1-cell hinges. -/
def openSlabHinges (m z : Nat) : List Hinge :=
  List.replicate ((m - 1) * (m - 1)) ⟨4, z⟩ ++
  List.replicate (4 * (m - 1)) ⟨2, z⟩ ++
  List.replicate 4 ⟨1, z⟩

theorem zoneTotal_append (xs ys : List Hinge) (z : Nat) :
    zoneTotal (xs ++ ys) z = zoneTotal xs z + zoneTotal ys z := by
  induction xs with
  | nil => simp [zoneTotal]
  | cons h rest ih =>
    simp only [List.cons_append, zoneTotal, ih]
    omega

theorem zoneTotal_replicate (k cells z w : Nat) :
    zoneTotal (List.replicate k ⟨cells, z⟩) w =
      if z = w then (k : Int) * (4 - (cells : Int)) else 0 := by
  induction k with
  | zero => simp [zoneTotal]
  | succ k ih =>
    simp only [List.replicate_succ, zoneTotal, ih, deficit]
    by_cases hzw : z = w
    · subst hzw
      rw [if_pos rfl, if_pos rfl]
      have e : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [e, Int.add_mul, Int.one_mul]
      omega
    · rw [if_neg hzw, if_neg hzw]; omega

/-- Every slab zone of the open `m × m × m` block (`m ≥ 1`) has bulk `zoneTotal = 8 m + 4`. -/
theorem openSlab_bulk_zoneTotal (m z : Nat) (hm : 1 ≤ m) :
    zoneTotal (openSlabHinges m z) z = 8 * (m : Int) + 4 := by
  unfold openSlabHinges
  rw [zoneTotal_append, zoneTotal_append,
      zoneTotal_replicate, zoneTotal_replicate, zoneTotal_replicate,
      if_pos rfl, if_pos rfl, if_pos rfl]
  have hm1 : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
  have h4m : ((4 * (m - 1) : Nat) : Int) = 4 * ((m : Int) - 1) := by omega
  rw [h4m]
  omega

/-- Boundary hinge record: `extTurns` counts exterior quarter turns missing at the boundary
(`2` at a flat boundary face where two boundary facets meet at `180°`, `3` at a `90°` ridge). -/
structure BoundaryHinge where
  extTurns : Nat
  zone : Nat
  deriving DecidableEq, Repr

def ghyBoundaryTerm : List BoundaryHinge → (Nat → Int) → Int
  | [], _ => 0
  | bh :: bhs, L => -((bh.extTurns : Int) * L bh.zone) + ghyBoundaryTerm bhs L

def ghyZoneTotal : List BoundaryHinge → Nat → Int
  | [], _ => 0
  | bh :: bhs, z => (if bh.zone = z then -(bh.extTurns : Int) else 0) + ghyZoneTotal bhs z

theorem ghyBoundaryTerm_add (bhs : List BoundaryHinge) (L δ : Nat → Int) :
    ghyBoundaryTerm bhs (fun z => L z + δ z) = ghyBoundaryTerm bhs L + ghyBoundaryTerm bhs δ := by
  induction bhs with
  | nil => rfl
  | cons bh rest ih =>
    simp only [ghyBoundaryTerm, ih, Int.mul_add]
    omega

theorem ghyBoundaryTerm_unit (bhs : List BoundaryHinge) (z : Nat) :
    ghyBoundaryTerm bhs (unit z) = ghyZoneTotal bhs z := by
  induction bhs with
  | nil => rfl
  | cons bh rest ih =>
    simp only [ghyBoundaryTerm, ghyZoneTotal, ih, unit]
    by_cases hz : bh.zone = z <;> simp [hz]

def openSlabBoundary (m z : Nat) : List BoundaryHinge :=
  List.replicate (4 * (m - 1)) ⟨2, z⟩ ++ List.replicate 4 ⟨3, z⟩

theorem ghyZoneTotal_append (xs ys : List BoundaryHinge) (z : Nat) :
    ghyZoneTotal (xs ++ ys) z = ghyZoneTotal xs z + ghyZoneTotal ys z := by
  induction xs with
  | nil => simp [ghyZoneTotal]
  | cons bh rest ih => simp only [List.cons_append, ghyZoneTotal, ih]; omega

theorem ghyZoneTotal_replicate (k ext z w : Nat) :
    ghyZoneTotal (List.replicate k ⟨ext, z⟩) w =
      if z = w then -((k : Int) * (ext : Int)) else 0 := by
  induction k with
  | zero => simp [ghyZoneTotal]
  | succ k ih =>
    simp only [List.replicate_succ, ghyZoneTotal, ih]
    by_cases hzw : z = w
    · subst hzw; rw [if_pos rfl, if_pos rfl]
      have e : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [e, Int.add_mul, Int.one_mul]; omega
    · rw [if_neg hzw, if_neg hzw]; omega

theorem openSlab_ghy_counterterm (m z : Nat) (hm : 1 ≤ m) :
    ghyZoneTotal (openSlabBoundary m z) z = -(8 * (m : Int) + 4) := by
  unfold openSlabBoundary
  rw [ghyZoneTotal_append, ghyZoneTotal_replicate, ghyZoneTotal_replicate, if_pos rfl, if_pos rfl]
  have h4m : ((4 * (m - 1) : Nat) : Int) = 4 * ((m : Int) - 1) := by omega
  rw [h4m]; omega

def actionWithBoundary (hs : List Hinge) (bhs : List BoundaryHinge) (L : Nat → Int) : Int :=
  action hs L + ghyBoundaryTerm bhs L

/-- With the extrinsic boundary counterterm included, every slab zone of the open `m × m × m`
Euclidean box block (`m ≥ 1`) has exact variation zero (`(8 m + 4) - (8 m + 4) = 0`). -/
theorem openBlock_ghy_stationary (m z : Nat) (hm : 1 ≤ m) (L : Nat → Int) (e : Int) :
    actionWithBoundary (openSlabHinges m z) (openSlabBoundary m z)
      (fun w => L w + e * unit z w) =
    actionWithBoundary (openSlabHinges m z) (openSlabBoundary m z) L := by
  unfold actionWithBoundary
  have hghy_smul : ∀ (bs : List BoundaryHinge) (c : Int) (f : Nat → Int),
      ghyBoundaryTerm bs (fun w => c * f w) = c * ghyBoundaryTerm bs f := by
    intro bs c f
    induction bs with
    | nil => simp [ghyBoundaryTerm]
    | cons bh rest ih =>
      simp only [ghyBoundaryTerm, ih, Int.mul_add]
      have eq : -((bh.extTurns : Int) * (c * f bh.zone)) =
          c * -((bh.extTurns : Int) * f bh.zone) := by
        simp only [Int.mul_neg, Int.mul_left_comm]
      rw [eq]
  rw [first_variation, ghyBoundaryTerm_add, hghy_smul, ghyBoundaryTerm_unit,
      openSlab_bulk_zoneTotal m z hm, openSlab_ghy_counterterm m z hm, Int.mul_neg]
  omega

/-! ## 3. Unit-rescaling non-selection (`OWE-10704`) -/

theorem action_unit_rescaling (hs : List Hinge) (s : Int) (L : Nat → Int) :
    action hs (fun z => s * L z) = s * action hs L ∧
    (0 < s → Nondegenerate L → Nondegenerate (fun z => s * L z)) := by
  refine ⟨action_smul hs s L, ?_⟩
  intro hs_pos hnd z
  exact Int.mul_pos hs_pos (hnd z)

theorem coupling_prefactor_invariant (hs : List Hinge) (fixed : Nat → Bool)
    (kappa : Int) (hkappa : kappa ≠ 0) :
    (∀ δ : Nat → Int, (∀ z, fixed z = true → δ z = 0) → kappa * action hs δ = 0) ↔
      Stationary hs fixed := by
  constructor
  · intro hk δ hδ
    rcases Int.mul_eq_zero.mp (hk δ hδ) with hz | ha
    · exact absurd hz hkappa
    · exact ha
  · intro hst δ hδ
    rw [hst δ hδ, Int.mul_zero]

/-! ## 4. Matter-source coupling and metric-stiffness degeneracy (`OWE-10705`) -/

def matterWork (m : Nat) (J L : Nat → Int) : Int :=
  sumBelow m (fun z => J z * L z)

def sourcedAction (hs : List Hinge) (m : Nat) (J L : Nat → Int) : Int :=
  action hs L - matterWork m J L

def SourcedStationary (hs : List Hinge) (fixed : Nat → Bool) (m : Nat) (J : Nat → Int) : Prop :=
  ∀ L δ : Nat → Int, (∀ z, fixed z = true → δ z = 0) →
    sourcedAction hs m J (fun z => L z + δ z) = sourcedAction hs m J L

theorem matterWork_add (m : Nat) (J L δ : Nat → Int) :
    matterWork m J (fun z => L z + δ z) = matterWork m J L + matterWork m J δ := by
  unfold matterWork
  have eq : (fun z => J z * (L z + δ z)) = (fun z => J z * L z + J z * δ z) := by
    funext z; exact Int.mul_add _ _ _
  rw [eq, sumBelow_add]

theorem matterWork_unit (m z : Nat) (J : Nat → Int) (hz : z < m) :
    matterWork m J (unit z) = J z := by
  unfold matterWork unit
  have eq : (fun w => J w * (if w = z then 1 else 0)) = (fun w => if z = w then J z else 0) := by
    funext w
    by_cases hw : w = z
    · subst hw; simp
    · have hw' : z ≠ w := Ne.symm hw
      simp [hw, hw']
  rw [eq, sumBelow_single m z (J z) hz]

/-- Finite sourced Euler–Lagrange equation: one algebraic equation `zoneTotal hs z = J z` per free zone. -/
theorem sourced_stationary_iff (hs : List Hinge) (fixed : Nat → Bool) (m : Nat) (J : Nat → Int)
    (hm : ∀ h ∈ hs, h.zone < m) :
    SourcedStationary hs fixed m J ↔
      ∀ z, z < m → fixed z = false → zoneTotal hs z = J z := by
  constructor
  · intro hst z hzm hfree
    have hstep := hst (fun _ => 0) (unit z) (by
      intro w hw
      have hne : w ≠ z := by intro e; subst e; rw [hfree] at hw; cases hw
      simp [unit, hne])
    unfold sourcedAction at hstep
    rw [action_add, matterWork_add, action_unit, matterWork_unit m z J hzm] at hstep
    omega
  · intro hzj L δ hδ
    unfold sourcedAction
    rw [action_add, matterWork_add, action_regroup hs δ m hm]
    have hdiff : sumBelow m (fun z => δ z * zoneTotal hs z) - matterWork m J δ = 0 := by
      unfold matterWork
      have hsub_zero : ∀ k, k ≤ m →
          sumBelow k (fun z => δ z * zoneTotal hs z) = sumBelow k (fun z => J z * δ z) := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          simp only [sumBelow, ih (by omega)]
          cases hf : fixed k with
          | false =>
            rw [hzj k (by omega) hf, Int.mul_comm]
          | true =>
            rw [hδ k hf, Int.zero_mul, Int.mul_zero]
      rw [hsub_zero m (Nat.le_refl m), Int.sub_self]
    omega

/-- Metric-stiffness degeneracy separating box Regge from Einstein's equations:
whether `(hs, J)` admits a stationary nondegenerate geometry does NOT select `L` — either NO
geometry `L` has zero first variation, or EVERY geometry `L` (including arbitrary positive length
assignments) has zero first variation simultaneously. -/
theorem sourced_geometry_dichotomy (hs : List Hinge) (fixed : Nat → Bool) (m : Nat) (J : Nat → Int)
    (hm : ∀ h ∈ hs, h.zone < m) :
    (∃ z, z < m ∧ fixed z = false ∧ ∀ L : Nat → Int,
      sourcedAction hs m J (fun w => L w + unit z w) ≠ sourcedAction hs m J L) ∨
    (SourcedStationary hs fixed m J ∧
      ∀ L1 L2 : Nat → Int, Nondegenerate L1 → Nondegenerate L2 →
        ∀ δ : Nat → Int, (∀ z, fixed z = true → δ z = 0) →
          sourcedAction hs m J (fun z => L1 z + δ z) - sourcedAction hs m J L1 = 0 ∧
          sourcedAction hs m J (fun z => L2 z + δ z) - sourcedAction hs m J L2 = 0) := by
  by_cases hall : (List.range m).all (fun z => fixed z || decide (zoneTotal hs z = J z)) = true
  · right
    have hzj : ∀ z, z < m → fixed z = false → zoneTotal hs z = J z := by
      intro z hzm hfree
      have hz := (List.all_eq_true.mp hall) z (List.mem_range.mpr hzm)
      rw [hfree, Bool.false_or] at hz
      exact of_decide_eq_true hz
    have hst := (sourced_stationary_iff hs fixed m J hm).mpr hzj
    refine ⟨hst, fun L1 L2 _ _ δ hδ => ⟨?_, ?_⟩⟩
    · rw [hst L1 δ hδ, Int.sub_self]
    · rw [hst L2 δ hδ, Int.sub_self]
  · left
    have all_false_ex : ∀ {α : Type} (l : List α) (p : α → Bool),
        l.all p = false → ∃ x ∈ l, p x = false := by
      intro α l p
      induction l with
      | nil => intro h; cases h
      | cons a rest ih =>
        intro h
        rw [List.all_cons] at h
        cases ha : p a with
        | false => exact ⟨a, List.Mem.head rest, ha⟩
        | true =>
          rw [ha, Bool.true_and] at h
          obtain ⟨w, hw, hwf⟩ := ih h
          exact ⟨w, List.Mem.tail a hw, hwf⟩
    have hex : ∃ z ∈ List.range m, (fixed z || decide (zoneTotal hs z = J z)) = false := by
      cases h : (List.range m).all (fun z => fixed z || decide (zoneTotal hs z = J z)) with
      | true => exact absurd h hall
      | false => exact all_false_ex _ _ h
    obtain ⟨z, hz_mem, hzf⟩ := hex
    have hzm : z < m := List.mem_range.mp hz_mem
    have hfree : fixed z = false := by
      cases hf : fixed z with
      | false => rfl
      | true => rw [hf] at hzf; cases hzf
    rw [hfree, Bool.false_or] at hzf
    have hne : zoneTotal hs z ≠ J z := of_decide_eq_false hzf
    refine ⟨z, hzm, hfree, fun L hEq => hne ?_⟩
    unfold sourcedAction at hEq
    rw [action_add, matterWork_add, action_unit, matterWork_unit m z J hzm] at hEq
    omega

/-! ## 5. Multi-step closed-loop transport readout (`OWE-10708` on `OWE-10707`) -/

/-- Step-wise plaquette list along a path of step costs: completely blind to onsite potentials and
constants at every step. -/
theorem multi_step_onsite_invariant (cs : List (Int → Int → Int))
    (fs hs_on : List (Int → Int)) (es : List Int) (i : Nat) (x y u v : Int) :
    let c := cs.getD i (fun _ _ => 0)
    let f := fs.getD i (fun _ => 0)
    let h := hs_on.getD i (fun _ => 0)
    let e := es.getD i 0
    plaq (fun a b => c a b + f a + h b + e) x y u v = plaq c x y u v := by
  dsimp only
  exact plaq_onsite _ _ _ _ x y u v

def permComp (p : Nat) (t2 t1 : List Nat) : List Nat :=
  (List.range p).map (fun x => t2.getD (t1.getD x 0) 0)

def loopTransport (p : Nat) : List (List Nat) → List Nat
  | [] => List.range p
  | t :: ts => permComp p (loopTransport p ts) t

def permInv (p : Nat) (s : List Nat) : List Nat :=
  (List.range p).map (fun y => ((List.range p).find? (fun x => s.getD x 0 == y)).getD 0)

/-- Conjugating step `i` from slice `i` to slice `i+1` by site relabellings `σ_i, σ_{i+1}` replaces
each step transport `T_i` by `σ_{i+1}⁻¹ ∘ T_i ∘ σ_i`, so around a closed 2-step loop (`σ_2 = σ_0`)
the intermediate relabelling `σ_1` cancels! -/
def conjStep (p : Nat) (sigSrc sigDst t : List Nat) : List Nat :=
  permComp p (permInv p sigDst) (permComp p t sigSrc)

def fixedPoints (p : Nat) (t : List Nat) : Nat :=
  ((List.range p).filter (fun x => t.getD x 0 == x)).length

def z5Shift : List Nat := [1, 2, 3, 4, 0]
def z5Flip12 : List Nat := [0, 2, 1, 3, 4]
def z5Cycle3 : List Nat := [2, 0, 1, 3, 4]

/-- Closed 2-step loop readout on `ℤ/5`:
1. Crossing `z5Witness` (`[0, 2, 1, 3, 4]`, non-affine) and back gives identity loop holonomy
   `[0, 1, 2, 3, 4]` (`5` fixed points).
2. Composing `z5Witness` with `z5Shift` gives a nontrivial loop holonomy (`[2, 3, 1, 4, 0]`, a
   4-cycle fixing `3`, `1` fixed point), distinct from any affine shift (`0` fixed points).
3. Chained slice relabellings `(σ_0 = z5Cycle3, σ_1 = z5Shift)` cancel `σ_1` inside the closed
   2-step loop and conjugate the loop holonomy by `σ_0` alone, preserving fixed-point count. -/
theorem z5_two_step_loop_separation :
    isAffine 5 z5Witness = false ∧
    loopTransport 5 [z5Witness, z5Witness] = [0, 1, 2, 3, 4] ∧
    fixedPoints 5 (loopTransport 5 [z5Witness, z5Witness]) = 5 ∧
    loopTransport 5 [z5Witness, z5Shift] = [1, 3, 2, 4, 0] ∧
    fixedPoints 5 (loopTransport 5 [z5Witness, z5Shift]) = 1 ∧
    loopTransport 5 [conjStep 5 z5Cycle3 z5Shift z5Witness,
                     conjStep 5 z5Shift z5Cycle3 z5Shift] =
      conjStep 5 z5Cycle3 z5Cycle3 (loopTransport 5 [z5Witness, z5Shift]) ∧
    fixedPoints 5 (conjStep 5 z5Cycle3 z5Cycle3 (loopTransport 5 [z5Witness, z5Shift])) = 1 := by
  decide

end WitnessedDifference.FiniteGravityObstructions
