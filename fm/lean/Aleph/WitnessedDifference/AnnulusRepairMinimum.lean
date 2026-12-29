import WitnessedDifference.Obstruction

/-!
# Annulus: a closed cochain that is not exact, with certified minimum L1 repair 9

Source repository: Cognitive Warfare (CW),
`github.com/dbccpage/cognitive_warfare_actors_institutions_and_the_limits_of_superintelligence`,
revision `15df75f8c153e30a7f5902447fef7e310ed10b2d`.

Source paths and legacy names used (read to learn the claim, then reconstructed):
* `papers/000_relational_reasoning_and_rsi_impossibility/code/tests/test_review_regressions.py`:
  `annulus`, `test_closed_nonexact_annulus_has_certified_cost_nine`;
* `papers/000_relational_reasoning_and_rsi_impossibility/code/exact_dual_witness_solver.py`:
  `verify_exact_l1_repair` (context only; its replay is a Python check, not carried).

Layer: structural obstruction (a closed 1-cochain that is not exact) with a certified
minimum. It is a statement about one declared 6-vertex complex and one declared cochain.
It is NOT a general annulus theorem, NOT a statement about rational or real potentials,
and NOT a search procedure.

## Content
* The complex: vertices `Fin 6`, twelve edges (`Edge`), six triangles (`Tri`), with
  `d0 f e = f (target e) - f (source e)` (`d0`) and `d1 x t = x ab + x bc - x ac` (`d1`).
  `tri_faces_consistent` checks that each triangle's three edges join its three vertices.
* `d1_d0`: `d1 (d0 f) = 0` for every `f : Fin 6 -> Int`.
* `delta_closed`: `d1 delta = 0` on each of the six triangles (the cochain `delta`).
* `circulation_delta`: the circulation round the hole (`circ x = x e01 + x e12 - x e02`)
  of `delta` is 3. `circulation_d0`: the circulation of every `d0 f` is 0.
  `delta_not_exact`: no Int potential has `d0 f = delta`.
* `dual_annihilates`: the dual `y` satisfies `sum_e y e * d0 f e = 0` for every `f`.
  `dual_bounded`: `|y e| <= 1`. `dual_pairing`: the pairing with `delta` is 9.
* `residual_at_primal`: the primal potential `a = (0,-2,-1,0,-2,-1)` has unit-weight L1
  residual 9.
* `residual_lower_bound`: for every Int potential `f` the residual of `delta - d0 f`
  is at least 9; this instantiates `Obstruction.dual_certificate_lower_bound`.
  `residual_minimum`: `a` is a minimiser, instantiating
  `Obstruction.matching_certificate_is_optimal`. `residual_minimum_value`: the minimum
  value is exactly 9 and is attained. `repair_not_free`: no potential has residual 0.
* `residual_at_zero`: the zero potential also attains 9, so the minimum equals the unit-weight
  L1 norm of `delta`: the best repair here is no repair, and the minimiser is not unique.
* Negative fixtures: `perturbed_dual_fails_annihilation`, `scaled_dual_leaves_box`.

TASK, COMPARISON CLASS, COST MEASURE of the minimum 9: task, repair `delta` to a
coboundary `d0 f` on this complex; comparison class, all Int vertex potentials
`f : Fin 6 -> Int`; cost measure, the unit-weight L1 norm `sum_e |delta e - d0 f e|`.

## Admissions
`S0_lean_core_host`; declared complex (the six triangles and twelve edges above);
declared cochain `delta`; unit edge weights; Int potentials only (the legacy check ranges
over rational potentials; the rational statement is not formalised here, and no real-valued
version is claimed); the dual `y` and primal `a` are supplied, not found by search (the
legacy solver found a candidate by a floating-point linear program and replayed it in exact
rationals; neither step is carried).

## Restated
* Legacy: minimum over rational potentials. Here: over Int potentials, so the lower bound
  is over a smaller class than the legacy statement.
* Legacy: `compute_higher_cell_phi1_holonomy == 0` and the explicit equation. Here:
  closure is the decided statement `d1 delta = 0` on each of six faces.
* The legacy solver check `verify_exact_l1_repair` (DUPLICATE in the spec) is not
  re-derived; only the weak-duality instance is carried.

## Left out
The floating-point candidate search, the exact rational replay, and any rational or real
optimum statement.

## Negative fixtures
* `perturbed_dual_fails_annihilation`: a dual with one coefficient zeroed does not
  annihilate every coboundary, so it is not a feasible dual. This fixture does not show
  that annihilation is needed: on this cochain every vector in the box pairs to at most 9
  (`box_pairing_le_nine`).
* `nonannihilating_dual_overshoots`: on the same complex, for the exact cochain
  `d0 indicator5` (residual 0 at `indicator5`, the least possible value of a sum of absolute values; stated as the second conjunct), the in-box vector equal to that cochain pairs to 4,
  above the minimum, and does not annihilate; so annihilation is needed for soundness of
  the bound in general.
* `scaled_dual_leaves_box`: twice the dual annihilates and pairs to 18, above the
  minimum 9, so it is not a lower bound; the box condition is needed.
-/

namespace WitnessedDifference.AnnulusRepairMinimum

open WitnessedDifference.Obstruction

/-- The twelve edges, named by their endpoints. -/
inductive Edge where
  | e01 | e12 | e02 | e34 | e45 | e35 | e04 | e15 | e23 | e03 | e14 | e25
  deriving DecidableEq

/-- The six triangles, named by their vertices. -/
inductive Tri where
  | t014 | t034 | t125 | t145 | t023 | t235
  deriving DecidableEq

def allEdges : List Edge :=
  [.e01, .e12, .e02, .e34, .e45, .e35, .e04, .e15, .e23, .e03, .e14, .e25]

def allTris : List Tri := [.t014, .t034, .t125, .t145, .t023, .t235]

/-- Source vertex of an edge. -/
def src : Edge → Fin 6
  | .e01 => 0 | .e12 => 1 | .e02 => 0 | .e34 => 3 | .e45 => 4 | .e35 => 3
  | .e04 => 0 | .e15 => 1 | .e23 => 2 | .e03 => 0 | .e14 => 1 | .e25 => 2

/-- Target vertex of an edge. -/
def tgt : Edge → Fin 6
  | .e01 => 1 | .e12 => 2 | .e02 => 2 | .e34 => 4 | .e45 => 5 | .e35 => 5
  | .e04 => 4 | .e15 => 5 | .e23 => 3 | .e03 => 3 | .e14 => 4 | .e25 => 5

/-- The ordered vertices `a < b < c` of a triangle. -/
def triVerts : Tri → Fin 6 × Fin 6 × Fin 6
  | .t014 => (0, 1, 4) | .t034 => (0, 3, 4) | .t125 => (1, 2, 5)
  | .t145 => (1, 4, 5) | .t023 => (0, 2, 3) | .t235 => (2, 3, 5)

/-- The edges `ab`, `bc`, `ac` of a triangle. -/
def triEdgesOf : Tri → Edge × Edge × Edge
  | .t014 => (.e01, .e14, .e04) | .t034 => (.e03, .e34, .e04)
  | .t125 => (.e12, .e25, .e15) | .t145 => (.e14, .e45, .e15)
  | .t023 => (.e02, .e23, .e03) | .t235 => (.e23, .e35, .e25)

/-- Coboundary of a vertex potential. -/
def d0 (f : Fin 6 → Int) (e : Edge) : Int := f (tgt e) - f (src e)

/-- Coboundary of an edge cochain on a triangle: `x ab + x bc - x ac`. -/
def d1 (x : Edge → Int) (t : Tri) : Int :=
  x (triEdgesOf t).1 + x (triEdgesOf t).2.1 - x (triEdgesOf t).2.2

/-- The declared cochain: `1` on seven edges, `-1` on `02` and `35`, `0` elsewhere. -/
def delta : Edge → Int
  | .e01 => 1 | .e12 => 1 | .e02 => -1 | .e34 => 1 | .e45 => 1 | .e35 => -1
  | .e04 => 1 | .e15 => 1 | .e23 => 1 | .e03 => 0 | .e14 => 0 | .e25 => 0

/-- The dual certificate. -/
def dual : Edge → Int
  | .e01 => 1 | .e12 => 1 | .e02 => -1 | .e34 => 1 | .e45 => 1 | .e35 => -1
  | .e04 => 1 | .e15 => 1 | .e23 => 1 | .e03 => -1 | .e14 => -1 | .e25 => -1

/-- The primal potential `(0,-2,-1,0,-2,-1)`. -/
def primal : Fin 6 → Int
  | 0 => 0 | 1 => -2 | 2 => -1 | 3 => 0 | 4 => -2 | 5 => -1

def unitW : Edge → Int := fun _ => 1

/-- Unit-weight L1 residual of repairing `delta` by `d0 f`. -/
def residual (f : Fin 6 → Int) : Int :=
  sumOver allEdges (fun e => unitW e * qabs (delta e - d0 f e))

/-- Circulation round the hole. -/
def circ (x : Edge → Int) : Int := x .e01 + x .e12 - x .e02

theorem allEdges_complete (e : Edge) : e ∈ allEdges := by
  cases e <;> decide

theorem tri_faces_consistent (t : Tri) :
    src (triEdgesOf t).1 = (triVerts t).1 ∧ tgt (triEdgesOf t).1 = (triVerts t).2.1 ∧
    src (triEdgesOf t).2.1 = (triVerts t).2.1 ∧ tgt (triEdgesOf t).2.1 = (triVerts t).2.2 ∧
    src (triEdgesOf t).2.2 = (triVerts t).1 ∧ tgt (triEdgesOf t).2.2 = (triVerts t).2.2 := by
  cases t <;> decide

theorem d1_d0 (f : Fin 6 → Int) (t : Tri) : d1 (d0 f) t = 0 := by
  cases t <;> simp only [d1, d0, triEdgesOf, src, tgt] <;> omega

theorem delta_closed (t : Tri) : d1 delta t = 0 := by
  cases t <;> decide

theorem circulation_delta : circ delta = 3 := by
  decide

theorem circulation_d0 (f : Fin 6 → Int) : circ (d0 f) = 0 := by
  simp only [circ, d0, src, tgt]
  omega

theorem delta_not_exact : ¬ ∃ f : Fin 6 → Int, ∀ e, d0 f e = delta e := by
  intro ⟨f, hf⟩
  have h : circ (d0 f) = circ delta := by
    simp only [circ, hf]
  rw [circulation_d0, circulation_delta] at h
  omega

theorem dual_annihilates (f : Fin 6 → Int) :
    sumOver allEdges (fun e => dual e * d0 f e) = 0 := by
  simp only [allEdges, sumOver_cons, sumOver_nil, dual, d0, src, tgt]
  omega

theorem dual_bounded :
    ∀ e ∈ allEdges, -unitW e ≤ dual e ∧ dual e ≤ unitW e := by
  intro e _
  cases e <;> decide

theorem dual_pairing : sumOver allEdges (fun e => dual e * delta e) = 9 := by
  decide

theorem residual_at_primal : residual primal = 9 := by
  decide

/-- Every Int potential has unit-weight L1 residual at least 9. -/
theorem residual_lower_bound (f : Fin 6 → Int) : 9 ≤ residual f := by
  have h := dual_certificate_lower_bound allEdges dual unitW delta d0
    dual_annihilates dual_bounded f
  rw [dual_pairing] at h
  exact h

/-- The primal potential is a minimiser among all Int potentials. -/
theorem residual_minimum (f : Fin 6 → Int) : residual primal ≤ residual f :=
  matching_certificate_is_optimal allEdges dual unitW delta d0 primal
    dual_annihilates dual_bounded (by rw [dual_pairing]; decide) f

theorem residual_at_zero : residual (fun _ => 0) = 9 := by
  decide

theorem residual_minimum_value :
    residual primal = 9 ∧ ∀ f : Fin 6 → Int, 9 ≤ residual f :=
  ⟨residual_at_primal, residual_lower_bound⟩

/-- Without annihilation, any vector in the box pairs with `delta` to at most 9. -/
theorem box_pairing_le_nine (y : Edge → Int)
    (hb : ∀ e ∈ allEdges, -unitW e ≤ y e ∧ y e ≤ unitW e) :
    sumOver allEdges (fun e => y e * delta e) ≤ 9 := by
  have h := sumOver_le allEdges (fun e => y e * delta e)
    (fun e => unitW e * qabs (delta e))
    (fun e he => mul_le_weight_mul_qabs (y e) (unitW e) (delta e) (hb e he).1 (hb e he).2)
  have h2 : sumOver allEdges (fun e => unitW e * qabs (delta e)) = 9 := by decide
  omega

theorem repair_not_free (f : Fin 6 → Int) : residual f ≠ 0 := by
  have := residual_lower_bound f
  omega

/-! ## Negative fixtures -/

/-- The dual with the coefficient on `25` zeroed. -/
def dualPerturbed : Edge → Int
  | .e25 => 0
  | e => dual e

/-- A potential on which the perturbed dual does not annihilate. -/
def indicator5 : Fin 6 → Int
  | 5 => 1
  | _ => 0

theorem perturbed_dual_fails_annihilation :
    sumOver allEdges (fun e => dualPerturbed e * d0 indicator5 e) ≠ 0 := by
  decide

/-- The exact cochain `d0 indicator5`. -/
def exactC : Edge → Int := d0 indicator5

theorem nonannihilating_dual_overshoots :
    sumOver allEdges (fun e => exactC e * exactC e) = 4 ∧
    sumOver allEdges (fun e => unitW e * qabs (exactC e - d0 indicator5 e)) = 0 ∧
    (∀ e ∈ allEdges, -unitW e ≤ exactC e ∧ exactC e ≤ unitW e) ∧
    sumOver allEdges (fun e => exactC e * d0 indicator5 e) ≠ 0 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

theorem scaled_dual_leaves_box :
    (∀ f : Fin 6 → Int, sumOver allEdges (fun e => 2 * dual e * d0 f e) = 0) ∧
    sumOver allEdges (fun e => 2 * dual e * delta e) = 18 ∧
    ¬ (∀ e ∈ allEdges, -unitW e ≤ 2 * dual e ∧ 2 * dual e ≤ unitW e) ∧
    residual primal < 18 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro f
  simp only [allEdges, sumOver_cons, sumOver_nil, dual, d0, src, tgt]
  omega

end WitnessedDifference.AnnulusRepairMinimum
