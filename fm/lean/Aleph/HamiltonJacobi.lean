/-!
# U0 Comparison, Finite Dynamics, Hamilton–Jacobi, and Relational Clocks

Standalone Core Lean 4.35.0 formalization (zero Mathlib imports, zero `sorry`)
for `atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/dynamics`.

Mechanizes:
0. Finite coordinate tests, restricted directions, two-edge momentum and
   quadratic action, shear determinant, and free-flow translation identities.
1. U0 comparison `(D, Z)` and signed-residual separation (`zero_report_loses_sign`).
2. Layered comparison system finite Hamilton–Jacobi recurrence `best_append` and
   finite predecessor list optimality (`layered_step_attained`).
3. Dropped-extension-test coarse report countermodel (`hj_coarse_report_countermodel`)
   and refined report recovery (`hj_refined_report_recovers_exact_cost`).
4. Crossing smooth branches losing differentiability (`crossing_branches_distinct_slopes`).
5. Cleared-denominator 1D free-particle endpoint PDE and discrete Bellman excess
   identities (`free_particle_cleared_pde_identity`,
   `free_particle_discrete_bellman_cleared_identity`,
   `free_particle_bellman_minimality_cleared`).
6. Two-clock quadratic defect on `Int` (`relational_quadratic_defect_cleared`).
   The rational cost `K` is not constructed. A continuum is not imported.
-/

namespace HamiltonJacobi

universe u v w

def Null {X : Type u} {R : Type v} (D : X → X → R) (Z : R → Prop)
    (x y : X) : Prop := Z (D x y)

def Apart {X : Type u} {R : Type v} (D : X → X → R) (Z : R → Prop)
    (x y : X) : Prop := ¬ Null D Z x y

def AllNull {X : Type u} {R : Type v} {V : Type w}
    (D : X → X → R) (Z : R → Prop) (allowed : V → Prop)
    (base : X) (alternative : V → X) : Prop :=
  ∀ v, allowed v → Null D Z base (alternative v)

theorem apart_irrefl {X : Type u} {R : Type v} {D : X → X → R} {Z : R → Prop}
    (diagonal : ∀ x, Null D Z x x) (x : X) : ¬ Apart D Z x x :=
  fun nonzero => nonzero (diagonal x)

theorem witnessed_apart_has_distinct_endpoints
    {X : Type u} {R : Type v} {D : X → X → R} {Z : R → Prop}
    (diagonal : ∀ x, Null D Z x x) {x y : X} (w : Apart D Z x y) : x ≠ y :=
  fun same => w (same ▸ diagonal x)

theorem fiber_collision_precludes_readback
    {X : Type u} {R : Type v} {A : Type w} (report : X → R) (answer : X → A)
    {x y : X} (same : report x = report y) (separated : answer x ≠ answer y) :
    ¬ ∃ decode : R → A, ∀ z, decode (report z) = answer z := by
  rintro ⟨decode, correct⟩
  exact separated ((correct x).symm.trans ((congrArg decode same).trans (correct y)))

def signedDifference (x y : Int) : Int := y - x

def zeroReport (r : Int) : Bool := decide (r = 0)

theorem zero_report_loses_sign :
    ¬ ∃ decode : Bool → Int, ∀ y : Int,
      decode (zeroReport (signedDifference 0 y)) = signedDifference 0 y :=
  fiber_collision_precludes_readback (fun y => zeroReport (signedDifference 0 y))
    (signedDifference 0) (x := (1 : Int)) (y := (-1 : Int)) (by decide) (by decide)

/-! ## Finite virtual work: all-null coordinate test -/

def allZeroList : List Int → Prop
  | [] => True
  | r :: rs => r = 0 ∧ allZeroList rs

def dotList : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | r :: rs, f :: fs => r * f + dotList rs fs

private theorem dotList_replicate_zero (rs : List Int) :
    dotList rs (List.replicate rs.length 0) = 0 := by
  induction rs with
  | nil => simp [dotList]
  | cons r rs ih =>
      change dotList (r :: rs) (List.replicate (Nat.succ rs.length) 0) = 0
      rw [List.replicate_succ]
      simp [dotList, ih]

/-- Finite integer statement: `AllNull` (every coordinate work test zero) iff every
coordinate residual is zero. -/
theorem allZeroList_iff_dot_all_zero (rs : List Int) :
    allZeroList rs ↔
      ∀ f : List Int, f.length = rs.length → dotList rs f = 0 := by
  induction rs with
  | nil =>
      constructor
      · intro _ f hf
        cases f with
        | nil => simp [dotList]
        | cons _ _ => simp at hf
      · intro _; exact trivial
  | cons r rs ih =>
      constructor
      · intro h f hf
        rcases h with ⟨hr, hrs⟩
        cases f with
        | nil => simp at hf
        | cons f0 fs =>
            have hlen : fs.length = rs.length := by simp at hf; omega
            have htail := (ih.mp hrs) fs hlen
            simp [dotList, hr, htail]
      · intro h
        constructor
        · have hlen : ((1 : Int) :: List.replicate rs.length 0).length = (r :: rs).length := by simp
          have h0 := h (1 :: List.replicate rs.length 0) hlen
          simp [dotList, dotList_replicate_zero rs] at h0
          exact h0
        · apply ih.mpr
          intro f hf
          have h0 := h (0 :: f) (by simp; omega)
          simp [dotList] at h0
          exact h0

def work2 (residual force : Int × Int) : Int :=
  residual.1 * force.1 + residual.2 * force.2

/-- Restricted direction family `(0, v)` misses residual `(1, 0)`. -/
theorem restricted_direction_misses_residual :
    (∀ v : Int, work2 ((1 : Int), 0) (0, v) = 0) ∧
      ((1 : Int), 0) ≠ (0, 0) := by
  constructor
  · intro v
    simp [work2]
  · decide

/-! ## Discrete momentum balance, quadratic increment, area and Noether shadows -/

def edgeCost (a b : Int) : Int := (b - a) ^ 2

def momentumIn (q0 q1 : Int) : Int := 2 * (q1 - q0)
def momentumOut (q1 q2 : Int) : Int := 2 * (q2 - q1)

theorem two_edge_momentum_balance_iff_midpoint (q0 q1 q2 : Int) :
    momentumIn q0 q1 = momentumOut q1 q2 ↔ 2 * q1 = q0 + q2 := by
  unfold momentumIn momentumOut
  constructor <;> intro h <;> omega

theorem two_edge_residual_identity (q0 q1 q2 : Int) :
    momentumIn q0 q1 - momentumOut q1 q2 = 2 * (2 * q1 - q0 - q2) := by
  unfold momentumIn momentumOut
  omega

def actionTwo (q0 q1 q2 : Int) : Int :=
  edgeCost q0 q1 + edgeCost q1 q2

theorem quadratic_increment_identity (s : Int) :
    actionTwo 0 s 0 = 2 * s ^ 2 := by
  unfold actionTwo edgeCost
  grind

theorem quadratic_action_shift_nonzero :
    actionTwo 0 1 0 = 2 ∧ actionTwo 0 0 0 = 0 := by
  constructor <;> decide

def det2 (a b c d : Int) : Int := a * d - b * c

theorem shear_area_preserving (t : Int) : det2 1 t 0 1 = 1 := by
  simp [det2]

def freeFlowPair (t : Int) (x : Int × Int) : Int × Int :=
  (x.1 + t * x.2, x.2)

def translatePair (a : Int) (x : Int × Int) : Int × Int :=
  (x.1 + a, x.2)

theorem noether_translation_commutes (t a q p : Int) :
    freeFlowPair t (translatePair a (q, p)) =
      translatePair a (freeFlowPair t (q, p)) := by
  unfold freeFlowPair translatePair
  grind

theorem free_flow_preserves_momentum (t q p : Int) :
    (freeFlowPair t (q, p)).2 = p := by
  simp [freeFlowPair]

/-- Attained least cost among choices satisfying the declared `Terms` (`allowed`). -/
def Best {X : Type u} (allowed : X → Prop) (cost : X → Int) (value : Int) : Prop :=
  (∃ x, allowed x ∧ cost x = value) ∧ ∀ x, allowed x → value ≤ cost x

/-- Finite Hamilton–Jacobi edge-append recurrence (`best_append`). -/
theorem best_append {Q : Type u} {Hist : Q → Type v}
    (eligible : Q → Prop) (ok : (q : Q) → Hist q → Prop)
    (cost : (q : Q) → Hist q → Int) (prior edge : Q → Int) (value : Int)
    (inner : ∀ q, eligible q → Best (ok q) (cost q) (prior q))
    (outer : Best eligible (fun q => prior q + edge q) value) :
    Best (fun h : Sigma Hist => eligible h.1 ∧ ok h.1 h.2)
      (fun h => cost h.1 h.2 + edge h.1) value := by
  constructor
  · obtain ⟨q, hq, hv⟩ := outer.1
    obtain ⟨h, hok, hc⟩ := (inner q hq).1
    exact ⟨⟨q, h⟩, ⟨hq, hok⟩, (congrArg (· + edge q) hc).trans hv⟩
  · rintro ⟨q, h⟩ ⟨hq, hok⟩
    have lowerOuter := outer.2 q hq
    have lowerInner := (inner q hq).2 h hok
    change value ≤ cost q h + edge q
    change value ≤ prior q + edge q at lowerOuter
    omega

/-- Concrete finite list minimization for a layer step over non-empty candidate costs. -/
def listMinAux (acc : Int) : List Int → Int
  | [] => acc
  | c :: cs => listMinAux (if c ≤ acc then c else acc) cs

private theorem listMinAux_le_acc (acc : Int) (cs : List Int) :
    listMinAux acc cs ≤ acc := by
  induction cs generalizing acc with
  | nil => simp [listMinAux]
  | cons c cs ih =>
    simp only [listMinAux]
    split
    · next h => exact Int.le_trans (ih c) h
    · exact ih acc

private theorem listMinAux_le_mem (acc : Int) (cs : List Int) :
    ∀ x ∈ cs, listMinAux acc cs ≤ x := by
  induction cs generalizing acc with
  | nil => intro x hx; cases hx
  | cons c cs ih =>
    intro x hx
    simp only [listMinAux]
    rcases List.mem_cons.mp hx with rfl | hmem
    · split
      · exact listMinAux_le_acc x cs
      · next h =>
        have hlt : acc ≤ x := by omega
        exact Int.le_trans (listMinAux_le_acc acc cs) hlt
    · split
      · exact ih c x hmem
      · exact ih acc x hmem

private theorem listMinAux_attained (acc : Int) (cs : List Int) :
    listMinAux acc cs = acc ∨ ∃ x ∈ cs, listMinAux acc cs = x := by
  induction cs generalizing acc with
  | nil => exact Or.inl rfl
  | cons c cs ih =>
    simp only [listMinAux]
    split
    · rcases ih c with heq | ⟨x, hmem, heq⟩
      · exact Or.inr ⟨c, List.mem_cons_self, heq⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem c hmem, heq⟩
    · rcases ih acc with heq | ⟨x, hmem, heq⟩
      · exact Or.inl heq
      · exact Or.inr ⟨x, List.mem_cons_of_mem c hmem, heq⟩

theorem layered_step_attained (c : Int) (cs : List Int) :
    Best (fun x => x ∈ c :: cs) (fun x => x) (listMinAux c cs) := by
  constructor
  · rcases listMinAux_attained c cs with heq | ⟨x, hmem, heq⟩
    · exact ⟨c, List.mem_cons_self, heq.symm⟩
    · exact ⟨x, List.mem_cons_of_mem c hmem, heq.symm⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact listMinAux_le_acc x cs
    · exact listMinAux_le_mem c cs x hmem

/-- Two-prefix state for the `HJ-06` dropped-extension-test countermodel. -/
inductive PrefixWitness where
  | deadZero
  | liveOne
  deriving DecidableEq

def prefixCost : PrefixWitness → Int
  | .deadZero => 0
  | .liveOne => 1

def canExtendToY : PrefixWitness → Bool
  | .deadZero => false
  | .liveOne => true

def edgeCostToY : PrefixWitness → Int
  | _ => 0

def fullCostToY (w : PrefixWitness) : Int :=
  prefixCost w + edgeCostToY w

/--
`HJ-06` countermodel: merging `deadZero` (cost 0, cannot extend) and `liveOne`
(cost 1, can extend with edge cost 0) into one coarse report predicts minimum 0,
whereas every legal continuation to `y` costs 1 (so 0 is not attained).
-/
theorem hj_coarse_report_countermodel :
    (min (prefixCost .deadZero) (prefixCost .liveOne) + 0 = 0) ∧
    (∀ w : PrefixWitness, canExtendToY w = true → fullCostToY w = 1) ∧
    ¬ Best (fun w => canExtendToY w = true) fullCostToY 0 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro w hw
    cases w <;> simp_all [canExtendToY, fullCostToY, prefixCost, edgeCostToY]
  · rintro ⟨⟨w, hw, hcost⟩, _⟩
    cases w
    · simp [canExtendToY] at hw
    · simp [fullCostToY, prefixCost, edgeCostToY] at hcost

/-- Refining the report to preserve `canExtendToY` recovers exact minimum `1`. -/
theorem hj_refined_report_recovers_exact_cost :
    Best (fun w => canExtendToY w = true) fullCostToY 1 := by
  constructor
  · exact ⟨.liveOne, rfl, rfl⟩
  · intro w hw
    cases w
    · contradiction
    · simp [fullCostToY, prefixCost, edgeCostToY]

def branchLeft (x : Int) : Int := (x + 1) ^ 2
def branchRight (x : Int) : Int := (x - 1) ^ 2
def branchLeftSlope (x : Int) : Int := 2 * (x + 1)
def branchRightSlope (x : Int) : Int := 2 * (x - 1)

private theorem branch_diff_identity (x : Int) :
    branchRight x - branchLeft x = -4 * x := by
  unfold branchRight branchLeft
  grind

/-- Crossing branches agree at `x = 0`, exchange minimizing order across `0`,
and have distinct slopes `2 ≠ -2` at the crossing point. -/
theorem crossing_branches_distinct_slopes :
    branchLeft 0 = branchRight 0 ∧
    branchLeftSlope 0 ≠ branchRightSlope 0 ∧
    (∀ x : Int, x < 0 → branchLeft x < branchRight x) ∧
    (∀ x : Int, x > 0 → branchRight x < branchLeft x) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro x hx
    have hdiff := branch_diff_identity x
    omega
  · intro x hx
    have hdiff := branch_diff_identity x
    omega

/-- Cleared-denominator 1D free-particle endpoint PDE identity:
for `S(t, x) = m (x - x₀)^2 / (2 t)`, multiplying `S_t + S_x^2 / (2 m) = 0`
by `2 m t^2` yields `m * (-m * Δ^2) + (m * Δ)^2 = 0` where `Δ = x - x₀`. -/
theorem free_particle_cleared_pde_identity (m x x0 : Int) :
    let delta := x - x0
    m * (-(m * delta ^ 2)) + (m * delta) ^ 2 = 0 := by
  intro delta
  grind

/-- Cleared-denominator discrete Bellman excess identity for 1D free particle:
multiplying `S(t - h, x - h v) + h (m v^2 / 2) - S(t, x)` by `2 t (t - h)` yields
`m h (t v - Δ)^2` where `Δ = x - x₀`. -/
theorem free_particle_discrete_bellman_cleared_identity
    (m x0 t x h v : Int) :
    let delta := x - x0
    t * (m * (delta - h * v) ^ 2) + h * t * (t - h) * (m * v ^ 2) -
        (t - h) * (m * delta ^ 2) =
      m * h * (t * v - delta) ^ 2 := by
  intro delta
  grind

private theorem int_sq_pos_of_ne_zero (z : Int) (hz : z ≠ 0) : 0 < z ^ 2 := by
  have hsq : z ^ 2 = z * z := by grind
  rw [hsq]
  have hcases : 0 < z ∨ z < 0 := by omega
  rcases hcases with hpos | hneg
  · exact Int.mul_pos hpos hpos
  · have hneg_pos : 0 < -z := by omega
    have hmul : (-z) * (-z) = z * z := by grind
    rw [← hmul]
    exact Int.mul_pos hneg_pos hneg_pos

/-- The cleared discrete Bellman excess vanishes on `t * v = x - x₀` and is
strictly positive for `m > 0`, `h > 0`, `t * v ≠ x - x₀`. -/
theorem free_particle_bellman_minimality_cleared
    (m x0 t x h v : Int) (hm : 0 < m) (hh : 0 < h) :
    let delta := x - x0
    let excess :=
      t * (m * (delta - h * v) ^ 2) + h * t * (t - h) * (m * v ^ 2) -
        (t - h) * (m * delta ^ 2)
    (t * v = delta → excess = 0) ∧ (t * v ≠ delta → 0 < excess) := by
  intro delta excess
  have hid := free_particle_discrete_bellman_cleared_identity m x0 t x h v
  change excess = m * h * (t * v - delta) ^ 2 at hid
  constructor
  · intro heq
    rw [hid, heq]
    grind
  · intro hne
    rw [hid]
    have hnz : t * v - delta ≠ 0 := by omega
    have hsq : 0 < (t * v - delta) ^ 2 := int_sq_pos_of_ne_zero _ hnz
    exact Int.mul_pos (Int.mul_pos hm hh) hsq


private theorem fin2_dichotomy (q : Fin 2) : q = 0 ∨ q = 1 := by
  match q with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

/-- Cleared two-clock quadratic defect.
`K(u,h) = m * u^2 / (2 * h)` is not formed. Clearing `2 * h * k * (h + k)`
leaves this identity. Positivity of that denominator is a further assumption. -/
theorem relational_quadratic_defect_cleared (m u h v k : Int) :
    m * (u ^ 2 * k * (h + k) + v ^ 2 * h * (h + k) - (u + v) ^ 2 * h * k)
      = m * (k * u - h * v) ^ 2 := by
  grind

theorem relational_quadratic_defect_nonneg (m u h v k : Int) (hm : 0 ≤ m) :
    0 ≤ m * (u ^ 2 * k * (h + k) + v ^ 2 * h * (h + k) - (u + v) ^ 2 * h * k) := by
  rw [relational_quadratic_defect_cleared]
  by_cases hm0 : m = 0
  · subst hm0
    omega
  · have hmpos : 0 < m := by omega
    by_cases hz : k * u - h * v = 0
    · rw [hz]
      omega
    · have hlt : 0 < m * (k * u - h * v) ^ 2 :=
        Int.mul_pos hmpos (int_sq_pos_of_ne_zero _ hz)
      omega

theorem relational_quadratic_defect_eq_zero_iff
    (m u h v k : Int) (hm : m ≠ 0) :
    m * (u ^ 2 * k * (h + k) + v ^ 2 * h * (h + k) - (u + v) ^ 2 * h * k) = 0
      ↔ k * u = h * v := by
  rw [relational_quadratic_defect_cleared]
  constructor
  · intro hz
    have hprod : m = 0 ∨ (k * u - h * v) ^ 2 = 0 := (Int.mul_eq_zero).mp hz
    have hsq : (k * u - h * v) ^ 2 = 0 := hprod.resolve_left hm
    by_cases h0 : k * u - h * v = 0
    · omega
    · have hpos : 0 < (k * u - h * v) ^ 2 := int_sq_pos_of_ne_zero _ h0
      omega
  · intro hrate
    have hz : k * u - h * v = 0 := by omega
    rw [hz]
    omega

/-- Same endpoint report, unequal quadratic cost on unit clocks with `m = 2`.
History A steps `1` then `1` and costs `2`. History B steps `0` then `2` and costs `4`. -/
theorem endpoint_collision_unequal_quadratic_cost :
    (2 * (1 : Int) ^ 2 / 2 + 2 * (1 : Int) ^ 2 / 2 = 2) ∧
      (2 * (0 : Int) ^ 2 / 2 + 2 * (2 : Int) ^ 2 / 2 = 4) ∧
      (1 + 1 = (0 + 2 : Int)) ∧
      (2 : Int) ≠ 4 := by
  decide

/-- `best_append` attains the smaller of two supplied edge costs.
The costs `2` and `4` are inputs. The defect identity does not select them. -/
theorem collision_best_append_selects_smaller_supplied_cost :
    Best (fun _ : Sigma (fun _ : Fin 2 => Unit) => True ∧ True)
      (fun h => (0 : Int) + (if h.1 = 0 then 2 else 4)) 2 := by
  have inner : ∀ q : Fin 2, True → Best (fun _ : Unit => True) (fun _ => (0 : Int)) 0 := by
    intro q _
    constructor
    · exact ⟨(), trivial, rfl⟩
    · intro x _
      have : (fun _ : Unit => (0 : Int)) x = 0 := rfl
      omega
  have outer : Best (fun _ : Fin 2 => True)
      (fun q => (0 : Int) + (if q = 0 then (2 : Int) else 4)) 2 := by
    constructor
    · exact ⟨0, trivial, by decide⟩
    · intro q _
      rcases fin2_dichotomy q with hq0 | hq1
      · subst hq0
        decide
      · subst hq1
        decide
  exact best_append (eligible := fun _ : Fin 2 => True) (ok := fun _ _ => True)
    (cost := fun _ _ => (0 : Int)) (prior := fun _ : Fin 2 => 0)
    (edge := fun q : Fin 2 => if q = 0 then 2 else 4) (value := 2) inner outer

#print axioms apart_irrefl
#print axioms witnessed_apart_has_distinct_endpoints
#print axioms fiber_collision_precludes_readback
#print axioms zero_report_loses_sign
#print axioms allZeroList_iff_dot_all_zero
#print axioms restricted_direction_misses_residual
#print axioms two_edge_momentum_balance_iff_midpoint
#print axioms two_edge_residual_identity
#print axioms quadratic_increment_identity
#print axioms quadratic_action_shift_nonzero
#print axioms shear_area_preserving
#print axioms noether_translation_commutes
#print axioms free_flow_preserves_momentum
#print axioms best_append
#print axioms layered_step_attained
#print axioms hj_coarse_report_countermodel
#print axioms hj_refined_report_recovers_exact_cost
#print axioms crossing_branches_distinct_slopes
#print axioms free_particle_cleared_pde_identity
#print axioms free_particle_discrete_bellman_cleared_identity
#print axioms free_particle_bellman_minimality_cleared
#print axioms relational_quadratic_defect_cleared
#print axioms relational_quadratic_defect_nonneg
#print axioms relational_quadratic_defect_eq_zero_iff
#print axioms endpoint_collision_unequal_quadratic_cost
#print axioms collision_best_append_selects_smaller_supplied_cost

end HamiltonJacobi
