/-!
# Finite Hamilton–Jacobi Recurrence, Countermodels, and Endpoint Identities

Standalone Core Lean 4.33.0 formalization (zero Mathlib imports, zero `sorry`)
for `experiments/ana_001_to_hamilton_jacobi`.

Mechanizes:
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

#print axioms apart_irrefl
#print axioms witnessed_apart_has_distinct_endpoints
#print axioms fiber_collision_precludes_readback
#print axioms zero_report_loses_sign
#print axioms best_append
#print axioms layered_step_attained
#print axioms hj_coarse_report_countermodel
#print axioms hj_refined_report_recovers_exact_cost
#print axioms crossing_branches_distinct_slopes
#print axioms free_particle_cleared_pde_identity
#print axioms free_particle_discrete_bellman_cleared_identity
#print axioms free_particle_bellman_minimality_cleared

end HamiltonJacobi
