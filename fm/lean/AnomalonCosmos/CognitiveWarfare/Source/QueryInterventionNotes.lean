namespace QueryInterventionNotes

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/- The keys below identify files. They do not represent filesystem reads. -/

inductive Note where
  | action_dependent_query_planning
  | adaptive_query_depth
  | certified_guarded_transition_planner
  | coarsest_intervention_quotient
  | exact_intervention_quotient
  | finite_prefix_budget
  | guarded_update_invariant
  | intervention_abstraction
  | intervention_correction_window
  | intervention_cost_certificate
  | intervention_enclosure_deadline
  | intervention_enclosure_threshold
  | intervention_enclosure_updates
  | intervention_refusal_certificate
  | intervention_transition_support
  | latency_detection_deadline
  | latency_endpoints
  | query_obstruction_witness
  deriving DecidableEq

inductive Family where
  | InterventionPlanning
  | AdaptiveQueries
  | LatencyEndpoints
  | CertifiedGuardedTransitionPlanner
  | FinitePrefixBudget
  | ReportFibers
  deriving DecidableEq

inductive RustStem where
  | intervention_planning
  | adaptive_queries
  | latency_endpoints
  | certified_guarded_transition_planner
  | prefix_budget
  | guarded_updates
  deriving DecidableEq

inductive RustFile where
  | src (stem : RustStem)
  | test (stem : RustStem)
  deriving DecidableEq

def rustStem : Family → RustStem
  | .InterventionPlanning => .intervention_planning
  | .AdaptiveQueries => .adaptive_queries
  | .LatencyEndpoints => .latency_endpoints
  | .CertifiedGuardedTransitionPlanner => .certified_guarded_transition_planner
  | .FinitePrefixBudget => .prefix_budget
  | .ReportFibers => .guarded_updates

def srcKey (f : Family) : RustFile := .src (rustStem f)
def testKey (f : Family) : RustFile := .test (rustStem f)

def families : List Family :=
  [.InterventionPlanning, .AdaptiveQueries, .LatencyEndpoints,
   .CertifiedGuardedTransitionPlanner, .FinitePrefixBudget, .ReportFibers]

def bindings : List (Note × Family) :=
  [(.action_dependent_query_planning, .InterventionPlanning),
   (.adaptive_query_depth, .AdaptiveQueries),
   (.certified_guarded_transition_planner, .CertifiedGuardedTransitionPlanner),
   (.coarsest_intervention_quotient, .InterventionPlanning),
   (.exact_intervention_quotient, .InterventionPlanning),
   (.finite_prefix_budget, .FinitePrefixBudget),
   (.guarded_update_invariant, .ReportFibers),
   (.intervention_abstraction, .InterventionPlanning),
   (.intervention_correction_window, .InterventionPlanning),
   (.intervention_cost_certificate, .InterventionPlanning),
   (.intervention_enclosure_deadline, .InterventionPlanning),
   (.intervention_enclosure_threshold, .InterventionPlanning),
   (.intervention_enclosure_updates, .InterventionPlanning),
   (.intervention_refusal_certificate, .InterventionPlanning),
   (.intervention_transition_support, .InterventionPlanning),
   (.latency_detection_deadline, .LatencyEndpoints),
   (.latency_endpoints, .LatencyEndpoints),
   (.query_obstruction_witness, .AdaptiveQueries)]

def histogram {K : Type} [DecidableEq K] (key : Family → K) : List Nat :=
  families.map fun f =>
    (bindings.filter (fun r => decide (key r.2 = key f))).length

def profile : List Nat := [11, 2, 2, 1, 1, 1]

-- One historical count per distinct test target, not per referencing note.
def historical : Family → Nat
  | .InterventionPlanning => 19
  | .AdaptiveQueries => 8
  | .LatencyEndpoints => 28
  | .CertifiedGuardedTransitionPlanner => 5
  | .FinitePrefixBudget => 2
  | .ReportFibers => 3

theorem binding_inventory :
    bindings.length = 18 ∧ (bindings.map Prod.fst).Nodup := by decide
#print axioms binding_inventory

theorem every_note_listed (n : Note) : n ∈ bindings.map Prod.fst := by
  cases n <;> decide
#print axioms every_note_listed

theorem every_family_listed (f : Family) : f ∈ families := by
  cases f <;> decide
#print axioms every_family_listed

theorem target_partitions :
    families.length = 6 ∧ families.Nodup ∧
    (families.map srcKey).Nodup ∧ (families.map testKey).Nodup ∧
    histogram (fun f => f) = profile ∧
    histogram srcKey = profile ∧ histogram testKey = profile := by decide
#print axioms target_partitions

theorem historical_cases_not_bindings :
    families.map historical = [19, 8, 28, 5, 2, 3] ∧
    (families.map historical).sum = 65 ∧
    (histogram testKey).sum = 18 ∧
    (families.map historical).sum ≠ bindings.length := by decide
#print axioms historical_cases_not_bindings

/- A row contains (charge, next budget). Looking beyond the end of the
   list returns the spend and remaining budget of the whole list. -/

abbrev Ledger := List (Nat × Nat)

def localFits : Nat → Ledger → Prop
  | _, [] => True
  | b, r :: rs => r.2 + r.1 ≤ b ∧ localFits r.2 rs

def spentAt : Ledger → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | r :: rs, k + 1 => r.1 + spentAt rs k

def budgetAt : Nat → Ledger → Nat → Nat
  | b, [], _ => b
  | b, _ :: _, 0 => b
  | _, r :: rs, k + 1 => budgetAt r.2 rs k

theorem finite_prefix_bound (rs : Ledger) (b0 k : Nat)
    (h : localFits b0 rs) :
    spentAt rs k + budgetAt b0 rs k ≤ b0 := by
  induction rs generalizing b0 k with
  | nil => simp [spentAt, budgetAt]
  | cons r rs ih =>
    cases k with
    | zero => simp [spentAt, budgetAt]
    | succ k =>
      change r.2 + r.1 ≤ b0 ∧ localFits r.2 rs at h
      have tail : spentAt rs k + budgetAt r.2 rs k ≤ r.2 := ih _ _ h.2
      have drop := h.1
      change r.1 + spentAt rs k + budgetAt r.2 rs k ≤ b0
      omega
#print axioms finite_prefix_bound

section Guards

variable {S A : Type}

def step (I : S → Prop) [DecidablePred I] (F : A → S → S)
    (a : A) (s : S) : S :=
  if I (F a s) then F a s else s

def runGuarded (I : S → Prop) [DecidablePred I] (F : A → S → S) :
    List A → S → S
  | [], s => s
  | a :: w, s => runGuarded I F w (step I F a s)

-- Unlike runGuarded, preview aborts the entire word on a rejected step.
def preview (I : S → Prop) [DecidablePred I] (F : A → S → S) :
    List A → S → Option S
  | [], s => some s
  | a :: w, s =>
    if I (F a s) then preview I F w (F a s) else none

def transact (I : S → Prop) [DecidablePred I] (F : A → S → S)
    (w : List A) (s0 : S) : S :=
  (preview I F w s0).getD s0

variable (I : S → Prop) [DecidablePred I] (F : A → S → S)

theorem step_refused (a : A) (s : S) (h : ¬ I (F a s)) :
    step I F a s = s := by
  simp [step, h]
#print axioms step_refused

theorem step_safe (a : A) (s : S) (hs : I s) : I (step I F a s) := by
  exact if h : I (F a s) then
    (by simpa only [step, if_pos h] using h)
  else
    (by simpa only [step, if_neg h] using hs)
#print axioms step_safe

theorem run_guarded_safe (w : List A) (s : S) (hs : I s) :
    I (runGuarded I F w s) := by
  induction w generalizing s with
  | nil => exact hs
  | cons a w ih =>
    exact ih (step I F a s) (step_safe I F a s hs)
#print axioms run_guarded_safe

theorem preview_append (u v : List A) (s : S) :
    preview I F (u ++ v) s =
      (preview I F u s).bind (fun mid => preview I F v mid) := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih =>
    exact if h : I (F a s) then
      (by simpa only [List.cons_append, preview, if_pos h] using ih (F a s))
    else
      (by simp [List.cons_append, preview, h])
#print axioms preview_append

theorem transaction_refusal (w : List A) (s0 : S)
    (h : preview I F w s0 = none) : transact I F w s0 = s0 := by
  simp [transact, h]
#print axioms transaction_refusal

theorem refusal_after_successful_prefix (u v : List A) (a : A) (s0 mid : S)
    (hp : preview I F u s0 = some mid) (bad : ¬ I (F a mid)) :
    transact I F (u ++ (a :: v)) s0 = s0 := by
  apply transaction_refusal I F
  rw [preview_append I F, hp]
  change (if I (F a mid) then preview I F v (F a mid) else none) = none
  exact if_neg bad
#print axioms refusal_after_successful_prefix

end Guards

theorem strict_open_margin_deadline (E0 g m t : Nat)
    (hm : E0 < m) (hg : 0 < g) :
    t ≤ (m - E0 - 1) / g ↔ E0 + g * t < m := by
  rw [Nat.le_div_iff_mul_le hg, Nat.mul_comm g t]
  constructor <;> intro h <;> omega
#print axioms strict_open_margin_deadline

theorem enclosure_threshold (E q Lb : Nat) (hq : q ≤ Lb) :
    E + q < Lb ↔ E < Lb - q := by
  constructor <;> intro h <;> omega
#print axioms enclosure_threshold

/- Queries here do not change the world. A depth bound is an upper bound:
   a leaf is allowed even if the remaining depth is positive. -/

inductive QTree (Q : Type) where
  | leaf (prediction : Int)
  | ask (q : Q) (no yes : QTree Q)

def allowedAt {Q : Type} (p : Q → Prop) : Nat → QTree Q → Prop
  | _, .leaf _ => True
  | 0, .ask _ _ _ => False
  | n + 1, .ask q l r => p q ∧ allowedAt p n l ∧ allowedAt p n r

def predict {Q W : Type} (answer : Q → W → Bool) (x : W) : QTree Q → Int
  | .leaf z => z
  | .ask q l r =>
    if answer q x then predict answer x r else predict answer x l

def agreeOn {Q W : Type} (p : Q → Prop) (answer : Q → W → Bool)
    (x y : W) : Prop :=
  ∀ q, p q → answer q x = answer q y

theorem same_prediction {Q W : Type} (p : Q → Prop) (answer : Q → W → Bool)
    (x y : W) (same : agreeOn p answer x y)
    (n : Nat) (t : QTree Q) (ok : allowedAt p n t) :
    predict answer x t = predict answer y t := by
  induction t generalizing n with
  | leaf z => rfl
  | ask q l r il ir =>
    cases n with
    | zero => exact False.elim ok
    | succ n =>
      change p q ∧ allowedAt p n l ∧ allowedAt p n r at ok
      simp only [predict, same q ok.1, il n ok.2.1, ir n ok.2.2]
#print axioms same_prediction

def fits (value : Int) (tol : Nat) (z : Int) : Prop :=
  2 * value - (tol : Int) ≤ z ∧ z ≤ 2 * value + (tol : Int)

theorem query_obstruction {Q W : Type} (p : Q → Prop) (answer : Q → W → Bool)
    (x y : W) (same : agreeOn p answer x y) (value : W → Int)
    (tol : Nat) (gap : (tol : Int) < value y - value x) (n : Nat) :
    ¬ ∃ t : QTree Q, allowedAt p n t ∧
        fits (value x) tol (predict answer x t) ∧
        fits (value y) tol (predict answer y t) := by
  intro h
  obtain ⟨t, ok, hx, hy⟩ := h
  have upper : predict answer x t ≤ 2 * value x + (tol : Int) := hx.2
  have lower : 2 * value y - (tol : Int) ≤ predict answer y t := hy.1
  rw [same_prediction p answer x y same n t ok] at upper
  omega
#print axioms query_obstruction

/- Interventions can change the belief. A feasible first action needs
   continuations at all reachable beliefs, not just at one of them. -/

structure Game (B A : Type) where
  leaf : B → Prop
  permit : B → A → Prop
  reach : B → A → B → Prop

def feasible {B A : Type} (G : Game B A) : Nat → B → Prop
  | 0, b => G.leaf b
  | n + 1, b =>
    G.leaf b ∨ ∃ a, G.permit b a ∧ ∀ c, G.reach b a c → feasible G n c

theorem closed_refusal {B A : Type} (G : Game B A) (R : B → Prop)
    (noLeaf : ∀ b, R b → ¬ G.leaf b)
    (closed : ∀ b, R b → ∀ a, G.permit b a → ∃ c, G.reach b a c ∧ R c)
    (n : Nat) : ∀ b, R b → ¬ feasible G n b := by
  induction n with
  | zero =>
    intro b hb
    exact noLeaf b hb
  | succ n ih =>
    intro b hb plan
    rcases plan with hl | ⟨a, hp, children⟩
    · exact noLeaf b hb hl
    · obtain ⟨c, reached, hc⟩ := closed b hb a hp
      exact ih c hc (children c reached)
#print axioms closed_refusal

-- One-way, horizon-only lifting. No converse or cost comparison is used.
theorem lift_feasible {C D A : Type} (conc : Game C A) (abstr : Game D A)
    (view : C → D)
    (leafOK : ∀ b, abstr.leaf (view b) → conc.leaf b)
    (permitOK : ∀ b a, abstr.permit (view b) a → conc.permit b a)
    (covers : ∀ b a c, conc.reach b a c → abstr.reach (view b) a (view c))
    (n : Nat) : ∀ b, feasible abstr n (view b) → feasible conc n b := by
  induction n with
  | zero =>
    intro b h
    exact leafOK b h
  | succ n ih =>
    intro b h
    rcases h with hl | ⟨a, hp, children⟩
    · exact Or.inl (leafOK b hl)
    · exact Or.inr ⟨a, permitOK b a hp,
        fun c hc => ih c (children (view c) (covers b a c hc))⟩
#print axioms lift_feasible

/- Symbolic evidence events. A counterexample log suffices to distinguish
   a reference plus a passing suite from a check of the referenced note. -/

inductive Event where
  | cites (n : Note) (f : Family)
  | passed (f : Family) (casesRun : Nat)
  | readBytes (n : Note)
  | matchedPinsAndLinks (n : Note)
  deriving DecidableEq

def citationLog (n : Note) (f : Family) : List Event :=
  [.cites n f, .passed f (historical f)]

def noteCheck (n : Note) (log : List Event) : Prop :=
  Event.readBytes n ∈ log ∧ Event.matchedPinsAndLinks n ∈ log

theorem note_reference_not_check (n : Note) (f : Family) :
    Event.cites n f ∈ citationLog n f ∧
    Event.passed f (historical f) ∈ citationLog n f ∧
    ¬ noteCheck n (citationLog n f) := by
  simp [citationLog, noteCheck]
#print axioms note_reference_not_check

theorem note_read_and_matched (n : Note) (log : List Event) :
    noteCheck n (.readBytes n :: .matchedPinsAndLinks n :: log) := by
  simp [noteCheck]
#print axioms note_read_and_matched

end QueryInterventionNotes
