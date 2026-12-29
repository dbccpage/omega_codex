/-
# PricedObservation: Lean for GEN-WDP-47 (finite priced observation), Codex slice C

AuthorityEffect: None. Ticket OBL-03, slice C (decision CODEX-C option A, slice
agreement CODEX-C-SLICE). Source, read-only: omega_codex `2362584`,
`atlas/finite_obstruction_calculus/witnessed_difference_programme/witnessed_difference_programme.md`
section 14.6 (GEN-WDP-47, line 4733) and
`.../witnessed_difference_programme/docs/01_substantiated/minimum_cost_sufficient_observation.md`
(COST-D01, COST-P01, COST-P02, COST-P04, COST-E01, COST-P03 Fano fixture).

Core Lean only, no imports, no Mathlib. Representation choices (admissions):
* states are `Fin n`, instruments `Fin k` (A1, finite);
* `p`, `q`, `m_i` are supplied functions into types with decidable equality (A2, A4);
* prices are natural numerators over an explicit common denominator `den` (A3 via T0;
  decision Q1); positivity is the predicate `Instance.Admissible`, used only where needed;
* worst-case (minimax) cost along a state's path (A6); measurements do not change the state
  (A7); a fixed suite costs the sum of its members' prices, once each (A8);
* subsets `C` are lists; unordered pairs `{x, y}` are read as ordered pairs `x y`;
* a strategy is a decision tree `Tree k M`, returned as data (decision Q2).

Results: T0 `same_rational_prices` and the `*_scale` family; T1 `sufficient_iff_hits`;
T2 `fixed_infeasible_iff`; T3 `branch_shorter`, `V_bellman`, `bellman_unique`;
T4 `V_le_wc`; T5 `optimalTree_spec`, `V_eq_fin_iff`, `V_eq_inf_iff`; T6 `adaptiveOpt_spec`,
`adaptiveOpt_empty`, `adaptiveOpt_le_fixedOpt`; T7 `feasibility_iff`, `strategy_exists_iff`;
the fixed optimum `fixedOpt_spec`; named witnesses in `Witness`.
Not attempted: the report-monotonicity remark of section 14.6, the LP and packing bounds of
COST-P03 (only the Fano integer optimum is checked), COST-P05 approximate decoding, and the
caps A5 (the Lean model has no caps). The finite caps and BigRational prices are the Rust
side's (omega_wdp::observation_cost).
-/
set_option linter.unusedSectionVars false

set_option autoImplicit false

namespace OmegaCodex.PricedObservation

/-! ## Extended costs -/

/-- A finite price or `+∞`. Infeasibility is `inf`, never a large finite number. -/
inductive Cost where
  | fin : Nat → Cost
  | inf : Cost
  deriving DecidableEq, Repr

namespace Cost

/-- `c + v` with `c + ∞ = ∞`. -/
def addNat (c : Nat) : Cost → Cost
  | fin v => fin (c + v)
  | inf => inf

def max : Cost → Cost → Cost
  | fin a, fin b => fin (Max.max a b)
  | _, _ => inf

def min : Cost → Cost → Cost
  | fin a, fin b => fin (Min.min a b)
  | fin a, inf => fin a
  | inf, b => b

/-- The order of `Nat ∪ {∞}`. -/
def le : Cost → Cost → Prop
  | fin a, fin b => a ≤ b
  | _, inf => True
  | inf, fin _ => False

instance : LE Cost := ⟨le⟩

instance decLe : (a b : Cost) → Decidable (a ≤ b)
  | fin a, fin b => inferInstanceAs (Decidable (a ≤ b))
  | fin _, inf => isTrue trivial
  | inf, inf => isTrue trivial
  | inf, fin _ => isFalse (fun h => h)

/-- Multiply a finite value by `k`; `k · ∞ = ∞`. -/
def scale (k : Nat) : Cost → Cost
  | fin a => fin (k * a)
  | inf => inf

theorem fin_le_fin {a b : Nat} : (fin a ≤ fin b) ↔ a ≤ b := Iff.rfl

theorem le_inf (a : Cost) : a ≤ inf := by cases a <;> exact trivial

theorem le_refl (a : Cost) : a ≤ a := by
  cases a
  · exact Nat.le_refl _
  · exact trivial

theorem le_trans {a b c : Cost} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  cases a <;> cases b <;> cases c <;>
    first | exact trivial | exact Nat.le_trans h1 h2 | exact absurd h1 id | exact absurd h2 id

theorem inf_le {a : Cost} (h : inf ≤ a) : a = inf := by
  cases a
  · exact absurd h id
  · rfl

end Cost

/-- Maximum of a list of extended costs; `0` for the empty list. -/
def maxList (l : List Cost) : Cost := l.foldr Cost.max (.fin 0)

/-- Minimum of a list of extended costs; `∞` for the empty list. -/
def minList (l : List Cost) : Cost := l.foldr Cost.min .inf

/-- Maximum of a list of naturals; `0` for the empty list. -/
def natMax (l : List Nat) : Nat := l.foldr max 0

theorem natMax_le_iff {l : List Nat} {b : Nat} : natMax l ≤ b ↔ ∀ a ∈ l, a ≤ b := by
  induction l with
  | nil => exact ⟨fun _ a h => absurd h (List.not_mem_nil), fun _ => Nat.zero_le _⟩
  | cons x l ih =>
    show max x (natMax l) ≤ b ↔ _
    rw [Nat.max_def]
    constructor
    · intro h a ha
      cases List.mem_cons.mp ha with
      | inl e => subst e; split at h <;> omega
      | inr hm =>
        have : natMax l ≤ b := by split at h <;> omega
        exact ih.mp this a hm
    · intro h
      have h1 := h x List.mem_cons_self
      have h2 := ih.mpr (fun a ha => h a (List.mem_cons_of_mem _ ha))
      split <;> omega

theorem le_natMax {l : List Nat} {a : Nat} (h : a ∈ l) : a ≤ natMax l :=
  natMax_le_iff.mp (Nat.le_refl _) a h

theorem natMax_mem {l : List Nat} (h : l ≠ []) : natMax l ∈ l := by
  induction l with
  | nil => exact absurd rfl h
  | cons x l ih =>
    show max x (natMax l) ∈ x :: l
    rw [Nat.max_def]
    cases l with
    | nil => show (if x ≤ 0 then 0 else x) ∈ [x]; split <;> simp_all
    | cons y l' =>
      have := ih (List.cons_ne_nil _ _)
      split
      · exact List.mem_cons_of_mem _ this
      · exact List.mem_cons_self

theorem maxList_le_iff {l : List Cost} {b : Nat} :
    maxList l ≤ .fin b ↔ ∀ c ∈ l, c ≤ .fin b := by
  induction l with
  | nil => exact ⟨fun _ c h => absurd h (List.not_mem_nil), fun _ => Nat.zero_le _⟩
  | cons x l ih =>
    show Cost.max x (maxList l) ≤ .fin b ↔ _
    constructor
    · intro h c hc
      cases x with
      | inf => exact absurd h id
      | fin a =>
        cases hl : maxList l with
        | inf => rw [hl] at h; exact absurd h id
        | fin m =>
          rw [hl] at h
          have h' : max a m ≤ b := h
          have ha : a ≤ b := Nat.le_trans (Nat.le_max_left a m) h'
          have hm : m ≤ b := Nat.le_trans (Nat.le_max_right a m) h'
          cases List.mem_cons.mp hc with
          | inl e => subst e; exact ha
          | inr hm' => exact ih.mp (by rw [hl]; exact hm) c hm'
    · intro h
      have hx := h x List.mem_cons_self
      have hl := ih.mpr (fun c hc => h c (List.mem_cons_of_mem _ hc))
      cases x with
      | inf => exact absurd hx id
      | fin a =>
        cases hm : maxList l with
        | inf => rw [hm] at hl; exact absurd hl id
        | fin m =>
          rw [hm] at hl
          exact Nat.max_le.mpr ⟨hx, hl⟩

theorem le_maxList {l : List Cost} {c : Cost} (h : c ∈ l) : c ≤ maxList l := by
  cases hm : maxList l with
  | inf => exact Cost.le_inf c
  | fin b => exact maxList_le_iff.mp (by rw [hm]; exact Cost.le_refl _) c h

theorem maxList_ne_inf {l : List Cost} (h : maxList l ≠ .inf) (c : Cost) (hc : c ∈ l) :
    c ≠ .inf := by
  intro e
  subst e
  exact h (Cost.inf_le (le_maxList hc))

/-- A finite maximum over a nonempty list is attained. -/
theorem maxList_attained {l : List Cost} {b : Nat} (hne : l ≠ []) (h : maxList l = .fin b) :
    .fin b ∈ l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x l ih =>
    have h' : Cost.max x (maxList l) = .fin b := h
    cases x with
    | inf => exact absurd h' (by intro e; cases e)
    | fin a =>
      cases hm : maxList l with
      | inf => rw [hm] at h'; cases h'
      | fin m =>
        rw [hm] at h'
        have hb : max a m = b := by cases h'; rfl
        rw [Nat.max_def] at hb
        cases l with
        | nil =>
          have : m = 0 := by cases hm; rfl
          subst this
          split at hb
          · have : a = 0 := by omega
            subst this; subst hb; exact List.mem_cons_self
          · subst hb; exact List.mem_cons_self
        | cons y l' =>
          split at hb
          · subst hb; exact List.mem_cons_of_mem _ (ih (List.cons_ne_nil _ _) hm)
          · subst hb; exact List.mem_cons_self

theorem minList_le {l : List Cost} {c : Cost} (h : c ∈ l) : minList l ≤ c := by
  induction l with
  | nil => exact absurd h (List.not_mem_nil)
  | cons x l ih =>
    show Cost.min x (minList l) ≤ c
    have key : Cost.min x (minList l) ≤ x ∧ Cost.min x (minList l) ≤ minList l := by
      cases x with
      | inf => exact ⟨Cost.le_inf _, Cost.le_refl _⟩
      | fin a =>
        cases minList l with
        | inf => exact ⟨Nat.le_refl a, trivial⟩
        | fin m => exact ⟨Nat.min_le_left a m, Nat.min_le_right a m⟩
    cases List.mem_cons.mp h with
    | inl e => subst e; exact key.1
    | inr hm => exact Cost.le_trans key.2 (ih hm)

/-- A finite minimum is attained. -/
theorem minList_attained {l : List Cost} {b : Nat} (h : minList l = .fin b) : .fin b ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    have h' : Cost.min x (minList l) = .fin b := h
    cases x with
    | inf => exact List.mem_cons_of_mem _ (ih h')
    | fin a =>
      cases hm : minList l with
      | inf => rw [hm] at h'; cases h'; exact List.mem_cons_self
      | fin m =>
        rw [hm] at h'
        have hb : min a m = b := by cases h'; rfl
        rw [Nat.min_def] at hb
        split at hb
        · subst hb; exact List.mem_cons_self
        · subst hb; exact List.mem_cons_of_mem _ (ih hm)

theorem minList_eq_inf {l : List Cost} (h : minList l = .inf) : ∀ c ∈ l, c = .inf := by
  intro c hc
  exact Cost.inf_le (h ▸ minList_le hc)

/-! ## The instance -/

/-- A finite priced-observation instance (GEN-WDP-47, section 14.6).
States are `Fin n`, instruments are `Fin k`. `report` is the free report `p`,
`question` the protected question `q`, `meas i` the measurement `m_i`.
Prices are presented after common-denominator scaling (decision on Q1): the
rational price of instrument `i` is `price i / den`. `den` is carried as an explicit
field; it does not enter any computation, only the reading of values (T0). -/
structure Instance (n k : Nat) (P A M : Type) where
  report : Fin n → P
  question : Fin n → A
  meas : Fin k → Fin n → M
  price : Fin k → Nat
  den : Nat

/-- The positivity assumptions of the source (A3): a positive denominator and positive
prices. None of T1-T7 needs them; T0's argmin preservation needs a positive scale. -/
def Instance.Admissible {n k : Nat} {P A M : Type} (inst : Instance n k P A M) : Prop :=
  0 < inst.den ∧ ∀ i, 0 < inst.price i

/-- Decision trees over the shelf. `ask i f` pays for instrument `i` and continues with
`f a` on outcome `a`. Measurements do not change the state (A7, section 14.6). -/
inductive Tree (k : Nat) (M : Type) where
  | leaf : Tree k M
  | ask : Fin k → (M → Tree k M) → Tree k M

/-- A fixed suite, read as the set of its members. -/
abbrev Suite (k : Nat) := List (Fin k)

section Model

variable {n k : Nat} {P A M : Type} [DecidableEq P] [DecidableEq A] [DecidableEq M]
variable (inst : Instance n k P A M)

/-- All states. -/
def states (n : Nat) : List (Fin n) := List.finRange n

/-- All instruments (the whole shelf). -/
def shelf (k : Nat) : List (Fin k) := List.finRange k

/-- `x` and `y` form an unresolved pair: same free report, different answers (`U`). -/
def Unresolved (x y : Fin n) : Prop :=
  inst.report x = inst.report y ∧ inst.question x ≠ inst.question y

/-- `E_u`: the instruments that separate `x` and `y`. -/
def separators (x y : Fin n) : List (Fin k) :=
  (shelf k).filter fun i => decide (inst.meas i x ≠ inst.meas i y)

/-- The source's infeasibility witness: an unresolved pair that no instrument separates. -/
def BadPair (x y : Fin n) : Prop :=
  Unresolved inst x y ∧ ∀ i, inst.meas i x = inst.meas i y

/-- A fixed suite is sufficient when `q` is constant on every fiber of `(p, (m_i)_{i ∈ S})`. -/
def Sufficient (S : Suite k) : Prop :=
  ∀ x y : Fin n, inst.report x = inst.report y →
    (∀ i ∈ S, inst.meas i x = inst.meas i y) → inst.question x = inst.question y

/-- Executable sufficiency check (the fixed table's coverage column). -/
def sufficientB (S : Suite k) : Bool :=
  (states n).all fun x => (states n).all fun y =>
    !(decide (inst.report x = inst.report y) && S.all (fun i => decide (inst.meas i x = inst.meas i y)))
      || decide (inst.question x = inst.question y)

/-- A suite's executable membership check compares the bounded indices by value. -/
def suiteHas (S : Suite k) (i : Fin k) : Bool :=
  S.any fun j => Nat.beq i.val j.val

theorem suiteHas_iff (S : Suite k) (i : Fin k) : suiteHas S i = true ↔ i ∈ S := by
  rw [suiteHas, List.any_eq_true]
  exact ⟨fun ⟨j, belongs, eq⟩ => (Fin.ext (Nat.beq_eq.mp eq)).symm ▸ belongs,
    fun belongs => ⟨i, belongs, Nat.beq_eq.mpr rfl⟩⟩

/-- The members of a suite, once each, in instrument order. -/
def members (S : Suite k) : List (Fin k) := (shelf k).filter (suiteHas S)

/-- Sum of prices along a list of instruments. -/
def sumPrice (l : List (Fin k)) : Nat := l.foldr (fun i acc => inst.price i + acc) 0

/-- Cost of a fixed suite: the sum of its members' prices (A8). -/
def cost (S : Suite k) : Nat := sumPrice inst (members S)

/-- All sublists of a list. -/
def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => subsets l ++ (subsets l).map (a :: ·)

/-- The fixed table: every subset of the shelf with its cost, or `∞` if insufficient. -/
def fixedRow (S : Suite k) : Cost :=
  if sufficientB inst S then .fin (cost inst S) else .inf

/-- The exact fixed-suite optimum: the minimum of the complete fixed table. -/
def fixedOpt : Cost := minList ((subsets (shelf k)).map (fixedRow inst))

/-- `q` is constant on `C`, as a check. -/
def qconst (C : List (Fin n)) : Bool :=
  C.all fun x => C.all fun y => decide (inst.question x = inst.question y)

/-- `q` is constant on `C`. -/
def QConst (C : List (Fin n)) : Prop := ∀ x ∈ C, ∀ y ∈ C, inst.question x = inst.question y

/-- Instrument `i` takes at least two outcomes on `C`. -/
def splits (i : Fin k) (C : List (Fin n)) : Bool :=
  C.any fun x => C.any fun y => decide (inst.meas i x ≠ inst.meas i y)

/-- The branch of `C` on outcome `a` of instrument `i`. -/
def branch (i : Fin k) (C : List (Fin n)) (a : M) : List (Fin n) :=
  C.filter fun y => decide (inst.meas i y = a)

/-- The value of one Bellman option, given the values `V` of smaller sets. -/
def option (V : List (Fin n) → Cost) (C : List (Fin n)) (i : Fin k) : Cost :=
  if splits inst i C then
    Cost.addNat (inst.price i) (maxList (C.map fun x => V (branch inst i C (inst.meas i x))))
  else .inf

/-- The Bellman recursion with explicit fuel. -/
def Vf : Nat → List (Fin n) → Cost
  | 0, C => if qconst inst C then .fin 0 else .inf
  | f + 1, C => if qconst inst C then .fin 0 else minList ((shelf k).map (option inst (Vf f) C))

/-- The adaptive value `V(C)` (worst-case price). -/
def V (C : List (Fin n)) : Cost := Vf inst C.length C

/-- The price paid along the path of state `x`. -/
def pathCost : Tree k M → Fin n → Nat
  | .leaf, _ => 0
  | .ask i f, x => inst.price i + pathCost (f (inst.meas i x)) x

/-- Worst-case total price of a tree on `C` (A6: minimax, not expected cost). -/
def wc (t : Tree k M) (C : List (Fin n)) : Nat := natMax (C.map (pathCost inst t))

/-- A tree is correct on `C` when every leaf it reaches carries a constant answer. -/
def Correct : Tree k M → List (Fin n) → Prop
  | .leaf, C => QConst inst C
  | .ask i f, C => ∀ x ∈ C, Correct (f (inst.meas i x)) (branch inst i C (inst.meas i x))

/-- The free-report fiber of `x`. -/
def fiber (x : Fin n) : List (Fin n) := (states n).filter fun y => decide (inst.report y = inst.report x)

/-- The initial adaptive price `max_{z ∈ p(X)} V(p⁻¹(z))`, zero for empty `X`. -/
def adaptiveOpt : Cost := maxList ((states n).map fun x => V inst (fiber inst x))

/-- A report-first strategy chooses a tree after seeing the free report. -/
def ReportFirstCorrect (σ : P → Tree k M) : Prop :=
  ∀ x : Fin n, Correct inst (σ (inst.report x)) (fiber inst x)

/-- Worst-case price of a report-first strategy over all states. -/
def strategyCost (σ : P → Tree k M) : Nat :=
  natMax ((states n).map fun x => pathCost inst (σ (inst.report x)) x)

end Model


/-! ## Basic facts -/

section Basic

variable {n k : Nat} {P A M : Type} [DecidableEq P] [DecidableEq A] [DecidableEq M]
variable (inst : Instance n k P A M)

theorem exists_of_all_false {α : Type} {l : List α} {f : α → Bool} (h : l.all f = false) :
    ∃ x ∈ l, f x = false := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    cases ha : f a with
    | false => exact ⟨a, List.mem_cons_self, ha⟩
    | true =>
      have : l.all f = false := by
        simp only [List.all_cons, ha, Bool.true_and] at h; exact h
      obtain ⟨x, hx, hfx⟩ := ih this
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

theorem mem_states (x : Fin n) : x ∈ states n := List.mem_finRange x

theorem mem_shelf (i : Fin k) : i ∈ shelf k := List.mem_finRange i

theorem qconst_iff (C : List (Fin n)) : qconst inst C = true ↔ QConst inst C := by
  simp only [qconst, QConst, List.all_eq_true, decide_eq_true_eq]

theorem not_qconst_ne_nil {C : List (Fin n)} (h : qconst inst C = false) : C ≠ [] := by
  intro e; subst e; cases h

theorem mem_branch {i : Fin k} {C : List (Fin n)} {a : M} {y : Fin n} :
    y ∈ branch inst i C a ↔ y ∈ C ∧ inst.meas i y = a := by
  simp only [branch, List.mem_filter, decide_eq_true_eq]

theorem splits_iff (i : Fin k) (C : List (Fin n)) :
    splits inst i C = true ↔ ∃ x ∈ C, ∃ y ∈ C, inst.meas i x ≠ inst.meas i y := by
  simp only [splits, List.any_eq_true, decide_eq_true_eq]

/-- T3 (strict decrease). Every branch of a splitting measurement is strictly smaller. -/
theorem branch_shorter {i : Fin k} {C : List (Fin n)} (h : splits inst i C = true)
    (x : Fin n) : (branch inst i C (inst.meas i x)).length < C.length := by
  obtain ⟨y, hy, z, hz, hyz⟩ := (splits_iff inst i C).mp h
  apply List.length_filter_lt_length_iff_exists.mpr
  by_cases hyx : inst.meas i y = inst.meas i x
  · refine ⟨z, hz, ?_⟩
    intro hz'
    have : inst.meas i z = inst.meas i x := of_decide_eq_true hz'
    exact hyz (hyx.trans this.symm)
  · exact ⟨y, hy, fun hy' => hyx (of_decide_eq_true hy')⟩

/-- A non-splitting measurement leaves `C` unchanged on the outcome of any member. -/
theorem branch_eq_self {i : Fin k} {C : List (Fin n)} (h : splits inst i C = false)
    {x : Fin n} (hx : x ∈ C) : branch inst i C (inst.meas i x) = C := by
  apply List.filter_eq_self.mpr
  intro y hy
  apply decide_eq_true
  cases hd : decide (inst.meas i y = inst.meas i x) with
  | true => exact of_decide_eq_true hd
  | false =>
    have hne : inst.meas i y ≠ inst.meas i x := of_decide_eq_false hd
    have : splits inst i C = true := (splits_iff inst i C).mpr ⟨y, hy, x, hx, hne⟩
    rw [h] at this; cases this

/-! ## T1, T2: fixed suites -/

/-- T1. A fixed suite is sufficient iff it meets `E_u` for every unresolved pair `u`. -/
theorem sufficient_iff_hits (S : Suite k) :
    Sufficient inst S ↔ ∀ x y : Fin n, Unresolved inst x y → ∃ i ∈ S, i ∈ separators inst x y := by
  constructor
  · intro hS x y ⟨hp, hq⟩
    cases hb : S.all (fun i => decide (inst.meas i x = inst.meas i y)) with
    | true =>
      have hall : ∀ i ∈ S, inst.meas i x = inst.meas i y := by
        intro i hi; exact of_decide_eq_true (List.all_eq_true.mp hb i hi)
      exact absurd (hS x y hp hall) hq
    | false =>
      obtain ⟨i, hi, hfi⟩ := exists_of_all_false hb
      refine ⟨i, hi, ?_⟩
      simp only [separators, List.mem_filter, decide_eq_true_eq]
      exact ⟨mem_shelf i, of_decide_eq_false hfi⟩
  · intro h x y hp hall
    cases hq : decide (inst.question x = inst.question y) with
    | true => exact of_decide_eq_true hq
    | false =>
      obtain ⟨i, hi, hsep⟩ := h x y ⟨hp, of_decide_eq_false hq⟩
      simp only [separators, List.mem_filter, decide_eq_true_eq] at hsep
      exact absurd (hall i hi) hsep.2

theorem sufficientB_iff (S : Suite k) : sufficientB inst S = true ↔ Sufficient inst S := by
  simp only [sufficientB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq, Sufficient]
  constructor
  · intro h x y hp hall
    rcases h x (mem_states x) y (mem_states y) with (hp' | hall') | hq
    · exact absurd hp hp'
    · obtain ⟨i, hi, hfi⟩ := exists_of_all_false hall'
      exact absurd (hall i hi) (of_decide_eq_false hfi)
    · exact hq
  · intro h x _ y _
    cases hq : decide (inst.question x = inst.question y) with
    | true => exact Or.inr (of_decide_eq_true hq)
    | false =>
      left
      cases hp : decide (inst.report x = inst.report y) with
      | false => exact Or.inl (of_decide_eq_false hp)
      | true =>
        right
        cases hall : S.all (fun i => decide (inst.meas i x = inst.meas i y)) with
        | false => rfl
        | true =>
          have hall' : ∀ i ∈ S, inst.meas i x = inst.meas i y := by
            intro i hi; exact of_decide_eq_true (List.all_eq_true.mp hall i hi)
          exact absurd (h x y (of_decide_eq_true hp) hall') (of_decide_eq_false hq)

/-- Sufficiency reads only the membership of a suite. -/
theorem sufficient_congr {S T : Suite k} (h : ∀ i, i ∈ S ↔ i ∈ T) :
    Sufficient inst S ↔ Sufficient inst T := by
  constructor
  · intro hS x y hp hall; exact hS x y hp (fun i hi => hall i ((h i).mp hi))
  · intro hT x y hp hall; exact hT x y hp (fun i hi => hall i ((h i).mpr hi))

theorem mem_members {S : Suite k} {i : Fin k} : i ∈ members S ↔ i ∈ S := by
  simp only [members, List.mem_filter, suiteHas_iff]
  exact ⟨fun h => h.2, fun h => ⟨mem_shelf i, h⟩⟩

theorem members_members (S : Suite k) : members (members S) = members S := by
  apply List.filter_congr
  intro i _
  exact Bool.eq_iff_iff.mpr
    ((suiteHas_iff _ _).trans (mem_members.trans (suiteHas_iff _ _).symm))

theorem cost_members (S : Suite k) : cost inst (members S) = cost inst S := by
  simp only [cost, members_members]

theorem filter_mem_subsets {α : Type} (l : List α) (f : α → Bool) : l.filter f ∈ subsets l := by
  induction l with
  | nil => exact List.mem_singleton.mpr rfl
  | cons a l ih =>
    simp only [subsets, List.mem_append, List.mem_map]
    cases hf : f a with
    | false => left; simp only [List.filter_cons, hf]; exact ih
    | true => right; exact ⟨l.filter f, ih, by simp only [List.filter_cons, hf]; rfl⟩

theorem members_mem_subsets (S : Suite k) : members S ∈ subsets (shelf k) :=
  filter_mem_subsets _ _

/-- T2. The fixed problem is infeasible iff some unresolved pair has empty `E_u`. -/
theorem fixed_infeasible_iff :
    (¬ ∃ S : Suite k, Sufficient inst S) ↔ ∃ x y : Fin n, BadPair inst x y := by
  constructor
  · intro h
    cases hb : sufficientB inst (shelf k) with
    | true => exact absurd ⟨_, (sufficientB_iff inst _).mp hb⟩ h
    | false =>
      obtain ⟨x, _, hx⟩ := exists_of_all_false hb
      obtain ⟨y, _, hy⟩ := exists_of_all_false hx
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true,
        decide_eq_true_eq, decide_eq_false_iff_not] at hy
      obtain ⟨⟨hp, hall⟩, hq⟩ := hy
      refine ⟨x, y, ⟨hp, hq⟩, fun i => ?_⟩
      exact of_decide_eq_true (List.all_eq_true.mp hall i (mem_shelf i))
  · intro ⟨x, y, ⟨hp, hq⟩, hall⟩ ⟨S, hS⟩
    exact hq (hS x y hp (fun i _ => hall i))

/-- The empty-`E_u` reading of T2: `BadPair` says exactly that `E_u` is empty. -/
theorem badPair_iff_separators_nil (x y : Fin n) :
    BadPair inst x y ↔ Unresolved inst x y ∧ separators inst x y = [] := by
  unfold BadPair
  constructor
  · intro ⟨hu, hall⟩
    refine ⟨hu, ?_⟩
    cases hs : separators inst x y with
    | nil => rfl
    | cons i _ =>
      have hi : i ∈ separators inst x y := by rw [hs]; exact List.mem_cons_self
      simp only [separators, List.mem_filter, decide_eq_true_eq] at hi
      exact absurd (hall i) hi.2
  · intro ⟨hu, hnil⟩
    refine ⟨hu, fun i => ?_⟩
    cases hd : decide (inst.meas i x = inst.meas i y) with
    | true => exact of_decide_eq_true hd
    | false =>
      have hi : i ∈ separators inst x y := by
        simp only [separators, List.mem_filter, decide_eq_true_eq]
        exact ⟨mem_shelf i, of_decide_eq_false hd⟩
      rw [hnil] at hi
      exact absurd hi List.not_mem_nil

/-! ## The fixed optimum -/

theorem fixedRow_suff {S : Suite k} {v : Nat} (h : fixedRow inst S = .fin v) :
    Sufficient inst S ∧ cost inst S = v := by
  unfold fixedRow at h
  cases hb : sufficientB inst S with
  | false => rw [hb] at h; cases h
  | true => rw [hb] at h; cases h; exact ⟨(sufficientB_iff inst S).mp hb, rfl⟩

/-- The fixed optimum is attained by a sufficient suite. -/
theorem fixedOpt_attained {v : Nat} (h : fixedOpt inst = .fin v) :
    ∃ S : Suite k, Sufficient inst S ∧ cost inst S = v := by
  have hm := minList_attained h
  obtain ⟨S, _, hS⟩ := List.mem_map.mp hm
  exact ⟨S, fixedRow_suff inst hS⟩

/-- The fixed optimum is a lower bound on every sufficient suite. -/
theorem fixedOpt_le {S : Suite k} (hS : Sufficient inst S) : fixedOpt inst ≤ .fin (cost inst S) := by
  have hS' : Sufficient inst (members S) := (sufficient_congr inst fun _ => mem_members).mpr hS
  have hrow : fixedRow inst (members S) = .fin (cost inst S) := by
    unfold fixedRow
    rw [(sufficientB_iff inst _).mpr hS', cost_members]; rfl
  have := minList_le (l := (subsets (shelf k)).map (fixedRow inst))
    (List.mem_map.mpr ⟨_, members_mem_subsets S, hrow⟩)
  exact this

/-- The fixed optimum is `∞` exactly when no suite is sufficient. -/
theorem fixedOpt_eq_inf_iff : fixedOpt inst = .inf ↔ ¬ ∃ S : Suite k, Sufficient inst S := by
  constructor
  · intro h ⟨S, hS⟩
    have := fixedOpt_le inst hS
    rw [h] at this; exact this
  · intro h
    cases hf : fixedOpt inst with
    | inf => rfl
    | fin v =>
      obtain ⟨S, hS, _⟩ := fixedOpt_attained inst hf
      exact absurd ⟨S, hS⟩ h

/-- Fixed table correctness: the computed value is the exact weighted hitting-set optimum. -/
theorem fixedOpt_spec (v : Nat) :
    fixedOpt inst = .fin v ↔
      (∃ S : Suite k, Sufficient inst S ∧ cost inst S = v) ∧
      ∀ S : Suite k, Sufficient inst S → v ≤ cost inst S := by
  constructor
  · intro h
    refine ⟨fixedOpt_attained inst h, fun S hS => ?_⟩
    have := fixedOpt_le inst hS
    rw [h] at this; exact this
  · intro ⟨⟨S, hS, hc⟩, hmin⟩
    cases hf : fixedOpt inst with
    | inf => exact absurd ⟨S, hS⟩ ((fixedOpt_eq_inf_iff inst).mp hf)
    | fin w =>
      obtain ⟨T, hT, hTc⟩ := fixedOpt_attained inst hf
      have h1 : w ≤ v := by
        have := fixedOpt_le inst hS; rw [hf, hc] at this; exact this
      have h2 : v ≤ w := hTc ▸ hmin T hT
      rw [Nat.le_antisymm h1 h2]

end Basic


/-! ## T3: the Bellman recursion is well defined -/

section Bellman

variable {n k : Nat} {P A M : Type} [DecidableEq P] [DecidableEq A] [DecidableEq M]
variable (inst : Instance n k P A M)

/-- Options agree when the value functions agree on every branch of a splitting measurement. -/
theorem option_congr {V₁ V₂ : List (Fin n) → Cost} {C : List (Fin n)} (i : Fin k)
    (h : splits inst i C = true → ∀ x ∈ C,
      V₁ (branch inst i C (inst.meas i x)) = V₂ (branch inst i C (inst.meas i x))) :
    option inst V₁ C i = option inst V₂ C i := by
  unfold option
  cases hs : splits inst i C with
  | false => rfl
  | true =>
    simp only [ite_true]
    rw [List.map_congr_left (h hs)]

/-- Fuel independence: once the fuel reaches `|C|`, the recursion has its final value. -/
theorem Vf_stable : ∀ (f g : Nat) (C : List (Fin n)), C.length ≤ f → C.length ≤ g →
    Vf inst f C = Vf inst g C := by
  intro f
  induction f with
  | zero =>
    intro g C hf _
    have : C = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hf)
    subst this
    cases g <;> rfl
  | succ f ih =>
    intro g C hf hg
    cases g with
    | zero =>
      have : C = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hg)
      subst this; rfl
    | succ g =>
      simp only [Vf]
      cases hq : qconst inst C with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        congr 1
        apply List.map_congr_left
        intro i _
        apply option_congr
        intro hs x _
        have hl := branch_shorter inst hs x
        exact ih g _ (by omega) (by omega)

/-- T3. `V` satisfies the Bellman equation of section 14.6 on every list of states. -/
theorem V_bellman (C : List (Fin n)) :
    V inst C = if qconst inst C then .fin 0 else minList ((shelf k).map (option inst (V inst) C)) := by
  unfold V
  cases hl : C.length with
  | zero =>
    have : C = [] := List.eq_nil_of_length_eq_zero hl
    subst this; rfl
  | succ l =>
    simp only [Vf]
    cases hq : qconst inst C with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      congr 1
      apply List.map_congr_left
      intro i _
      apply option_congr
      intro hs x _
      have hb := branch_shorter inst hs x
      exact Vf_stable inst _ _ _ (by omega) (Nat.le_refl _)

/-- T3 (uniqueness). Any function satisfying the Bellman equation is `V`. -/
theorem bellman_unique (W : List (Fin n) → Cost)
    (hW : ∀ C, W C = if qconst inst C then .fin 0 else minList ((shelf k).map (option inst W C))) :
    ∀ C, W C = V inst C := by
  have key : ∀ N (C : List (Fin n)), C.length ≤ N → W C = V inst C := by
    intro N
    induction N with
    | zero =>
      intro C hC
      have : C = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hC)
      subst this
      rw [hW, V_bellman]; rfl
    | succ N ih =>
      intro C hC
      rw [hW, V_bellman]
      cases hq : qconst inst C with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        congr 1
        apply List.map_congr_left
        intro i _
        apply option_congr
        intro hs x _
        have hb := branch_shorter inst hs x
        exact ih _ (by omega)
  exact fun C => key _ C (Nat.le_refl _)

theorem V_of_qconst {C : List (Fin n)} (h : qconst inst C = true) : V inst C = .fin 0 := by
  rw [V_bellman, h]; rfl

theorem V_of_not_qconst {C : List (Fin n)} (h : qconst inst C = false) :
    V inst C = minList ((shelf k).map (option inst (V inst) C)) := by
  rw [V_bellman, h]; rfl

end Bellman

/-! ## T4: the Bellman lower bound -/

section Lower

variable {n k : Nat} {P A M : Type} [DecidableEq P] [DecidableEq A] [DecidableEq M]
variable (inst : Instance n k P A M)

theorem natMax_map_add_ge {α : Type} {l : List α} (hne : l ≠ []) (c : Nat) (g : α → Nat) :
    c + natMax (l.map g) ≤ natMax (l.map fun x => c + g x) := by
  have hm := natMax_mem (l := l.map g) (by intro e; exact hne (List.map_eq_nil_iff.mp e))
  obtain ⟨x, hx, hgx⟩ := List.mem_map.mp hm
  rw [← hgx]
  exact le_natMax (List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem wc_ask (i : Fin k) (f : M → Tree k M) (C : List (Fin n)) :
    wc inst (.ask i f) C = natMax (C.map fun x => inst.price i + pathCost inst (f (inst.meas i x)) x) := rfl

/-- Along the branch of `x`, the subtree on outcome `m_i x` is the one every member follows. -/
theorem wc_branch_le (i : Fin k) (f : M → Tree k M) (C : List (Fin n)) (x : Fin n) :
    wc inst (f (inst.meas i x)) (branch inst i C (inst.meas i x)) ≤
      natMax (C.map fun y => pathCost inst (f (inst.meas i y)) y) := by
  apply natMax_le_iff.mpr
  intro a ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
  obtain ⟨hyC, hyi⟩ := (mem_branch inst).mp hy
  rw [← hyi]
  exact le_natMax (List.mem_map.mpr ⟨y, hyC, rfl⟩)

/-- T4. For every tree correct on `C`, `V(C)` is at most its worst-case price.
In particular a correct tree makes `V(C)` finite. Prices may be zero here. -/
theorem V_le_wc : ∀ (t : Tree k M) (C : List (Fin n)), Correct inst t C →
    V inst C ≤ .fin (wc inst t C) := by
  intro t
  induction t with
  | leaf =>
    intro C hC
    rw [V_of_qconst inst ((qconst_iff inst C).mpr hC)]
    exact Nat.zero_le _
  | ask i f ih =>
    intro C hC
    cases hq : qconst inst C with
    | true => rw [V_of_qconst inst hq]; exact Nat.zero_le _
    | false =>
      have hne := not_qconst_ne_nil inst hq
      rw [V_of_not_qconst inst hq]
      cases hs : splits inst i C with
      | true =>
        -- Bound the minimum by the option of `i`.
        have h1 : minList ((shelf k).map (option inst (V inst) C)) ≤ option inst (V inst) C i :=
          minList_le (List.mem_map.mpr ⟨i, mem_shelf i, rfl⟩)
        apply Cost.le_trans h1
        let B := natMax (C.map fun y => pathCost inst (f (inst.meas i y)) y)
        have h2 : maxList (C.map fun x => V inst (branch inst i C (inst.meas i x))) ≤ .fin B := by
          apply maxList_le_iff.mpr
          intro c hc
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
          exact Cost.le_trans (ih (inst.meas i x) _ (hC x hx)) (wc_branch_le inst i f C x)
        have h3 : inst.price i + B ≤ wc inst (.ask i f) C := by
          rw [wc_ask]; exact natMax_map_add_ge hne _ _
        unfold option
        rw [hs]
        simp only [ite_true]
        cases hm : maxList (C.map fun x => V inst (branch inst i C (inst.meas i x))) with
        | inf => rw [hm] at h2; exact absurd h2 id
        | fin w =>
          rw [hm] at h2
          show inst.price i + w ≤ wc inst (.ask i f) C
          have h2' : w ≤ B := h2
          omega
      | false =>
        -- A non-splitting measurement leaves `C` unchanged.
        obtain ⟨x0, hx0⟩ : ∃ x0, x0 ∈ C := by
          cases C with
          | nil => exact absurd rfl hne
          | cons a _ => exact ⟨a, List.mem_cons_self⟩
        have hb := branch_eq_self inst hs hx0
        have hcor : Correct inst (f (inst.meas i x0)) C := hb ▸ hC x0 hx0
        have hV := ih (inst.meas i x0) C hcor
        rw [← V_of_not_qconst inst hq]
        apply Cost.le_trans hV
        show wc inst (f (inst.meas i x0)) C ≤ wc inst (.ask i f) C
        apply natMax_le_iff.mpr
        intro a ha
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
        have hyx : inst.meas i y = inst.meas i x0 := by
          have := (mem_branch inst).mp (hb.symm ▸ hy : y ∈ branch inst i C (inst.meas i x0))
          exact this.2
        have : pathCost inst (f (inst.meas i x0)) y ≤ inst.price i + pathCost inst (f (inst.meas i y)) y := by
          rw [hyx]; omega
        exact Nat.le_trans this (le_natMax (List.mem_map.mpr ⟨y, hy, rfl⟩))

/-- A correct tree cannot separate two states that every measurement confuses. -/
theorem correct_confuses : ∀ (t : Tree k M) (C : List (Fin n)), Correct inst t C →
    ∀ x ∈ C, ∀ y ∈ C, (∀ i, inst.meas i x = inst.meas i y) → inst.question x = inst.question y := by
  intro t
  induction t with
  | leaf => intro C hC x hx y hy _; exact hC x hx y hy
  | ask i f ih =>
    intro C hC x hx y hy hall
    apply ih (inst.meas i x) _ (hC x hx) x ((mem_branch inst).mpr ⟨hx, rfl⟩) y
      ((mem_branch inst).mpr ⟨hy, (hall i).symm⟩) hall

end Lower


/-! ## T5: the optimal strategy, returned as data -/

section Upper

variable {n k : Nat} {P A M : Type} [DecidableEq P] [DecidableEq A] [DecidableEq M]
variable (inst : Instance n k P A M)

/-- The chosen measurement at a nonterminal, feasible `C`: the first instrument, in shelf
order, whose Bellman option equals `V(C)`. Resolved and infeasible rows have no action.
This is the tie-break of the Rust reference (least index). -/
def pick (C : List (Fin n)) : Option (Fin k) :=
  if qconst inst C then none else
    if V inst C = .inf then none else
      (shelf k).find? fun i => decide (option inst (V inst) C i = V inst C)

/-- The strategy built by choosing a minimizing measurement at every node. -/
def optTree : Nat → List (Fin n) → Tree k M
  | 0, _ => .leaf
  | f + 1, C =>
    if qconst inst C then .leaf else
      match pick inst C with
      | none => .leaf
      | some i => .ask i fun a => optTree f (branch inst i C a)

/-- The optimal strategy on `C`, as data. -/
def optimalTree (C : List (Fin n)) : Tree k M := optTree inst C.length C

theorem wc_leaf (C : List (Fin n)) : wc inst (Tree.leaf : Tree k M) C = 0 := by
  apply Nat.le_zero.mp
  apply natMax_le_iff.mpr
  intro a ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  exact Nat.le_refl _

theorem optTree_spec : ∀ (f : Nat) (C : List (Fin n)) (v : Nat), C.length ≤ f →
    V inst C = .fin v → Correct inst (optTree inst f C) C ∧ wc inst (optTree inst f C) C = v := by
  intro f
  induction f with
  | zero =>
    intro C v hC hV
    have : C = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hC)
    subst this
    have : v = 0 := by cases hV; rfl
    subst this
    exact ⟨fun x hx => absurd hx List.not_mem_nil, rfl⟩
  | succ f ih =>
    intro C v hC hV
    cases hq : qconst inst C with
    | true =>
      rw [V_of_qconst inst hq] at hV
      cases hV
      simp only [optTree, hq, ite_true]
      exact ⟨(qconst_iff inst C).mp hq, wc_leaf inst C⟩
    | false =>
      have hne := not_qconst_ne_nil inst hq
      have hV' := hV
      rw [V_of_not_qconst inst hq] at hV'
      obtain ⟨i0, _, hi0⟩ := List.mem_map.mp (minList_attained hV')
      cases hp : pick inst C with
      | none =>
        have hp' : (shelf k).find? (fun i => decide (option inst (V inst) C i = V inst C)) = none := by
          simpa [pick, hq, hV] using hp
        have := List.find?_eq_none.mp hp' i0 (mem_shelf i0)
        exact absurd (decide_eq_true (hi0.trans hV.symm)) this
      | some j =>
        have hp' : (shelf k).find? (fun i => decide (option inst (V inst) C i = V inst C)) = some j := by
          simpa [pick, hq, hV] using hp
        have h1 := List.find?_some hp'
        have h2 : option inst (V inst) C j = V inst C := of_decide_eq_true h1
        have hj : option inst (V inst) C j = .fin v := h2.trans hV
        simp only [optTree, hq, Bool.false_eq_true, ite_false, hp]
        -- Unpack the option of `j`.
        unfold option at hj
        cases hs : splits inst j C with
        | false => rw [hs] at hj; cases hj
        | true =>
          rw [hs] at hj
          simp only [ite_true] at hj
          cases hm : maxList (C.map fun x => V inst (branch inst j C (inst.meas j x))) with
          | inf => rw [hm] at hj; cases hj
          | fin w =>
            rw [hm] at hj
            have hv : v = inst.price j + w := by cases hj; rfl
            subst hv
            -- Each branch has a finite value at most `w` and an optimal subtree.
            have hbr : ∀ x ∈ C, ∃ wx, wx ≤ w ∧
                Correct inst (optTree inst f (branch inst j C (inst.meas j x)))
                  (branch inst j C (inst.meas j x)) ∧
                wc inst (optTree inst f (branch inst j C (inst.meas j x)))
                  (branch inst j C (inst.meas j x)) = wx ∧
                V inst (branch inst j C (inst.meas j x)) = .fin wx := by
              intro x hx
              have hle : V inst (branch inst j C (inst.meas j x)) ≤ .fin w :=
                hm ▸ le_maxList (List.mem_map.mpr ⟨x, hx, rfl⟩)
              cases hvx : V inst (branch inst j C (inst.meas j x)) with
              | inf => rw [hvx] at hle; exact absurd hle id
              | fin wx =>
                rw [hvx] at hle
                have hl := branch_shorter inst hs x
                obtain ⟨hc, hw⟩ := ih _ wx (by omega) hvx
                exact ⟨wx, hle, hc, hw, rfl⟩
            refine ⟨fun x hx => ?_, ?_⟩
            · obtain ⟨_, _, hc, _, _⟩ := hbr x hx; exact hc
            · rw [wc_ask]
              apply Nat.le_antisymm
              · apply natMax_le_iff.mpr
                intro a ha
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
                obtain ⟨wy, hwy, _, hwc, _⟩ := hbr y hy
                have : pathCost inst (optTree inst f (branch inst j C (inst.meas j y))) y ≤ wy := by
                  rw [← hwc]
                  exact le_natMax (List.mem_map.mpr ⟨y, (mem_branch inst).mpr ⟨hy, rfl⟩, rfl⟩)
                omega
              · have hmne : C.map (fun x => V inst (branch inst j C (inst.meas j x))) ≠ [] := by
                  intro e; exact hne (List.map_eq_nil_iff.mp e)
                obtain ⟨x, hx, hxw⟩ := List.mem_map.mp (maxList_attained hmne hm)
                obtain ⟨wx, _, _, hwc, hvx⟩ := hbr x hx
                have hwx : wx = w := by rw [hxw] at hvx; cases hvx; rfl
                subst hwx
                have hbne : branch inst j C (inst.meas j x) ≠ [] := by
                  intro e
                  have : x ∈ branch inst j C (inst.meas j x) := (mem_branch inst).mpr ⟨hx, rfl⟩
                  rw [e] at this; exact List.not_mem_nil this
                have hmem := natMax_mem (l := (branch inst j C (inst.meas j x)).map
                  (pathCost inst (optTree inst f (branch inst j C (inst.meas j x)))))
                  (by intro e; exact hbne (List.map_eq_nil_iff.mp e))
                obtain ⟨z, hz, hzw⟩ := List.mem_map.mp hmem
                obtain ⟨hzC, hzx⟩ := (mem_branch inst).mp hz
                have hpz : pathCost inst (optTree inst f (branch inst j C (inst.meas j z))) z = wx := by
                  rw [hzx, hzw]; exact hwc
                have := le_natMax (List.mem_map.mpr ⟨z, hzC, rfl⟩ :
                  inst.price j + pathCost inst (optTree inst f (branch inst j C (inst.meas j z))) z ∈
                    C.map fun y => inst.price j + pathCost inst (optTree inst f (branch inst j C (inst.meas j y))) y)
                omega

/-- T5. When `V(C)` is finite, the strategy built from minimizing measurements is correct on
`C` and its worst-case price is exactly `V(C)`. -/
theorem optimalTree_spec {C : List (Fin n)} {v : Nat} (h : V inst C = .fin v) :
    Correct inst (optimalTree inst C) C ∧ wc inst (optimalTree inst C) C = v :=
  optTree_spec inst _ C v (Nat.le_refl _) h

/-- T4 and T5 together: a finite `V(C)` is the minimum worst-case price over correct trees. -/
theorem V_eq_fin_iff (C : List (Fin n)) (v : Nat) :
    V inst C = .fin v ↔
      (∃ t : Tree k M, Correct inst t C ∧ wc inst t C = v) ∧
      ∀ t : Tree k M, Correct inst t C → v ≤ wc inst t C := by
  constructor
  · intro h
    refine ⟨⟨_, optimalTree_spec inst h⟩, fun t ht => ?_⟩
    have := V_le_wc inst t C ht
    rw [h] at this; exact this
  · intro ⟨⟨t, ht, htw⟩, hmin⟩
    cases hV : V inst C with
    | inf =>
      have := V_le_wc inst t C ht
      rw [hV] at this; exact absurd this id
    | fin u =>
      obtain ⟨h1, h2⟩ := optimalTree_spec inst hV
      have hu : u ≤ v := by have := V_le_wc inst t C ht; rw [hV, htw] at this; exact this
      have hv : v ≤ u := h2 ▸ hmin _ h1
      rw [Nat.le_antisymm hu hv]

/-- `V(C) = ∞` exactly when no tree is correct on `C`. -/
theorem V_eq_inf_iff (C : List (Fin n)) : V inst C = .inf ↔ ¬ ∃ t : Tree k M, Correct inst t C := by
  constructor
  · intro h ⟨t, ht⟩
    have := V_le_wc inst t C ht
    rw [h] at this; exact this
  · intro h
    cases hV : V inst C with
    | inf => rfl
    | fin v => exact absurd ⟨_, (optimalTree_spec inst hV).1⟩ h

end Upper


/-! ## T6: the initial adaptive price -/

section Initial

variable {n k : Nat} {P A M : Type} [DecidableEq P] [DecidableEq A] [DecidableEq M]
variable (inst : Instance n k P A M)

theorem mem_fiber {x y : Fin n} : y ∈ fiber inst x ↔ inst.report y = inst.report x := by
  simp only [fiber, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_states y, h⟩⟩

/-- T6 (empty carrier). With no states the initial price is zero. -/
theorem adaptiveOpt_empty (inst : Instance 0 k P A M) : adaptiveOpt inst = .fin 0 := rfl

/-- T6 (lower bound). Every correct report-first strategy pays at least the initial price. -/
theorem adaptiveOpt_le (σ : P → Tree k M) (hσ : ReportFirstCorrect inst σ) :
    adaptiveOpt inst ≤ .fin (strategyCost inst σ) := by
  apply maxList_le_iff.mpr
  intro c hc
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
  apply Cost.le_trans (V_le_wc inst _ _ (hσ x))
  show wc inst (σ (inst.report x)) (fiber inst x) ≤ strategyCost inst σ
  apply natMax_le_iff.mpr
  intro a ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
  rw [← (mem_fiber inst).mp hy]
  exact le_natMax (List.mem_map.mpr ⟨y, mem_states y, rfl⟩)

/-- The report-first strategy that runs the optimal tree of each report fiber. -/
def optimalStrategy (z : P) : Tree k M :=
  optimalTree inst ((states n).filter fun y => decide (inst.report y = z))

/-- T6 (attainment). A finite initial price is paid exactly by `optimalStrategy`. -/
theorem optimalStrategy_spec {v : Nat} (h : adaptiveOpt inst = .fin v) :
    ReportFirstCorrect inst (optimalStrategy inst) ∧ strategyCost inst (optimalStrategy inst) = v := by
  have hfin : ∀ x, ∃ wx, wx ≤ v ∧ V inst (fiber inst x) = .fin wx := by
    intro x
    have hle : V inst (fiber inst x) ≤ .fin v :=
      h ▸ le_maxList (List.mem_map.mpr ⟨x, mem_states x, rfl⟩)
    cases hv : V inst (fiber inst x) with
    | inf => rw [hv] at hle; exact absurd hle id
    | fin wx => rw [hv] at hle; exact ⟨wx, hle, rfl⟩
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨wx, _, hv⟩ := hfin x
    exact (optimalTree_spec inst hv).1
  · apply Nat.le_antisymm
    · apply natMax_le_iff.mpr
      intro a ha
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨wx, hwx, hv⟩ := hfin x
      have hw := (optimalTree_spec inst hv).2
      have : pathCost inst (optimalStrategy inst (inst.report x)) x ≤ wx := by
        rw [← hw]
        exact le_natMax (List.mem_map.mpr ⟨x, (mem_fiber inst).mpr rfl, rfl⟩)
      omega
    · cases hs : states n with
      | nil =>
        have : adaptiveOpt inst = .fin 0 := by unfold adaptiveOpt; rw [hs]; rfl
        rw [this] at h; cases h; exact Nat.zero_le _
      | cons s rest =>
        have hne : (states n).map (fun x => V inst (fiber inst x)) ≠ [] := by
          rw [hs]; exact List.cons_ne_nil _ _
        obtain ⟨x, _, hxv⟩ := List.mem_map.mp (maxList_attained hne h)
        have hw := (optimalTree_spec inst hxv).2
        have hfne : fiber inst x ≠ [] := by
          intro e
          have : x ∈ fiber inst x := (mem_fiber inst).mpr rfl
          rw [e] at this; exact List.not_mem_nil this
        obtain ⟨z, hz, hzv⟩ := List.mem_map.mp (natMax_mem (l := (fiber inst x).map
          (pathCost inst (optimalTree inst (fiber inst x))))
          (by intro e; exact hfne (List.map_eq_nil_iff.mp e)))
        have hpz : pathCost inst (optimalStrategy inst (inst.report z)) z = v := by
          have hzx := (mem_fiber inst).mp hz
          show pathCost inst (optimalTree inst (fiber inst z)) z = v
          have : fiber inst z = fiber inst x := by unfold fiber; rw [hzx]
          rw [this, hzv]; exact hw
        rw [← hpz]
        exact le_natMax (List.mem_map.mpr ⟨z, mem_states z, rfl⟩)

/-- T6. The initial price is the optimum over correct report-first strategies. -/
theorem adaptiveOpt_spec (v : Nat) :
    adaptiveOpt inst = .fin v ↔
      (∃ σ : P → Tree k M, ReportFirstCorrect inst σ ∧ strategyCost inst σ = v) ∧
      ∀ σ : P → Tree k M, ReportFirstCorrect inst σ → v ≤ strategyCost inst σ := by
  constructor
  · intro h
    refine ⟨⟨_, optimalStrategy_spec inst h⟩, fun σ hσ => ?_⟩
    have := adaptiveOpt_le inst σ hσ
    rw [h] at this; exact this
  · intro ⟨⟨σ, hσ, hc⟩, hmin⟩
    cases ha : adaptiveOpt inst with
    | inf => have := adaptiveOpt_le inst σ hσ; rw [ha] at this; exact absurd this id
    | fin u =>
      obtain ⟨h1, h2⟩ := optimalStrategy_spec inst ha
      have hu : u ≤ v := by have := adaptiveOpt_le inst σ hσ; rw [ha, hc] at this; exact this
      have hv : v ≤ u := h2 ▸ hmin _ h1
      rw [Nat.le_antisymm hu hv]

/-- Ask a list of instruments in order, ignoring outcomes. -/
def seqTree : List (Fin k) → Tree k M
  | [] => .leaf
  | i :: l => .ask i fun _ => seqTree l

theorem pathCost_seqTree (l : List (Fin k)) (x : Fin n) :
    pathCost inst (seqTree l : Tree k M) x = sumPrice inst l := by
  induction l with
  | nil => rfl
  | cons i l ih => show inst.price i + _ = inst.price i + _; rw [ih]; rfl

theorem correct_seqTree : ∀ (l : List (Fin k)) (C : List (Fin n)),
    (∀ y ∈ C, ∀ z ∈ C, (∀ i ∈ l, inst.meas i y = inst.meas i z) → inst.question y = inst.question z) →
    Correct inst (seqTree l : Tree k M) C := by
  intro l
  induction l with
  | nil => intro C h y hy z hz; exact h y hy z hz (fun i hi => absurd hi List.not_mem_nil)
  | cons i l ih =>
    intro C h x _
    apply ih
    intro y hy z hz hl
    obtain ⟨hyC, hyx⟩ := (mem_branch inst).mp hy
    obtain ⟨hzC, hzx⟩ := (mem_branch inst).mp hz
    apply h y hyC z hzC
    intro j hj
    cases List.mem_cons.mp hj with
    | inl e => subst e; exact hyx.trans hzx.symm
    | inr hm => exact hl j hm

/-- T6. The initial adaptive price is at most the fixed optimum (in `Nat ∪ {∞}`). -/
theorem adaptiveOpt_le_fixedOpt : adaptiveOpt inst ≤ fixedOpt inst := by
  cases hf : fixedOpt inst with
  | inf => exact Cost.le_inf _
  | fin v =>
    obtain ⟨S, hS, hc⟩ := fixedOpt_attained inst hf
    have hσ : ReportFirstCorrect inst (fun _ => (seqTree (members S) : Tree k M)) := by
      intro x
      apply correct_seqTree
      intro y hy z hz hall
      apply hS y z (((mem_fiber inst).mp hy).trans ((mem_fiber inst).mp hz).symm)
      intro i hi; exact hall i (mem_members.mpr hi)
    apply Cost.le_trans (adaptiveOpt_le inst _ hσ)
    show strategyCost inst (fun _ => (seqTree (members S) : Tree k M)) ≤ v
    apply natMax_le_iff.mpr
    intro a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    rw [pathCost_seqTree]
    exact Nat.le_of_eq hc

/-! ## T7: feasibility -/

/-- T7. Adaptive and fixed feasibility coincide, and both fail exactly at a pair with the same
free report, different answers and equal outcomes under every measurement. -/
theorem feasibility_iff :
    (adaptiveOpt inst ≠ .inf ↔ ∃ S : Suite k, Sufficient inst S) ∧
    ((∃ S : Suite k, Sufficient inst S) ↔ ¬ ∃ x y : Fin n, BadPair inst x y) := by
  have h2 : (∃ S : Suite k, Sufficient inst S) ↔ ¬ ∃ x y : Fin n, BadPair inst x y := by
    constructor
    · intro hS hb; exact (fixed_infeasible_iff inst).mpr hb hS
    · intro hb
      cases hf : sufficientB inst (shelf k) with
      | true => exact ⟨_, (sufficientB_iff inst _).mp hf⟩
      | false =>
        apply absurd _ hb
        apply (fixed_infeasible_iff inst).mp
        intro ⟨S, hS⟩
        have hS' : Sufficient inst (shelf k) := fun x y hp hall =>
          hS x y hp (fun i _ => hall i (mem_shelf i))
        rw [(sufficientB_iff inst _).mpr hS'] at hf; cases hf
  refine ⟨⟨fun ha => ?_, fun ⟨S, hS⟩ => ?_⟩, h2⟩
  · apply h2.mpr
    intro ⟨x, y, ⟨hp, hq⟩, hall⟩
    have hvx := maxList_ne_inf ha _ (List.mem_map.mpr ⟨x, mem_states x, rfl⟩)
    cases hv : V inst (fiber inst x) with
    | inf => exact hvx hv
    | fin w =>
      have hc := (optimalTree_spec inst hv).1
      exact hq (correct_confuses inst _ _ hc x ((mem_fiber inst).mpr rfl) y
        ((mem_fiber inst).mpr hp.symm) hall)
  · intro e
    have := adaptiveOpt_le_fixedOpt inst
    rw [e] at this
    exact (fixedOpt_eq_inf_iff inst).mp (Cost.inf_le this) ⟨S, hS⟩

/-- T7, strategy form: some report-first strategy is correct iff there is no bad pair. -/
theorem strategy_exists_iff :
    (∃ σ : P → Tree k M, ReportFirstCorrect inst σ) ↔ ¬ ∃ x y : Fin n, BadPair inst x y := by
  constructor
  · intro ⟨σ, hσ⟩ ⟨x, y, ⟨hp, hq⟩, hall⟩
    have hy : y ∈ fiber inst x := (mem_fiber inst).mpr hp.symm
    exact hq (correct_confuses inst _ _ (hσ x) x ((mem_fiber inst).mpr rfl) y hy hall)
  · intro hb
    have hfeas := (feasibility_iff inst).1.mpr ((feasibility_iff inst).2.mpr hb)
    cases ha : adaptiveOpt inst with
    | inf => exact absurd ha hfeas
    | fin v => exact ⟨_, (optimalStrategy_spec inst ha).1⟩

end Initial


/-! ## T0: common-denominator scaling -/

section Scaling

variable {n k : Nat} {P A M : Type} [DecidableEq P] [DecidableEq A] [DecidableEq M]

/-- Multiply every price numerator and the denominator by `c`. The rational prices
`price i / den` are unchanged when `c > 0`. -/
def scaleBy (c : Nat) (inst : Instance n k P A M) : Instance n k P A M :=
  { inst with price := fun i => c * inst.price i, den := c * inst.den }

variable (inst : Instance n k P A M) (c : Nat)

theorem Cost.scale_addNat (p : Nat) (x : Cost) :
    Cost.addNat (c * p) (x.scale c) = (Cost.addNat p x).scale c := by
  cases x
  · show Cost.fin (c * p + c * _) = Cost.fin (c * (p + _)); rw [Nat.mul_add]
  · rfl

theorem maxList_scale (l : List Cost) : maxList (l.map (Cost.scale c)) = (maxList l).scale c := by
  induction l with
  | nil => show Cost.fin 0 = Cost.fin (c * 0); rw [Nat.mul_zero]
  | cons x l ih =>
    show Cost.max (x.scale c) (maxList (l.map (Cost.scale c))) = (Cost.max x (maxList l)).scale c
    rw [ih]
    cases x <;> cases maxList l <;> try rfl
    show Cost.fin (Max.max (c * _) (c * _)) = Cost.fin (c * Max.max _ _)
    rw [Nat.mul_max_mul_left]

theorem minList_scale (l : List Cost) : minList (l.map (Cost.scale c)) = (minList l).scale c := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show Cost.min (x.scale c) (minList (l.map (Cost.scale c))) = (Cost.min x (minList l)).scale c
    rw [ih]
    cases x <;> cases minList l <;> try rfl
    show Cost.fin (Min.min (c * _) (c * _)) = Cost.fin (c * Min.min _ _)
    rw [Nat.mul_min_mul_left]

theorem sumPrice_scale (l : List (Fin k)) : sumPrice (scaleBy c inst) l = c * sumPrice inst l := by
  induction l with
  | nil => show 0 = c * 0; rw [Nat.mul_zero]
  | cons i l ih =>
    show c * inst.price i + sumPrice (scaleBy c inst) l = c * (inst.price i + sumPrice inst l)
    rw [ih, Nat.mul_add]

/-- T0. Suite costs scale by `c`. Sufficiency does not read prices. -/
theorem cost_scale (S : Suite k) : cost (scaleBy c inst) S = c * cost inst S :=
  sumPrice_scale inst c _

theorem sufficient_scale (S : Suite k) : Sufficient (scaleBy c inst) S ↔ Sufficient inst S := Iff.rfl

theorem fixedOpt_scale : fixedOpt (scaleBy c inst) = (fixedOpt inst).scale c := by
  unfold fixedOpt
  rw [← minList_scale, List.map_map]
  congr 1
  apply List.map_congr_left
  intro S _
  show fixedRow (scaleBy c inst) S = (fixedRow inst S).scale c
  unfold fixedRow
  have : sufficientB (scaleBy c inst) S = sufficientB inst S := rfl
  rw [this, cost_scale]
  cases sufficientB inst S <;> rfl

theorem maxList_map_scale {α : Type} (l : List α) (g : α → Cost) :
    maxList (l.map fun x => (g x).scale c) = (maxList (l.map g)).scale c := by
  rw [← maxList_scale, List.map_map]; rfl

theorem option_scale (W : List (Fin n) → Cost) (C : List (Fin n)) (i : Fin k) :
    option (scaleBy c inst) (fun D => (W D).scale c) C i = (option inst W C i).scale c := by
  unfold option
  have hs : splits (scaleBy c inst) i C = splits inst i C := rfl
  rw [hs]
  cases splits inst i C with
  | false => rfl
  | true =>
    show Cost.addNat (c * inst.price i)
      (maxList (C.map fun x => (W (branch inst i C (inst.meas i x))).scale c)) = _
    rw [maxList_map_scale]
    exact Cost.scale_addNat c _ _

theorem Vf_scale : ∀ (f : Nat) (C : List (Fin n)),
    Vf (scaleBy c inst) f C = (Vf inst f C).scale c := by
  intro f
  induction f with
  | zero =>
    intro C
    have hq : qconst (scaleBy c inst) C = qconst inst C := rfl
    simp only [Vf, hq]
    cases qconst inst C <;> rfl
  | succ f ih =>
    intro C
    have hq : qconst (scaleBy c inst) C = qconst inst C := rfl
    simp only [Vf, hq]
    cases qconst inst C with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hfun : Vf (scaleBy c inst) f = fun D => (Vf inst f D).scale c := funext ih
      rw [hfun, ← minList_scale, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      exact option_scale inst c _ C i

/-- T0. `V` scales by `c`. -/
theorem V_scale (C : List (Fin n)) : V (scaleBy c inst) C = (V inst C).scale c :=
  Vf_scale inst c _ C

theorem pathCost_scale (t : Tree k M) (x : Fin n) :
    pathCost (scaleBy c inst) t x = c * pathCost inst t x := by
  induction t with
  | leaf => show 0 = c * 0; rw [Nat.mul_zero]
  | ask i f ih =>
    show c * inst.price i + pathCost (scaleBy c inst) (f (inst.meas i x)) x = _
    rw [ih]; show _ = c * (inst.price i + _); rw [Nat.mul_add]

theorem natMax_map_mul {α : Type} (l : List α) (g : α → Nat) :
    natMax (l.map fun x => c * g x) = c * natMax (l.map g) := by
  induction l with
  | nil => show 0 = c * 0; rw [Nat.mul_zero]
  | cons x l ih =>
    show Max.max (c * g x) (natMax (l.map fun x => c * g x)) = c * Max.max (g x) (natMax (l.map g))
    rw [ih, Nat.mul_max_mul_left]

theorem wc_scale (t : Tree k M) (C : List (Fin n)) : wc (scaleBy c inst) t C = c * wc inst t C := by
  show natMax (C.map fun x => pathCost (scaleBy c inst) t x) = _
  simp only [pathCost_scale]
  exact natMax_map_mul c C (pathCost inst t)

theorem correct_scale (t : Tree k M) (C : List (Fin n)) :
    Correct (scaleBy c inst) t C ↔ Correct inst t C := by
  induction t generalizing C with
  | leaf => exact Iff.rfl
  | ask i f ih =>
    show (∀ x ∈ C, Correct (scaleBy c inst) (f (inst.meas i x)) (branch inst i C (inst.meas i x))) ↔ _
    exact ⟨fun h x hx => (ih _ _).mp (h x hx), fun h x hx => (ih _ _).mpr (h x hx)⟩

theorem adaptiveOpt_scale : adaptiveOpt (scaleBy c inst) = (adaptiveOpt inst).scale c := by
  unfold adaptiveOpt
  rw [← maxList_scale, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  exact V_scale inst c _

theorem strategyCost_scale (σ : P → Tree k M) :
    strategyCost (scaleBy c inst) σ = c * strategyCost inst σ := by
  show natMax ((states n).map fun x => pathCost (scaleBy c inst) (σ (inst.report x)) x) = _
  simp only [pathCost_scale]
  exact natMax_map_mul c _ _

theorem Cost.scale_inj {c : Nat} (hc : 0 < c) {x y : Cost} (h : x.scale c = y.scale c) : x = y := by
  cases x with
  | fin a =>
    cases y with
    | fin b =>
      have : c * a = c * b := Cost.fin.inj h
      rw [Nat.eq_of_mul_eq_mul_left hc this]
    | inf => cases h
  | inf =>
    cases y with
    | fin b => cases h
    | inf => rfl

/-- A cheapest sufficient suite. -/
def OptimalSuite (S : Suite k) : Prop := Sufficient inst S ∧ fixedOpt inst = .fin (cost inst S)

/-- A cheapest correct report-first strategy. -/
def OptimalStrategy (σ : P → Tree k M) : Prop :=
  ReportFirstCorrect inst σ ∧ adaptiveOpt inst = .fin (strategyCost inst σ)

/-- T0 (argmins). For `c > 0`, scaling keeps exactly the same cheapest suites. -/
theorem optimalSuite_scale (hc : 0 < c) (S : Suite k) :
    OptimalSuite (scaleBy c inst) S ↔ OptimalSuite inst S := by
  unfold OptimalSuite
  rw [sufficient_scale, fixedOpt_scale, cost_scale]
  constructor
  · intro ⟨h1, h2⟩; exact ⟨h1, Cost.scale_inj hc h2⟩
  · intro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; rfl⟩

/-- T0 (ties). For `c > 0`, scaling keeps the order and the ties between suite costs. -/
theorem cost_le_scale_iff (hc : 0 < c) (S T : Suite k) :
    cost (scaleBy c inst) S ≤ cost (scaleBy c inst) T ↔ cost inst S ≤ cost inst T := by
  rw [cost_scale, cost_scale]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h hc, fun h => Nat.mul_le_mul_left c h⟩

/-- T0 (argmins). For `c > 0`, scaling keeps exactly the same cheapest strategies. -/
theorem optimalStrategy_scale (hc : 0 < c) (σ : P → Tree k M) :
    OptimalStrategy (scaleBy c inst) σ ↔ OptimalStrategy inst σ := by
  unfold OptimalStrategy ReportFirstCorrect
  rw [adaptiveOpt_scale, strategyCost_scale]
  simp only [correct_scale]
  constructor
  · intro ⟨h1, h2⟩; exact ⟨h1, Cost.scale_inj hc h2⟩
  · intro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; rfl⟩

/-- T0 (the returned strategy). For `c > 0`, scaling chooses the same measurement everywhere,
so the strategy returned as data is unchanged. -/
theorem pick_scale (hc : 0 < c) (C : List (Fin n)) : pick (scaleBy c inst) C = pick inst C := by
  unfold pick
  have hq : qconst (scaleBy c inst) C = qconst inst C := rfl
  have hinf : (V (scaleBy c inst) C = .inf) ↔ V inst C = .inf := by
    rw [V_scale]
    cases V inst C <;> simp [Cost.scale]
  simp only [hq, hinf]
  split
  · rfl
  split
  · rfl
  congr 1
  funext i
  have ho : option (scaleBy c inst) (V (scaleBy c inst)) C i = (option inst (V inst) C i).scale c := by
    have : V (scaleBy c inst) = fun C => (V inst C).scale c := funext (V_scale inst c)
    rw [this]
    exact option_scale inst c _ C i
  rw [ho, V_scale]
  apply decide_eq_decide.mpr
  exact ⟨Cost.scale_inj hc, fun h => by rw [h]⟩

theorem optTree_scale (hc : 0 < c) : ∀ (f : Nat) (C : List (Fin n)),
    optTree (scaleBy c inst) f C = (optTree inst f C : Tree k M) := by
  intro f
  induction f with
  | zero => intro C; rfl
  | succ f ih =>
    intro C
    show (if qconst inst C then Tree.leaf else
      match pick (scaleBy c inst) C with
      | none => .leaf
      | some i => .ask i fun a => optTree (scaleBy c inst) f (branch inst i C a)) = _
    rw [pick_scale inst c hc]
    simp only [ih]
    rfl

theorem optimalTree_scale (hc : 0 < c) (C : List (Fin n)) :
    optimalTree (scaleBy c inst) C = (optimalTree inst C : Tree k M) :=
  optTree_scale inst c hc _ C

/-- T0 (common denominators). Two presentations of the same rational prices
(`price₁ i / den₁ = price₂ i / den₂`, written without division) give the same rational
optima, the same cheapest suites and the same returned strategy. -/
theorem same_rational_prices (price₂ : Fin k → Nat) (den₂ : Nat)
    (hd₁ : 0 < inst.den) (hd₂ : 0 < den₂)
    (hp : ∀ i, inst.price i * den₂ = price₂ i * inst.den) :
    let inst₂ : Instance n k P A M := { inst with price := price₂, den := den₂ }
    (fixedOpt inst).scale den₂ = (fixedOpt inst₂).scale inst.den ∧
    (adaptiveOpt inst).scale den₂ = (adaptiveOpt inst₂).scale inst.den ∧
    (∀ C, (V inst C).scale den₂ = (V inst₂ C).scale inst.den) ∧
    (∀ S, OptimalSuite inst S ↔ OptimalSuite inst₂ S) ∧
    (∀ C, optimalTree inst C = (optimalTree inst₂ C : Tree k M)) := by
  intro inst₂
  have heq : scaleBy den₂ inst = scaleBy inst.den inst₂ := by
    show ({ inst with price := fun i => den₂ * inst.price i, den := den₂ * inst.den } :
      Instance n k P A M) = { inst with price := fun i => inst.den * price₂ i, den := inst.den * den₂ }
    have h1 : (fun i => den₂ * inst.price i) = fun i => inst.den * price₂ i := by
      funext i; rw [Nat.mul_comm, hp i, Nat.mul_comm]
    rw [h1, Nat.mul_comm den₂]
  refine ⟨?_, ?_, fun C => ?_, fun S => ?_, fun C => ?_⟩
  · rw [← fixedOpt_scale, ← fixedOpt_scale, heq]
  · rw [← adaptiveOpt_scale, ← adaptiveOpt_scale, heq]
  · rw [← V_scale, ← V_scale, heq]
  · rw [← optimalSuite_scale inst den₂ hd₂, ← optimalSuite_scale inst₂ inst.den hd₁, heq]
  · rw [← optimalTree_scale inst den₂ hd₂, ← optimalTree_scale inst₂ inst.den hd₁, heq]

end Scaling


/-! ## The executable tables -/

section Tables

variable {n k : Nat} {P A M : Type} [DecidableEq P] [DecidableEq A] [DecidableEq M]
variable (inst : Instance n k P A M)

/-- The complete fixed table: every subset of the shelf (as a sublist of `shelf k`),
its summed price and its coverage bit. `fixedOpt` is the minimum over its sufficient rows. -/
def fixedTable : List (Suite k × Nat × Bool) :=
  (subsets (shelf k)).map fun S => (S, cost inst S, sufficientB inst S)

/-- The complete Bellman table: every sublist `C` of the states, `V(C)` and the chosen
measurement. OBL-04 compares Rust certificates with these rows. -/
def bellmanTable : List (List (Fin n) × Cost × Option (Fin k)) :=
  (subsets (states n)).map fun C => (C, V inst C, pick inst C)

/-- Every fixed suite has its member set among the fixed table's rows. -/
theorem fixedTable_complete (S : Suite k) :
    (members S, cost inst S, sufficientB inst (members S)) ∈ fixedTable inst := by
  apply List.mem_map.mpr
  exact ⟨members S, members_mem_subsets S, by rw [cost_members]⟩

/-- Every subset of the states (as its filter of `states n`) has a Bellman row. -/
theorem bellmanTable_complete (g : Fin n → Bool) :
    let C := (states n).filter g
    (C, V inst C, pick inst C) ∈ bellmanTable inst :=
  List.mem_map.mpr ⟨_, filter_mem_subsets _ g, rfl⟩

/-- A chosen measurement is a minimizing option. -/
theorem pick_spec {C : List (Fin n)} {i : Fin k} (h : pick inst C = some i) :
    option inst (V inst) C i = V inst C := by
  unfold pick at h
  split at h
  · cases h
  split at h
  · cases h
  have hp : (shelf k).find? (fun j => decide (option inst (V inst) C j = V inst C)) = some i := h
  have h1 := List.find?_some hp
  exact of_decide_eq_true h1

end Tables


/-! ## Named witnesses (section 14.6 and COST-P03/COST-E01), proved by evaluation -/

namespace Witness

set_option maxRecDepth 100000

/-- Outcome table lookup; out-of-range entries are `0` and never occur below. -/
def row {n : Nat} (l : List Nat) (x : Fin n) : Nat := l.getD x.val 0

/-- The section 14.6 four-state instance: constant `p`, distinct answers,
`A = (0,0,1,1)`, `B = (0,1,0,0)`, `C = (0,0,0,1)` with prices `1, 3, 3`. -/
def fourState : Instance 4 3 Nat Nat Nat where
  report := fun _ => 0
  question := fun x => x.val
  meas := fun i => row ([[0, 0, 1, 1], [0, 1, 0, 0], [0, 0, 0, 1]].getD i.val [])
  price := fun i => [1, 3, 3].getD i.val 0
  den := 1

theorem fourState_fixed : fixedOpt fourState = .fin 7 := by decide
theorem fourState_adaptive : adaptiveOpt fourState = .fin 4 := by decide
/-- The optimal strategy asks `A` first. -/
theorem fourState_first : pick fourState (states 4) = some 0 := by decide

/-- The Fano covering instance of COST-P03, through the set-cover realization of COST-P01:
state `0` is `*` with answer `0`; state `u + 1` is the point `u` with answer `1`;
instrument `ℓ` reads `1` exactly on the points of line `ℓ`. All prices are `1`. -/
def fanoLines : List (List Nat) :=
  [[0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 5], [1, 4, 6], [2, 3, 6], [2, 4, 5]]

def fano : Instance 8 7 Nat Nat Nat where
  report := fun _ => 0
  question := fun x => if x.val = 0 then 0 else 1
  meas := fun l x => if x.val = 0 then 0 else if (x.val - 1) ∈ fanoLines.getD l.val [] then 1 else 0
  price := fun _ => 1
  den := 1

theorem fano_fixed : fixedOpt fano = .fin 3 := by decide

/-- The submitted eight-state table of COST-E01 with row `A = (0,1,0,1,0,0,1,1)`. States
`1` and `5` (indices `0` and `4`) agree on `p` and every measurement but differ in `q`. -/
def submittedInfeasible : Instance 8 3 Nat Nat Nat where
  report := fun _ => 0
  question := fun x => [1, 1, 2, 2, 3, 3, 4, 4].getD x.val 0
  meas := fun i => row ([[0, 1, 0, 1, 0, 0, 1, 1], [0, 0, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 1]].getD i.val [])
  price := fun i => [1, 3, 3].getD i.val 0
  den := 1

theorem submitted_badPair : BadPair submittedInfeasible 0 4 := by
  refine ⟨⟨rfl, by decide⟩, fun i => ?_⟩
  revert i; decide

theorem submitted_infeasible :
    fixedOpt submittedInfeasible = .inf ∧ adaptiveOpt submittedInfeasible = .inf := by
  have hb : ∃ x y, BadPair submittedInfeasible x y := ⟨0, 4, submitted_badPair⟩
  have hnf := (fixed_infeasible_iff submittedInfeasible).mpr hb
  refine ⟨(fixedOpt_eq_inf_iff _).mpr hnf, ?_⟩
  cases ha : adaptiveOpt submittedInfeasible with
  | inf => rfl
  | fin v =>
    exact absurd ((feasibility_iff submittedInfeasible).1.mp (by rw [ha]; intro e; cases e)) hnf

end Witness

end OmegaCodex.PricedObservation

/-! ## Public theorem axiom census -/

#print axioms OmegaCodex.PricedObservation.Cost.fin_le_fin
#print axioms OmegaCodex.PricedObservation.Cost.inf_le
#print axioms OmegaCodex.PricedObservation.Cost.le_inf
#print axioms OmegaCodex.PricedObservation.Cost.le_refl
#print axioms OmegaCodex.PricedObservation.Cost.le_trans
#print axioms OmegaCodex.PricedObservation.Cost.scale_addNat
#print axioms OmegaCodex.PricedObservation.Cost.scale_inj
#print axioms OmegaCodex.PricedObservation.V_bellman
#print axioms OmegaCodex.PricedObservation.V_eq_fin_iff
#print axioms OmegaCodex.PricedObservation.V_eq_inf_iff
#print axioms OmegaCodex.PricedObservation.V_le_wc
#print axioms OmegaCodex.PricedObservation.V_of_not_qconst
#print axioms OmegaCodex.PricedObservation.V_of_qconst
#print axioms OmegaCodex.PricedObservation.V_scale
#print axioms OmegaCodex.PricedObservation.Vf_scale
#print axioms OmegaCodex.PricedObservation.Vf_stable
#print axioms OmegaCodex.PricedObservation.Witness.fano_fixed
#print axioms OmegaCodex.PricedObservation.Witness.fourState_adaptive
#print axioms OmegaCodex.PricedObservation.Witness.fourState_first
#print axioms OmegaCodex.PricedObservation.Witness.fourState_fixed
#print axioms OmegaCodex.PricedObservation.Witness.submitted_badPair
#print axioms OmegaCodex.PricedObservation.Witness.submitted_infeasible
#print axioms OmegaCodex.PricedObservation.adaptiveOpt_empty
#print axioms OmegaCodex.PricedObservation.adaptiveOpt_le
#print axioms OmegaCodex.PricedObservation.adaptiveOpt_le_fixedOpt
#print axioms OmegaCodex.PricedObservation.adaptiveOpt_scale
#print axioms OmegaCodex.PricedObservation.adaptiveOpt_spec
#print axioms OmegaCodex.PricedObservation.badPair_iff_separators_nil
#print axioms OmegaCodex.PricedObservation.bellmanTable_complete
#print axioms OmegaCodex.PricedObservation.bellman_unique
#print axioms OmegaCodex.PricedObservation.branch_eq_self
#print axioms OmegaCodex.PricedObservation.branch_shorter
#print axioms OmegaCodex.PricedObservation.correct_confuses
#print axioms OmegaCodex.PricedObservation.correct_scale
#print axioms OmegaCodex.PricedObservation.correct_seqTree
#print axioms OmegaCodex.PricedObservation.cost_le_scale_iff
#print axioms OmegaCodex.PricedObservation.cost_members
#print axioms OmegaCodex.PricedObservation.cost_scale
#print axioms OmegaCodex.PricedObservation.exists_of_all_false
#print axioms OmegaCodex.PricedObservation.feasibility_iff
#print axioms OmegaCodex.PricedObservation.filter_mem_subsets
#print axioms OmegaCodex.PricedObservation.fixedOpt_attained
#print axioms OmegaCodex.PricedObservation.fixedOpt_eq_inf_iff
#print axioms OmegaCodex.PricedObservation.fixedOpt_le
#print axioms OmegaCodex.PricedObservation.fixedOpt_scale
#print axioms OmegaCodex.PricedObservation.fixedOpt_spec
#print axioms OmegaCodex.PricedObservation.fixedRow_suff
#print axioms OmegaCodex.PricedObservation.fixedTable_complete
#print axioms OmegaCodex.PricedObservation.fixed_infeasible_iff
#print axioms OmegaCodex.PricedObservation.le_maxList
#print axioms OmegaCodex.PricedObservation.le_natMax
#print axioms OmegaCodex.PricedObservation.maxList_attained
#print axioms OmegaCodex.PricedObservation.maxList_le_iff
#print axioms OmegaCodex.PricedObservation.maxList_map_scale
#print axioms OmegaCodex.PricedObservation.maxList_ne_inf
#print axioms OmegaCodex.PricedObservation.maxList_scale
#print axioms OmegaCodex.PricedObservation.mem_branch
#print axioms OmegaCodex.PricedObservation.mem_fiber
#print axioms OmegaCodex.PricedObservation.mem_members
#print axioms OmegaCodex.PricedObservation.mem_shelf
#print axioms OmegaCodex.PricedObservation.mem_states
#print axioms OmegaCodex.PricedObservation.members_mem_subsets
#print axioms OmegaCodex.PricedObservation.members_members
#print axioms OmegaCodex.PricedObservation.minList_attained
#print axioms OmegaCodex.PricedObservation.minList_eq_inf
#print axioms OmegaCodex.PricedObservation.minList_le
#print axioms OmegaCodex.PricedObservation.minList_scale
#print axioms OmegaCodex.PricedObservation.natMax_le_iff
#print axioms OmegaCodex.PricedObservation.natMax_map_add_ge
#print axioms OmegaCodex.PricedObservation.natMax_map_mul
#print axioms OmegaCodex.PricedObservation.natMax_mem
#print axioms OmegaCodex.PricedObservation.not_qconst_ne_nil
#print axioms OmegaCodex.PricedObservation.optTree_scale
#print axioms OmegaCodex.PricedObservation.optTree_spec
#print axioms OmegaCodex.PricedObservation.optimalStrategy_scale
#print axioms OmegaCodex.PricedObservation.optimalStrategy_spec
#print axioms OmegaCodex.PricedObservation.optimalSuite_scale
#print axioms OmegaCodex.PricedObservation.optimalTree_scale
#print axioms OmegaCodex.PricedObservation.optimalTree_spec
#print axioms OmegaCodex.PricedObservation.option_congr
#print axioms OmegaCodex.PricedObservation.option_scale
#print axioms OmegaCodex.PricedObservation.pathCost_scale
#print axioms OmegaCodex.PricedObservation.pathCost_seqTree
#print axioms OmegaCodex.PricedObservation.pick_scale
#print axioms OmegaCodex.PricedObservation.pick_spec
#print axioms OmegaCodex.PricedObservation.qconst_iff
#print axioms OmegaCodex.PricedObservation.same_rational_prices
#print axioms OmegaCodex.PricedObservation.splits_iff
#print axioms OmegaCodex.PricedObservation.strategyCost_scale
#print axioms OmegaCodex.PricedObservation.strategy_exists_iff
#print axioms OmegaCodex.PricedObservation.sufficientB_iff
#print axioms OmegaCodex.PricedObservation.sufficient_congr
#print axioms OmegaCodex.PricedObservation.sufficient_iff_hits
#print axioms OmegaCodex.PricedObservation.sufficient_scale
#print axioms OmegaCodex.PricedObservation.suiteHas_iff
#print axioms OmegaCodex.PricedObservation.sumPrice_scale
#print axioms OmegaCodex.PricedObservation.wc_ask
#print axioms OmegaCodex.PricedObservation.wc_branch_le
#print axioms OmegaCodex.PricedObservation.wc_leaf
#print axioms OmegaCodex.PricedObservation.wc_scale
