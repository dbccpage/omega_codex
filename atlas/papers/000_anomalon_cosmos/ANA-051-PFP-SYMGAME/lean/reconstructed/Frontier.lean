import GrammarRewriting
import ProjectionFidelity
import OmegaEngine
import PFP
import NormalForms

/- ANA-051 frontier, repaired (slice B).  Each item below was audited:
the original universally-quantified-over-parameters statements are
mostly FALSE as stated (smallest countermodels proved), so they are
kept only as named Props with their refutation, plus a restricted
theorem with the missing hypotheses made explicit where one is
provable.  Newman is replaced by the well-founded formulation over
`Path`/`Join`/`Terminating`/`LocallyConfluent`/`Confluent` and proved.
Nothing here is asserted for any intended-but-unmodelled instance.
AuthorityEffect: None. -/
namespace Ana051.Frontier

/-- Iteration of a step function, in the `Nat.rec` form used below. -/
def iter {α : Type} (step : α → α) (n : Nat) (s : α) : α :=
  Nat.rec s (fun _ acc => step acc) n
theorem iter_zero {α : Type} (step : α → α) (s : α) : iter step 0 s = s := rfl
theorem iter_succ {α : Type} (step : α → α) (n : Nat) (s : α) :
    iter step (n + 1) s = step (iter step n s) := rfl
theorem iter_commute {α : Type} (step : α → α) (n : Nat) (s : α) :
    iter step n (step s) = step (iter step n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [iter_succ, iter_succ, ih]

/-! ## Braid -/
/-- Original braid statement (parameters uninterpreted). -/
def BraidConjecture (Word : Type) (moves : Word → Word → Prop)
    (signedSum holonomy : Word → Int) : Prop :=
  ∀ a b : Word, signedSum a = signedSum b → holonomy a = holonomy b →
    ∃ c : Word, moves a c ∧ moves b c
/-- REFUTED as stated: singleton word type, no moves, constant
    invariants.  Equal invariants cannot manufacture a joining word. -/
theorem braidConjecture_false_as_stated :
    ¬ ∀ (Word : Type) (moves : Word → Word → Prop)
        (signedSum holonomy : Word → Int),
        BraidConjecture Word moves signedSum holonomy := by
  intro h
  obtain ⟨c, hc, -⟩ := h Unit (fun _ _ => False) (fun _ => 0) (fun _ => 0)
    () () rfl rfl
  exact hc
/-- Restricted braid theorem: if every word moves to a normal form and
    the normal form is determined by the two invariants, equal
    invariants join at that normal form.  Both hypotheses are exactly
    what the original statement omitted. -/
theorem braid_restricted {Word : Type} {moves : Word → Word → Prop}
    {signedSum holonomy : Word → Int} (nf : Word → Word)
    (hmove : ∀ a, moves a (nf a))
    (hdet : ∀ a b, signedSum a = signedSum b → holonomy a = holonomy b →
      nf a = nf b) :
    BraidConjecture Word moves signedSum holonomy :=
  fun a b hs hh => ⟨nf a, hmove a, hdet a b hs hh ▸ hmove b⟩

/-! ## Harness evolution -/
def HarnessEvolutionConjecture (Harness : Type) (step : Harness → Harness)
    (accepts : Harness → Prop) : Prop :=
  ∀ h : Harness, ∃ n : Nat, accepts (iter step n h)
/-- REFUTED as stated: singleton harness, identity step, never accepts. -/
theorem harnessConjecture_false_as_stated :
    ¬ ∀ (Harness : Type) (step : Harness → Harness)
        (accepts : Harness → Prop),
        HarnessEvolutionConjecture Harness step accepts := by
  intro h
  obtain ⟨n, hn⟩ := h Unit id (fun _ => False) ()
  exact hn
/-- Restricted harness theorem: a Nat measure that strictly drops at
    every non-accepting harness, and acceptance at measure zero,
    gives eventual acceptance within `measure h` steps. -/
theorem harness_restricted {Harness : Type} {step : Harness → Harness}
    {accepts : Harness → Prop} [∀ h, Decidable (accepts h)]
    (measure : Harness → Nat)
    (hzero : ∀ h, measure h = 0 → accepts h)
    (hdrop : ∀ h, ¬ accepts h → measure (step h) < measure h)
    (h : Harness) : ∃ n, accepts (iter step n h) ∧ n ≤ measure h := by
  have key : ∀ k h, measure h ≤ k →
      ∃ n, accepts (iter step n h) ∧ n ≤ measure h := by
    intro k
    induction k with
    | zero =>
      intro h hk
      exact ⟨0, hzero h (Nat.le_zero.mp hk), Nat.zero_le _⟩
    | succ k ih =>
      intro h hk
      by_cases ha : accepts h
      · exact ⟨0, ha, Nat.zero_le _⟩
      · have hlt := hdrop h ha
        obtain ⟨n, hn, hle⟩ := ih (step h) (by omega)
        exact ⟨n + 1, by rw [iter_succ, ← iter_commute step n h]; exact hn, by omega⟩
  exact key (measure h) h (Nat.le_refl _)

/-! ## General convergence -/
def GeneralConvergenceConjecture (State : Type) (step : State → State)
    (defect : State → Nat) : Prop :=
  ∀ s : State, ∃ n : Nat, defect (iter step n s) = 0
/-- REFUTED as stated: singleton state, identity step, constant
    defect `1`.  Iteration terminates (is already fixed) yet defect
    never reaches zero -- termination and zero defect are different. -/
theorem generalConvergence_false_as_stated :
    ¬ ∀ (State : Type) (step : State → State) (defect : State → Nat),
        GeneralConvergenceConjecture State step defect := by
  intro h
  obtain ⟨_n, hn⟩ := h Unit id (fun _ => 1) ()
  simp at hn
theorem singleton_constant_defect_one :
    ∀ n, (fun _ : Unit => 1) (iter id n ()) = 1 ∧ iter id n () = () :=
  fun _n => ⟨rfl, Subsingleton.elim _ _⟩
/-- Conditional convergence I (strict descent): if every nonzero-defect
    state steps to strictly smaller defect, zero is reached within
    `defect s` steps. -/
theorem convergence_of_strict_descent {State : Type}
    {step : State → State} {defect : State → Nat}
    (hdesc : ∀ s, defect s ≠ 0 → defect (step s) < defect s)
    (s : State) : ∃ n, defect (iter step n s) = 0 ∧ n ≤ defect s := by
  have key : ∀ k s, defect s ≤ k →
      ∃ n, defect (iter step n s) = 0 ∧ n ≤ defect s := by
    intro k
    induction k with
    | zero =>
      intro s hs
      exact ⟨0, Nat.le_zero.mp hs, Nat.zero_le _⟩
    | succ k ih =>
      intro s hs
      by_cases hd : defect s = 0
      · exact ⟨0, hd, Nat.zero_le _⟩
      · have hlt := hdesc s hd
        obtain ⟨n, hn, hle⟩ := ih (step s) (by omega)
        exact ⟨n + 1, by rw [iter_succ, ← iter_commute step n s]; exact hn, by omega⟩
  exact key (defect s) s (Nat.le_refl _)
/-- Conditional convergence II (admissible repair + invariant): descent
    is only required at admissible states, the step preserves
    admissibility, and the reached zero-defect state is admissible. -/
theorem convergence_of_admissible_descent {State : Type}
    {step : State → State} {defect : State → Nat}
    {admissible : State → Prop}
    (hdesc : ∀ s, admissible s → defect s ≠ 0 →
      defect (step s) < defect s)
    (hpres : ∀ s, admissible s → admissible (step s))
    {s : State} (hs : admissible s) :
    ∃ n, defect (iter step n s) = 0 ∧ admissible (iter step n s) ∧
      n ≤ defect s := by
  have key : ∀ k s, admissible s → defect s ≤ k →
      ∃ n, defect (iter step n s) = 0 ∧ admissible (iter step n s) ∧
        n ≤ defect s := by
    intro k
    induction k with
    | zero =>
      intro s hs hk
      exact ⟨0, Nat.le_zero.mp hk, hs, Nat.zero_le _⟩
    | succ k ih =>
      intro s hs hk
      by_cases hd : defect s = 0
      · exact ⟨0, hd, hs, Nat.zero_le _⟩
      · have hlt := hdesc s hs hd
        obtain ⟨n, hn, hadm, hle⟩ := ih (step s) (hpres s hs) (by omega)
        exact ⟨n + 1, by rw [iter_succ, ← iter_commute step n s]; exact hn,
          by rw [iter_succ, ← iter_commute step n s]; exact hadm, by omega⟩
  exact key (defect s) s hs (Nat.le_refl _)
/-- Conditional convergence III (well-founded admissible repair
    relation): termination (`Terminating R`) plus an admissible repair
    step from every nonzero-defect state reaches a zero-defect state
    along `Path R`.  Neither hypothesis alone suffices (see below). -/
theorem convergence_of_wf_admissible {State : Type}
    {R : State → State → Prop} {defect : State → Nat}
    (hterm : Terminating R)
    (hstep : ∀ s, defect s ≠ 0 → ∃ t, R s t) (s : State) :
    ∃ t, Path R s t ∧ defect t = 0 := by
  induction hterm.apply s with
  | intro s _ ih =>
    by_cases hd : defect s = 0
    · exact ⟨s, .refl, hd⟩
    · obtain ⟨t, ht⟩ := hstep s hd
      obtain ⟨u, hu, hdu⟩ := ih t ht
      exact ⟨u, .step ht hu, hdu⟩
/-- Termination (being a fixed point) does not imply zero defect. -/
theorem fixed_point_not_zero_defect :
    id () = () ∧ (fun _ : Unit => 1) () ≠ 0 := ⟨rfl, by decide⟩
/-- Zero defect does not imply termination/fixed point. -/
theorem zero_defect_not_fixed :
    (fun _ : Bool => 0) false = 0 ∧ Bool.not false ≠ false :=
  ⟨rfl, by decide⟩

/-! ## Newman: malformed form replaced by the WF form -/
/-- The original malformed statement, retained only to record why it
    was replaced: `R`, `reach`, `join` are independent parameters and
    there is no termination hypothesis, so it is false for trivial
    reasons unrelated to rewriting. -/
def MalformedNewmanUnweighted (α : Type) (R reach join : α → α → Prop) :
    Prop :=
  (∀ a b c : α, R a b → R a c → join b c) →
    ∀ a b c : α, reach a b → reach a c → join b c
theorem malformed_newman_false :
    ¬ MalformedNewmanUnweighted Unit (fun _ _ => False)
        (fun _ _ => True) (fun _ _ => False) :=
  fun h => h (fun _ _ _ hab => hab.elim) () () () trivial trivial
/-- **Newman, correctly stated**: over one step relation `R`, with
    `Terminating`/`LocallyConfluent`/`Confluent`/`Path`/`Join` from
    `GrammarRewriting`. -/
def NewmanWF : Prop :=
  ∀ {α : Type} {R : α → α → Prop},
    Terminating R → LocallyConfluent R → Confluent R
/-- Newman WF is PROVED (accessibility induction in
    `GrammarRewriting.newman_wf`); it is not open. -/
theorem newmanWF_proved : NewmanWF :=
  fun hterm hloc => newman_wf hterm hloc

/-! ## Operadic repair completeness -/
def OperadicRepairCompleteness (Tree : Type)
    (leavesCheck wholeChecks : Tree → Prop) : Prop :=
  ∀ t : Tree, leavesCheck t → wholeChecks t
/-- REFUTED as stated: singleton tree whose leaves check and whose
    whole does not.  Arity/composition hypotheses are missing. -/
theorem operadicCompleteness_false_as_stated :
    ¬ ∀ (Tree : Type) (leavesCheck wholeChecks : Tree → Prop),
        OperadicRepairCompleteness Tree leavesCheck wholeChecks := by
  intro h
  exact h Unit (fun _ => True) (fun _ => False) () trivial
/-- Restricted form: whole-checking is leaves-checking plus an explicit
    arity/composition condition; supplying that condition completes it.
    (The condition itself must be checked, e.g. `PFP.applyRepair`
    refuses arity mismatch; it is not inferred from the leaves.) -/
theorem operadic_restricted {Tree : Type}
    {leavesCheck wholeChecks arityOk : Tree → Prop}
    (hcomp : ∀ t, leavesCheck t → arityOk t → wholeChecks t)
    (harity : ∀ t, leavesCheck t → arityOk t) :
    OperadicRepairCompleteness Tree leavesCheck wholeChecks :=
  fun t hl => hcomp t hl (harity t hl)

/-! ## Future faithfulness -/
def FutureFaithfulnessConjecture (Evidence Future : Type)
    (checked : Evidence → Prop) (valid : Evidence → Future → Prop) : Prop :=
  ∀ (e : Evidence) (f : Future), checked e → valid e f
/-- REFUTED as stated: singleton evidence/future, checked but invalid
    in that future.  Arbitrary futures can change context/epoch, which
    bound evidence explicitly refuses (PFP `verifyBound`). -/
theorem futureFaithfulness_false_as_stated :
    ¬ ∀ (Evidence Future : Type) (checked : Evidence → Prop)
        (valid : Evidence → Future → Prop),
        FutureFaithfulnessConjecture Evidence Future checked valid := by
  intro h
  exact h Unit Unit (fun _ => True) (fun _ _ => False) () () trivial
/-- Restricted form: validity in futures that preserve the binding
    under which the evidence was checked.  The bounded custody form is
    `PFP.checked_stable_under_custody_extension`; bound evidence
    re-verifies in its own context/epoch (`PFP.verifyBound_of_checkBound`)
    and fails in others (`PFP.verifyBound_replay_context`). -/
theorem futureFaithfulness_restricted {Evidence Future : Type}
    {checked : Evidence → Prop} {valid : Evidence → Future → Prop}
    {preservesBinding : Evidence → Future → Prop}
    (h : ∀ e f, checked e → preservesBinding e f → valid e f)
    (e : Evidence) (f : Future) (hc : checked e)
    (hp : preservesBinding e f) : valid e f :=
  h e f hc hp

/-! ## Hodge repair -/
def HodgeRepairConjecture (Complex : Type) (bound attained : Complex → Nat) :
    Prop := ∀ c : Complex, attained c = bound c
/-- REFUTED as stated: singleton complex, bound `0`, attained `1`.
    Attainment needs the geometry (here: the triangle potential). -/
theorem hodgeRepair_false_as_stated :
    ¬ ∀ (Complex : Type) (bound attained : Complex → Nat),
        HodgeRepairConjecture Complex bound attained := by
  intro h
  have := h Unit (fun _ => 0) (fun _ => 1) ()
  simp at this
/-- Restricted/proved form on the oriented triangle: attained L1
    residual equals the curl lower bound (`OmegaEngine`). -/
theorem hodge_triangle (x : Ana051.Omega.E3 → Int) :
    Ana051.Omega.l1Nat
        (Ana051.Omega.residual x (Ana051.Omega.potential x)) =
      (Ana051.Omega.curl x).natAbs :=
  Ana051.Omega.l1_residual_attained x

/-- The frontier list with audited status, so obligations stay named
    and none is silently promoted. -/
def frontierStatus : List (String × String) :=
  [("braid", "refuted-as-stated; restricted-proved"),
   ("harness-evolution", "refuted-as-stated; restricted-proved"),
   ("general-convergence", "refuted-as-stated; conditional-proved"),
   ("newman-wf", "proved"),
   ("operadic-repair-completeness", "refuted-as-stated; restricted-proved"),
   ("future-faithfulness", "refuted-as-stated; restricted-proved"),
   ("hodge-repair", "refuted-as-stated; triangle-proved")]
def frontierNames : List String := frontierStatus.map Prod.fst
example : frontierNames.length = 7 := rfl
end Ana051.Frontier
