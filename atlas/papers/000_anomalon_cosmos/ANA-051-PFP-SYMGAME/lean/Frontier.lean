/- ANA-051 slice 3: frontier. All items CONJECTURE/OPEN named Props,
stated never asserted; no theorem proves any of them. Mined: braid and
harness themes, GrammarRewriting.newman (weight hypothesis there),
OmegaEngine general Hodge/convergence fence, operadic repair, future
faithfulness. AuthorityEffect: None. -/
namespace Ana051.Frontier
/-- CONJECTURE (braid frontier): any two braid words with equal signed
    presentation sums and equal holonomy are related by the declared
    braid moves. The move relation is a parameter; nothing is claimed
    for any particular one. -/
def BraidConjecture (Word : Type) (moves : Word → Word → Prop)
    (signedSum holonomy : Word → Int) : Prop :=
  ∀ a b : Word, signedSum a = signedSum b → holonomy a = holonomy b →
    ∃ c : Word, moves a c ∧ moves b c
/-- CONJECTURE (harness evolution): iterated harness repair eventually
    reaches a harness whose gate accepts its own checked evidence.
    Termination measure is not supplied; this is open. -/
def HarnessEvolutionConjecture (Harness : Type) (step : Harness → Harness)
    (accepts : Harness → Prop) : Prop :=
  ∀ h : Harness, ∃ n : Nat, accepts (Nat.rec h (fun _ acc => step acc) n)
/-- CONJECTURE (general convergence): defect-descending repair on a
    general finite complex reaches zero defect. Proved in this slice
    only for the oriented triangle; the general case is open. -/
def GeneralConvergenceConjecture (State : Type) (step : State → State)
    (defect : State → Nat) : Prop :=
  ∀ s : State, ∃ n : Nat, defect (Nat.rec s (fun _ acc => step acc) n) = 0
/-- OPEN (Newman, unweighted): local joinability plus termination as a
    bare hypothesis, without the explicit weight used in
    `GrammarRewriting.newman`. Stated only; not asserted here. -/
def NewmanUnweighted (α : Type) (R reach join : α → α → Prop) : Prop :=
  (∀ a b c : α, R a b → R a c → join b c) →
    ∀ a b c : α, reach a b → reach a c → join b c
/-- CONJECTURE (operadic repair completeness): every arity-correct
    repair tree whose leaves check can be checked as a whole. -/
def OperadicRepairCompleteness (Tree : Type) (leavesCheck wholeChecks : Tree → Prop) :
    Prop := ∀ t : Tree, leavesCheck t → wholeChecks t
/-- CONJECTURE (future faithfulness, general): checked evidence remains
    valid under arbitrary future custody extensions and channel changes.
    The bounded custody-extension form is proved in `PFP.lean`; the
    general form over unmodelled futures is open. -/
def FutureFaithfulnessConjecture (Evidence Future : Type)
    (checked : Evidence → Prop) (valid : Evidence → Future → Prop) : Prop :=
  ∀ (e : Evidence) (f : Future), checked e → valid e f
/-- CONJECTURE (general Hodge repair): on a general finite complex the
    L1 residual lower bound from cycle sums is attained. Attained here
    only on the triangle (`OmegaEngine.min_residual_eq_abs_curl`). -/
def HodgeRepairConjecture (Complex : Type) (bound attained : Complex → Nat) :
    Prop := ∀ c : Complex, attained c = bound c
/-- The frontier list itself, as data, so obligations stay named. -/
def frontierNames : List String :=
  ["braid", "harness-evolution", "general-convergence", "newman-unweighted",
   "operadic-repair-completeness", "future-faithfulness", "hodge-repair"]
example : frontierNames.length = 7 := rfl
end Ana051.Frontier
