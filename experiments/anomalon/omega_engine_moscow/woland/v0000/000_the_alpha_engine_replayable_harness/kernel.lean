/-
Theorems in this module are about this package's Kernel type.
They do not model Python `engine.py` and are not a proved equivalent
of sealed `Derivation`.
-/
namespace AlphaEngine.Kernel

abbrev Args := List Nat
abbrev Inst := Nat × Args
abbrev Pair := Nat × Nat

structure Regime where
  data  : List String
  forms : List Nat
  insts : List Inst
  rules : List Nat
  reqs  : List Pair
  deriving Repr, DecidableEq

def empty : Regime := ⟨[], [], [], [], []⟩

inductive Event where
  | supply (token : String)
  | admitDatum (token : String)
  | admitForm (arity : Nat)
  | admitInst (form : Nat) (args : Args)
  | admitRuleAll (form : Nat)
  | impose (i j : Nat)
  deriving Repr, DecidableEq

private def ltAll (args : List Nat) (n : Nat) : Bool :=
  args.all (fun a => a < n)

def step? (r : Regime) : Event → Option Regime
  | .supply _ => some r
  | .admitDatum t =>
      if t ∈ r.data then some r
      else some { r with data := r.data ++ [t] }
  | .admitForm a =>
      if 0 < a then some { r with forms := r.forms ++ [a] } else none
  | .admitInst f args =>
      match r.forms[f]? with
      | none => none
      | some ar =>
          if args.length = ar && ltAll args r.data.length then
            some { r with insts := r.insts ++ [(f, args)] }
          else none
  | .admitRuleAll f =>
      if f < r.forms.length then
        some { r with rules := r.rules ++ [f] }
      else none
  | .impose i j =>
      if i < j && j < r.data.length then
        some { r with reqs := r.reqs ++ [(i, j)] }
      else none

def replay : List Event → Regime → Option Regime
  | [], r => some r
  | e :: es, r =>
      match step? r e with
      | none => none
      | some r' => replay es r'

theorem supply_no_op (r : Regime) (t : String) :
    step? r (.supply t) = some r := rfl

theorem replay_nil (r : Regime) : replay [] r = some r := rfl

theorem replay_supply_nil (t : String) :
    replay [.supply t] empty = some empty := rfl

/-- Already-admitted `admitDatum` is a no-op on this Kernel type. -/
theorem admitDatum_mem (r : Regime) (t : String) (h : t ∈ r.data) :
    step? r (.admitDatum t) = some r := by
  simp [step?, h]

theorem admitDatum_already_admitted (t : String) :
    step? { empty with data := [t] } (.admitDatum t) =
      some { empty with data := [t] } :=
  admitDatum_mem _ t (List.mem_singleton_self t)

theorem admitForm_zero (r : Regime) :
    step? r (.admitForm 0) = none := rfl

theorem admitInst_unknown (r : Regime) (f : Nat) (args : Args)
    (h : r.forms[f]? = none) :
    step? r (.admitInst f args) = none := by
  simp [step?, h]

theorem admitInst_unknown_on_empty (args : Args) :
    step? empty (.admitInst 0 args) = none :=
  admitInst_unknown _ _ _ rfl

theorem admitInst_arity_mismatch :
    step? ⟨["a"], [1], [], [], []⟩ (.admitInst 0 [0, 0]) = none := rfl

theorem admitInst_args_oob :
    step? ⟨["a"], [1], [], [], []⟩ (.admitInst 0 [1]) = none := rfl

theorem admitRuleAll_unknown (r : Regime) (f : Nat)
    (h : ¬ f < r.forms.length) :
    step? r (.admitRuleAll f) = none := by
  simp [step?, h]

theorem admitRuleAll_unknown_on_empty :
    step? empty (.admitRuleAll 0) = none :=
  admitRuleAll_unknown _ _ (Nat.not_lt_zero _)

theorem impose_not_lt (r : Regime) (i j : Nat) (h : ¬ i < j) :
    step? r (.impose i j) = none := by
  simp [step?, h]

theorem impose_not_strict (r : Regime) (i : Nat) :
    step? r (.impose i i) = none :=
  impose_not_lt r i i (Nat.lt_irrefl i)

theorem impose_j_not_lt (r : Regime) (i j : Nat)
    (h : ¬ j < r.data.length) :
    step? r (.impose i j) = none := by
  simp [step?, h]

theorem impose_oob_on_empty :
    step? empty (.impose 0 1) = none :=
  impose_j_not_lt _ _ _ (Nat.not_lt_zero _)

theorem replay_cons (e : Event) (es : List Event) (r : Regime) :
    replay (e :: es) r = Option.bind (step? r e) (replay es) := by
  cases h : step? r e <;> simp [replay, h, Option.bind]

theorem replay_singleton (e : Event) (r : Regime) :
    replay [e] r = step? r e := by
  cases h : step? r e <;> simp [replay, h]

theorem replay_two (e₁ e₂ : Event) (r : Regime) :
    replay [e₁, e₂] r = Option.bind (step? r e₁) fun r' => step? r' e₂ := by
  cases h : step? r e₁
  · simp [replay, h]
  · next r' =>
    cases h2 : step? r' e₂ <;> simp [replay, h, h2]

/-- Replay of a short list on this Kernel type. Not a sealed genesis proof. -/
theorem replay_short_two_data :
    replay [.admitDatum "a", .admitDatum "ab"] empty =
      some ⟨["a", "ab"], [], [], [], []⟩ := rfl

theorem replay_readmit_short :
    replay [.admitDatum "a", .admitDatum "a"] empty =
      some ⟨["a"], [], [], [], []⟩ := rfl

end AlphaEngine.Kernel
