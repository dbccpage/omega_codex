import OrdinaryDeclarations

namespace Owe200.DeclarationBridge

open Lean4Lean

deriving instance DecidableEq for VLevel
deriving instance DecidableEq for VExpr

private def numeral : Nat → VLevel
  | 0 => .zero
  | n+1 => .succ (numeral n)

private theorem numeral_wf (n U : Nat) : (numeral n).WF U := by
  induction n with
  | zero => trivial
  | succ _ ih => exact ih

private theorem numeral_eval (n : Nat) (vs : List Nat) : (numeral n).eval vs = n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

private theorem closed_eval {l : VLevel} (h : l.WF 0) (vs : List Nat) :
    l.eval vs = l.eval [] := by
  induction l with
  | zero => rfl
  | succ l ih => exact congrArg Nat.succ (ih h)
  | max l r il ir | imax l r il ir => simp only [VLevel.eval, il h.1, ir h.2]
  | param i => exact False.elim (Nat.not_lt_zero i h)

private def Result (E : VEnv) (U : Nat) (Γ : List VExpr) (t : VExpr) :=
  {A : VExpr // E.HasType U Γ t A}

private def resultAt {E : VEnv} {U Γ t} (A : VExpr) (ht : E.HasType U Γ t A) :
    Result E U Γ t :=
  match A with
  | .sort l =>
    if h : l.WF 0 ∧ l.WF U then
      let n := l.eval []
      have eq : l ≈ numeral n := funext fun vs => (closed_eval h.1 vs).trans (numeral_eval n vs).symm
      ⟨.sort (numeral n), .defeqDF (.sortDF h.2 (numeral_wf n U) eq) ht⟩
    else ⟨_, ht⟩
  | _ => ⟨_, ht⟩

private def lookupType : (Γ : List VExpr) → (i : Nat) → Option {A // Lookup Γ i A}
  | [], _ => none
  | A :: _, 0 => some ⟨A.lift, .zero⟩
  | _ :: tail, i+1 => do
    let a ← lookupType tail i
    return ⟨a.val.lift, .succ a.property⟩

private def asSort {E : VEnv} {U Γ t} : Result E U Γ t →
    Option {u : VLevel // E.HasType U Γ t (.sort u)}
  | ⟨.sort l, h⟩ => some ⟨l, h⟩
  | _ => none

/-- A partial proof-producing inference algorithm for the lambda-Pi fragment.
    Variable lookup and codomain instantiation use pinned Lean4Lean operations. -/
def infer (E : VEnv) (U : Nat) (Γ : List VExpr) : (t : VExpr) → Option (Result E U Γ t)
  | .bvar i => do
    let A ← lookupType Γ i
    return resultAt A.val (.bvar A.property)
  | .sort l =>
    if h : l.WF U then some (resultAt _ (.sortDF h h rfl)) else none
  | .const c us =>
    match h : E.constants c with
    | none => none
    | some ci =>
      if scope : ∀ l ∈ us, l.WF U then
        if size : us.length = ci.uvars then
          some (resultAt _ (VEnv.HasType.const h scope size))
        else none
      else none
  | .app f a => do
    let ⟨.forallE A B, hf⟩ ← infer E U Γ f | none
    let ⟨found, ha⟩ ← infer E U Γ a
    if eq : found = A then return resultAt (B.inst a) (.appDF hf (eq ▸ ha)) else none
  | .lam A t => do
    let u ← asSort (← infer E U Γ A)
    let body ← infer E U (A :: Γ) t
    return ⟨.forallE A body.val, .lamDF u.property body.property⟩
  | .forallE A B => do
    let u ← asSort (← infer E U Γ A)
    let v ← asSort (← infer E U (A :: Γ) B)
    return resultAt (.sort (.imax u.val v.val)) (.forallEDF u.property v.property)

def inferredType (E : VEnv) (U : Nat) (Γ : List VExpr) (t : VExpr) : Option VExpr :=
  (infer E U Γ t).map Subtype.val

theorem inferred_hasType {E U Γ t A} (h : inferredType E U Γ t = some A) :
    E.HasType U Γ t A := by
  obtain ⟨found, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact found.property

/-- The expected type and body come from the same native declaration. -/
def checks (E : VEnv) (e : Entry) : Bool :=
  decide (inferredType E e.val.uvars [] e.val.value = some e.val.type) &&
    (e.mode != .theoremBody || decide (inferredType E e.val.uvars [] e.val.type = some (.sort .zero)))

theorem checked_of_checks {E e} (h : checks E e = true) : Checked E e := by
  simp [checks] at h
  refine ⟨inferred_hasType h.1, fun hm => inferred_hasType ?_⟩
  simpa [hm] using h.2

#print axioms inferred_hasType
#print axioms checked_of_checks

end Owe200.DeclarationBridge
