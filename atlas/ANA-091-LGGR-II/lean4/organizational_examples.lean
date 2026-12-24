/-!
Package-local Boolean examples for version 1.3.2.

`OrganizationalExample` separates agreement from passing agreement.
It is not a governance module and it does not rename
`certifiedClosurePossible`. The local-pass binder is `localPass`
because `local` is a Lean keyword.

`JointRepairExample` is an organizational specialization of
pairwise-versus-global intersection. It is not a new foundation.
Indices are `Fin.mk` values. A numeric `Fin` literal does not reduce
without `propext` on this toolchain, so the proofs avoid that literal.
-/

namespace OrganizationalExample

def governance (rep auth time : Bool) : Bool :=
  rep && auth && time

def agreement (localPass global_ : Bool) : Bool :=
  localPass == global_

def checkedAgreement
    (localPass global_ rep auth time : Bool) : Bool :=
  agreement localPass global_ &&
    governance rep auth time

def passingAgreement
    (localPass global_ rep auth time : Bool) : Bool :=
  checkedAgreement localPass global_ rep auth time &&
    global_

example :
    checkedAgreement false false true true true = true :=
  rfl

example :
    passingAgreement false false true true true = false :=
  rfl

example :
    passingAgreement true true true true true = true :=
  rfl

end OrganizationalExample

namespace JointRepairExample

inductive Action where
  | a
  | b
  | c
  deriving DecidableEq

/-- `{a,b}`, `{b,c}`, and `{c,a}`, indexed by the numeric value of a `Fin 3`. -/
def allowedNat (n : Nat) (act : Action) : Bool :=
  match act with
  | .a => n == 0 || n == 2
  | .b => n == 0 || n == 1
  | .c => n == 1 || n == 2

def allowed (i : Fin 3) (act : Action) : Bool :=
  allowedNat i.val act

def i0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
def i1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
def i2 : Fin 3 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩

theorem val3 (n : Nat) (h : n < 3) : n = 0 ∨ n = 1 ∨ n = 2 :=
  match n, h with
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr (Or.inl rfl)
  | 2, _ => Or.inr (Or.inr rfl)
  | n + 3, h => False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 n) h)

theorem transport (act : Action) {n m : Nat} (h : n = m) (hm : allowedNat m act = true) :
    allowedNat n act = true :=
  (congrArg (fun k => allowedNat k act) h).trans hm

theorem eachUnitNonempty (i : Fin 3) : ∃ act : Action, allowed i act = true :=
  Or.elim (val3 i.val i.isLt)
    (fun h => ⟨.a, transport .a h rfl⟩)
    (fun rest =>
      Or.elim rest
        (fun h => ⟨.b, transport .b h rfl⟩)
        (fun h => ⟨.a, transport .a h rfl⟩))

theorem eachPairIntersects (i j : Fin 3) :
    ∃ act : Action, allowed i act = true ∧ allowed j act = true :=
  Or.elim (val3 i.val i.isLt)
    (fun hi =>
      Or.elim (val3 j.val j.isLt)
        (fun hj => ⟨.a, transport .a hi rfl, transport .a hj rfl⟩)
        (fun rest =>
          Or.elim rest
            (fun hj => ⟨.b, transport .b hi rfl, transport .b hj rfl⟩)
            (fun hj => ⟨.a, transport .a hi rfl, transport .a hj rfl⟩)))
    (fun irest =>
      Or.elim irest
        (fun hi =>
          Or.elim (val3 j.val j.isLt)
            (fun hj => ⟨.b, transport .b hi rfl, transport .b hj rfl⟩)
            (fun rest =>
              Or.elim rest
                (fun hj => ⟨.b, transport .b hi rfl, transport .b hj rfl⟩)
                (fun hj => ⟨.c, transport .c hi rfl, transport .c hj rfl⟩)))
        (fun hi =>
          Or.elim (val3 j.val j.isLt)
            (fun hj => ⟨.a, transport .a hi rfl, transport .a hj rfl⟩)
            (fun rest =>
              Or.elim rest
                (fun hj => ⟨.c, transport .c hi rfl, transport .c hj rfl⟩)
                (fun hj => ⟨.a, transport .a hi rfl, transport .a hj rfl⟩))))

theorem tripleIntersectionEmpty :
    ¬ ∃ act : Action, ∀ i : Fin 3, allowed i act = true :=
  fun ⟨act, hall⟩ =>
    match act with
    | .a => Bool.noConfusion (hall i1)
    | .b => Bool.noConfusion (hall i2)
    | .c => Bool.noConfusion (hall i0)

end JointRepairExample
