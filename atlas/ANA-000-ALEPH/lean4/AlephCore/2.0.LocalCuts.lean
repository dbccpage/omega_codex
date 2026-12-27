import AlephCore.«1.2.AlephIR»

/-! Rounds 1–3. Each signature, test, recognition table, list order, fuel
and storage cost belongs to the supplied presentation. No clock or shared
carrier for unrelated cuts is required. AuthorityEffect: None. -/
namespace AlephCore.LocalCuts
set_option autoImplicit false

structure Signature where
  ports : Nat
  rules : Fin ports → Fin ports → Option (List (Fin ports × Fin ports))

abbrev Cut (s : Signature) := Fin s.ports × Fin s.ports
abbrev Fragment (s : Signature) := List (Cut s)

variable {s : Signature}

-- Reduce the first matching cut. A successful deletion returns some [].
def meet (s : Signature) : Fragment s → Option (Fragment s)
  | [] => none
  | c :: cs =>
    match s.rules c.1 c.2 with
    | some out => some (out ++ cs)
    | none => (meet s cs).map (fun rest => c :: rest)

def hold (s : Signature) (xs : Fragment s) := (meet s xs).isNone

theorem hold_iff (xs : Fragment s) :
    hold s xs = true ↔ ∀ c ∈ xs, s.rules c.1 c.2 = none := by
  induction xs with
  | nil => simp [hold, meet]
  | cons c cs ih =>
    unfold hold at *
    cases h : s.rules c.1 c.2 with
    | some out => simp [meet, h]
    | none =>
      cases t : meet s cs <;> simp [meet, h, t] at ih ⊢ <;> simp_all

-- The retained entry stores the actual fragment. Empty scope supplies no encounter.
def bind (s : Signature) (xs : Fragment s) (log : List (Fragment s)) :=
  if !xs.isEmpty && hold s xs then some (xs :: log) else none

theorem bind_quiet (xs : Fragment s) (log out : List (Fragment s))
    (h : bind s xs log = some out) :
    meet s xs = none ∧ out.length = log.length + 1 := by
  unfold bind at h
  split at h
  · rename_i yes
    have q : hold s xs = true := by
      cases t : hold s xs <;> simp [t] at yes ⊢
    have e := Option.some.inj h
    subst out
    cases t : meet s xs <;> simp [hold, t] at q ⊢
  · contradiction

def forget (log : List (Fragment s)) := log.tail

theorem erase_after_write (xs : Fragment s) (log : List (Fragment s)) :
    forget (s := s) (xs :: log) = log := rfl

theorem growth (r : Nat → Nat) (cost : Nat) (paid : 0 < cost)
    (keep : ∀ i, r i + cost ≤ r (i+1)) (n : Nat) : r 0 + n ≤ r n := by
  induction n with
  | zero => simp
  | succ i ih => have := keep i; omega

inductive Outcome (s : Signature) where
  | refused
  | pending (xs : Fragment s)

def run (s : Signature) : Nat → Fragment s → Outcome s
  | 0, xs => .pending xs
  | n+1, xs => match meet s xs with
    | none => .refused
    | some ys => run s n ys

def loop : Signature := ⟨1, fun i j => some [(i,j)]⟩
def single : Fragment loop := [(⟨0,by decide⟩,⟨0,by decide⟩)]

theorem pending_forever (n : Nat) : run loop n single = .pending single := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem empty_refuses (n : Nat) : run s (n+1) [] = .refused ∧ bind s [] [] = none :=
  ⟨rfl,rfl⟩

-- Identity is recovered only through a paid decoder on this context.
structure Context (X R : Type) where
  mark : X → R
  allowed : (R → X) → Prop

variable {X R : Type}
def same (c : Context X R) (x y : X) := c.mark x = c.mark y
def paid (c : Context X R) := ∃ d, c.allowed d ∧ ∀ x, d (c.mark x) = x

theorem paid_identity (c : Context X R) (h : paid c) (x y : X) (e : same c x y) :
    x = y := by
  obtain ⟨d,_,hd⟩ := h
  exact (hd x).symm.trans ((congrArg d e).trans (hd y))

def blind : Context Bool Unit := ⟨fun _ => (),fun _ => True⟩
def clear : Context Bool Bool := ⟨id,fun _ => True⟩
theorem change_context : same blind false true ∧ ¬ same clear false true ∧ paid clear :=
  ⟨rfl,by unfold same; decide,⟨id,trivial,fun _ => rfl⟩⟩

theorem lost_token :
    ¬ Kernel.Factors (fun _ : Bool => ()) (id : Bool → Bool) :=
  Kernel.O_blocks_factors (a := false) (b := true) ⟨rfl, by decide⟩

theorem permission_matters : ¬ paid (⟨id, fun _ => False⟩ : Context Bool Bool) :=
  fun ⟨_,h,_⟩ => h

-- A matching label now can split after a permitted continuation.
def step (x : Bool) (_ : Unit) := if x then some true else none
theorem future_split :
    ¬ (AlephIR.SymbolGame.partialAutomaton step (fun _ => ())).Equiv
        (some false) (some true) :=
  AlephIR.SymbolGame.refusal_blocks_merge step (fun _ => ()) false true true () rfl rfl

-- Two paths of ticks between the same endpoints. All tick counts are supplied.
def fits (a b : Int) := ∃ start finish : Int, finish-start = a ∧ finish-start = b

theorem fits_iff (a b : Int) : fits a b ↔ a-b = 0 := by
  constructor
  · rintro ⟨_,_,h,k⟩; omega
  · intro h; exact ⟨0,a,by omega,by omega⟩

theorem gauge (a b start finish : Int) :
    (a + finish - start) - (b + finish - start) = a-b := by omega

-- Flat interval in units c=1. Paths (5,0)+(5,0) and (5,4)+(5,-4).
theorem reunion :
    (4 : Int) + (-4) = 0 ∧ (3 : Int)^2 + 4^2 = 5^2 ∧
    (3 : Int)^2 + (-4)^2 = 5^2 ∧ ¬ fits (5+5) (3+3) :=
  ⟨by decide, by decide, by decide, fun h => (by decide : (10:Int)-6 ≠ 0) ((fits_iff _ _).mp h)⟩

end AlephCore.LocalCuts
