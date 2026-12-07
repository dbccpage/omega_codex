/-
Provenance: experiments/0_u0_u1_genesis_results/_archive/ASI/OpenTerms.lean
Statements unchanged. Init only. AuthorityEffect: None.
-/
import Init
set_option autoImplicit false
namespace OpenTerms
universe u r z

/-!
A node may hold the full accessible history. The type of legal moves and
the type of replies may change at every node. This is an interface shared
by the cases under comparison. A menu change visible to the actor must be
encoded in the initial node or a reply. No bound on policy complexity is imposed.
-/

structure Interface where
  Node : Type u
  Move : Node → Type u
  Reply : (h : Node) → Move h → Type u
  next : (h : Node) → (a : Move h) → Reply h a → Node

abbrev Source (I : Interface.{u}) := (h : I.Node) → (a : I.Move h) → I.Reply h a
abbrev Policy (I : Interface.{u}) (Y : Type r) := (h : I.Node) → Sum Y (I.Move h)
variable {I : Interface.{u}} {Y : Type r} {X : Type z}

-- Fuel bounds how far a proof inspects a run. It is not an input to the policy.
-- A stop consumes no calls. A reply of 'none' and running out of fuel are separate.
def run (E : Source I) (p : Policy I Y) : Nat → I.Node → Option Y
  | 0, h => match p h with
    | .inl y => some y
    | .inr _ => none
  | d+1, h => match p h with
    | .inl y => some y
    | .inr a => run E p d (I.next h a (E h a))

def Agree (E F : Source I) : Nat → I.Node → Prop
  | 0, _ => True
  | d+1, h => ∀ a, E h a = F h a ∧ Agree E F d (I.next h a (E h a))

theorem same_decision (E F : Source I) (p : Policy I Y) (d : Nat) (h : I.Node)
    (ok : Agree E F d h) : run E p d h = run F p d h := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    cases e : p h with
    | inl y => simp [run,e]
    | inr a =>
      obtain ⟨eq,rest⟩ := ok a
      simp only [run,e,← eq]
      exact ih _ rest

-- A local, inductively preserved simulation covers every finite continuation.
def Invariant (E F : Source I) (R : I.Node → Prop) :=
  ∀ h, R h → ∀ a, E h a = F h a ∧ R (I.next h a (E h a))

theorem all_depths {E F : Source I} {R : I.Node → Prop} (step : Invariant E F R)
    (d : Nat) (h : I.Node) (initial : R h) : Agree E F d h := by
  induction d generalizing h with
  | zero => trivial
  | succ d ih =>
    intro a
    obtain ⟨eq,again⟩ := step h initial a
    exact ⟨eq,ih _ again⟩

theorem answer_unique (E : Source I) (p : Policy I Y) {a b : Y}
    (d k : Nat) (h : I.Node) (s : run E p d h = some a) (q : run E p k h = some b) :
    a = b := by
  induction d generalizing k h with
  | zero =>
    cases e : p h with
    | inr _ => simp [run,e] at s
    | inl _ => cases k <;> simp only [run,e,Option.some.injEq] at s q <;> exact s.symm.trans q
  | succ d ih =>
    cases e : p h with
    | inl _ => cases k <;> simp only [run,e,Option.some.injEq] at s q <;> exact s.symm.trans q
    | inr a =>
      cases k with
      | zero => simp [run,e] at q
      | succ k =>
        simp only [run,e] at s q
        exact ih _ _ s q

def Recovers (E : X → Source I) (h : I.Node) (f : X → Y) :=
  ∃ p : Policy I Y, ∀ x, ∃ d, run (E x) p d h = some (f x)

theorem persistent_limit {E : X → Source I} {h : I.Node} {f : X → Y}
    {x y : X} (sep : f x ≠ f y) {R : I.Node → Prop}
    (initial : R h) (step : Invariant (E x) (E y) R) : ¬ Recovers E h f := by
  rintro ⟨p,ok⟩
  obtain ⟨d,doneX⟩ := ok x
  obtain ⟨k,doneY⟩ := ok y
  have eq := same_decision (E x) (E y) p d h (all_depths step d h initial)
  exact sep (answer_unique (E y) p d k h (eq.symm.trans doneX) doneY)

-- A finite observation can certify P only if every allowed indistinguishable
-- continuation supports P. The comparison neighborhood here covers all policies.
theorem no_finite_certificate {W : Type z} (E : W → Source I) (P : W → Prop)
    (h : I.Node) (actual : W)
    (openFuture : ∀ d, ∃ w, Agree (E actual) (E w) d h ∧ ¬ P w)
    (p : Policy I Bool) (sound : ∀ w d, run (E w) p d h = some true → P w) :
    ∀ d, run (E actual) p d h ≠ some true := by
  intro d yes
  obtain ⟨w,eq,bad⟩ := openFuture d
  exact bad (sound w d ((same_decision _ _ p d h eq).symm.trans yes))

end OpenTerms

namespace OpenTerms.Witness
abbrev History := List (Nat × Option Bool)
-- After j probes there are j+1 addresses, indexed 0 through j. This count
-- comes from the transcript. Neither the mode nor the hidden bit is visible.
abbrev protocol : Interface.{0} where
  Node := History
  Move := fun h => Fin (h.length+1)
  Reply := fun _ _ => Option Bool
  next := fun h a o => (a.val,o)::h

abbrev Mode := Option Nat
def source (mode : Mode) (b : Bool) : Source protocol :=
  fun _ a => if mode = some a.val then some b else none

theorem sealed_blind : ¬ Recovers (source none) [] id := by
  apply persistent_limit (x := false) (y := true) (R := fun _ => True)
  · decide
  · trivial
  · exact fun _ _ _ => ⟨rfl,trivial⟩

-- Uniform agreement for *all* legal ways to spend d calls.
theorem same_prefix (n d : Nat) (b : Bool) (h : History) (limit : h.length + d ≤ n) :
    Agree (source none b) (source (some n) b) d h := by
  induction d generalizing h with
  | zero => trivial
  | succ d ih =>
    intro a
    have small : a.val < h.length + 1 := a.isLt
    have ne : n ≠ a.val := by omega
    refine ⟨by simp [source,ne], ?_⟩
    apply ih
    change (h.length + 1) + d ≤ n
    omega

def lastReply : History → Option Bool
  | [] => none
  | (_,v)::_ => v

variable {Y : Type}
def askNext (f : Bool → Y) : Policy protocol Y := fun h =>
  match lastReply h with
  | some b => .inl (f b)
  | none => .inr ⟨h.length,Nat.lt_succ_self _⟩

theorem retrieve (n k : Nat) (f : Bool → Y) (b : Bool) (h : History)
    (silent : lastReply h = none) (eq : h.length + k = n) :
    run (source (some n) b) (askNext f) (k+1) h = some (f b) := by
  induction k generalizing h with
  | zero =>
    have yes : n = h.length := by omega
    rw [run]
    simp only [askNext, silent]
    simp [run, askNext, source, yes, protocol, lastReply]
  | succ k ih =>
    have no : n ≠ h.length := by omega
    have rest : ((h.length, none)::h).length + k = n := by simp; omega
    have ok := ih ((h.length,none)::h) rfl rest
    rw [run]
    simp only [askNext,silent,source,protocol,Option.some.injEq,no,↓reduceIte]
    exact ok

-- Even the same strategy, without knowing n, works on every open mode.
theorem eventually_reads (n : Nat) (f : Bool → Y) :
    Recovers (source (some n)) [] f :=
  ⟨askNext f, fun b => ⟨n+1,retrieve n n f b [] rfl (Nat.zero_add n)⟩⟩

def exhausted (mode : Mode) : Prop := ¬ Recovers (source mode) [] id
theorem exhausted_iff (m : Mode) : exhausted m ↔ m = none := by
  cases m with
  | none => exact ⟨fun _ => rfl,fun _ => sealed_blind⟩
  | some n => exact ⟨fun h => False.elim (h (eventually_reads n id)), fun h => by cases h⟩

-- The rule may be tailored to the hidden bit and still cannot certify exhaustion
-- if it has to be sound across the modes. Reading the bit differs from proving
-- that a source of evidence for it can never become available.
theorem cannot_certify_exhaustion (b : Bool) (p : Policy protocol Bool)
    (sound : ∀ m d, run (source m b) p d [] = some true → exhausted m) :
    ∀ d, run (source none b) p d [] ≠ some true := by
  apply no_finite_certificate (fun m => source m b) exhausted [] none _ p sound
  intro d
  exact ⟨some d, same_prefix d d b [] (by simp),
    fun bad => bad (eventually_reads d id)⟩
end OpenTerms.Witness

namespace OpenTerms.Witness
-- A supplied bound D promises that all responsive addresses are in [0,D).
-- True certifies exhaustion, and false is returned on seeing a witness.
def inspect (D : Nat) : Policy protocol Bool := fun h =>
  match lastReply h with
  | some _ => .inl false
  | none =>
    if h.length < D then .inr ⟨h.length,Nat.lt_succ_self _⟩ else .inl true

theorem inspect_silent (D k : Nat) (b : Bool) (h : History)
    (e : h.length + k = D) (blank : lastReply h = none) :
    run (source none b) (inspect D) k h = some true := by
  induction k generalizing h with
  | zero =>
    have no : ¬ h.length < D := by omega
    simp [run, inspect, blank, no]
  | succ k ih =>
    have allow : h.length < D := by omega
    have rest : ((h.length,none)::h).length + k = D := by simp; omega
    rw [run]
    simp only [inspect,blank,allow,↓reduceIte]
    exact ih ((h.length,none)::h) rest rfl

theorem inspect_live (D n k : Nat) (b : Bool) (h : History)
    (inRange : n < D) (e : h.length + k = n) (blank : lastReply h = none) :
    run (source (some n) b) (inspect D) (k+1) h = some false := by
  induction k generalizing h with
  | zero =>
    have yes : n = h.length := by omega
    have ok : h.length < D := by omega
    rw [run]
    simp only [inspect,blank,ok,↓reduceIte]
    simp [run, source, yes, protocol, inspect, lastReply]
  | succ k ih =>
    have no : n ≠ h.length := by omega
    have ok : h.length < D := by omega
    have rest : ((h.length,none)::h).length + k = n := by simp; omega
    rw [run]
    simp only [inspect,blank,ok,↓reduceIte,source,protocol,Option.some.injEq,no]
    exact ih ((h.length,none)::h) rest rfl

def Permitted (A : Nat → Prop) : Mode → Prop
  | none => True
  | some n => A n

def Sound (A : Nat → Prop) (p : Policy protocol Bool) :=
  ∀ m, Permitted A m → ∀ b d, run (source m b) p d [] = some true → exhausted m

theorem bounded_sound (A : Nat → Prop) (D : Nat) (bound : ∀ n, A n → n < D) :
    Sound A (inspect D) := by
  intro m legal b d yes
  cases m with
  | none => exact sealed_blind
  | some n =>
    have no := inspect_live D n n b [] (bound n legal) (Nat.zero_add n) rfl
    exact Bool.noConfusion (answer_unique _ _ _ _ _ yes no)

-- Exact equivalence for a given D, also showing the budget lower bound.
theorem exhaustion_by_D_iff (A : Nat → Prop) (D : Nat) :
    (∃ p : Policy protocol Bool, Sound A p ∧
      ∀ b, run (source none b) p D [] = some true) ↔
    (∀ n, A n → n < D) := by
  constructor
  · rintro ⟨p,sound,cert⟩ n allowed
    by_cases h : n < D
    · exact h
    · have small : ([] : History).length + D ≤ n := by simp; omega
      have agree := same_prefix n D false [] small
      have eq := same_decision _ _ p D [] agree
      have bad := sound (some n) allowed false D (eq.symm.trans (cert false))
      exact False.elim (bad (eventually_reads n id))
  · intro bound
    exact ⟨inspect D, bounded_sound A D bound,
      fun b => inspect_silent D D b [] (Nat.zero_add D) rfl⟩

-- Two models agree on every strategy within D calls yet disagree on
-- recoverability. This includes D=0.
theorem opposite_futures (D : Nat) (b : Bool) :
    Agree (source none b) (source (some D) b) D [] ∧
      exhausted none ∧ Recovers (source (some D)) [] id :=
  ⟨same_prefix D D b [] (by simp),sealed_blind,eventually_reads D id⟩
end OpenTerms.Witness

/- Axiom audit. -/
#print axioms OpenTerms.same_decision
#print axioms OpenTerms.all_depths
#print axioms OpenTerms.answer_unique
#print axioms OpenTerms.persistent_limit
#print axioms OpenTerms.no_finite_certificate
#print axioms OpenTerms.Witness.sealed_blind
#print axioms OpenTerms.Witness.same_prefix
#print axioms OpenTerms.Witness.retrieve
#print axioms OpenTerms.Witness.eventually_reads
#print axioms OpenTerms.Witness.exhausted_iff
#print axioms OpenTerms.Witness.cannot_certify_exhaustion
#print axioms OpenTerms.Witness.inspect_silent
#print axioms OpenTerms.Witness.inspect_live
#print axioms OpenTerms.Witness.bounded_sound
#print axioms OpenTerms.Witness.exhaustion_by_D_iff
#print axioms OpenTerms.Witness.opposite_futures

-- Six calls cannot tell silence from address six. The seventh reply differs.
-- A true result from inspect is justified only by its coverage promise.
open OpenTerms OpenTerms.Witness in
#eval (run (source none true) (inspect 6) 6 [],
       run (source (some 6) true) (inspect 6) 6 [],
       run (source (some 6) true) (inspect 7) 7 [],
       run (source (some 6) true) (askNext id) 7 [])
