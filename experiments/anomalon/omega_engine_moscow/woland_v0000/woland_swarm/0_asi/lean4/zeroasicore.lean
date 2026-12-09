import Init
set_option autoImplicit false

/-!
# ZeroAsiCore (`0_asi`) — Unified Lean 4 Core (`Init`-only)

Combines the core formal statements from:
- `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/ASI/OpenTerms.lean`
- `experiments/myasi/Myasi.lean`
- `experiments/qm_reasoner` (`tripotent` swap matrix & `pathLap3` zero-mode identities)
- `experiments/woland_swarm` (`AuthorityEffect.none` single-variant firewall)

Zero Mathlib, zero `sorry`, zero `Classical.choice`, zero custom axioms.
-/

namespace ZeroAsi

/-! ## 1. OpenTerms (`0_jeremys_insanity/ASI/OpenTerms.lean`) -/

namespace OpenTerms
universe u r z

structure Interface where
  Node : Type u
  Move : Node → Type u
  Reply : (h : Node) → Move h → Type u
  next : (h : Node) → (a : Move h) → Reply h a → Node

abbrev Source (I : Interface.{u}) := (h : I.Node) → (a : I.Move h) → I.Reply h a
abbrev Policy (I : Interface.{u}) (Y : Type r) := (h : I.Node) → Sum Y (I.Move h)
variable {I : Interface.{u}} {Y : Type r} {X : Type z}

def run (E : Source I) (p : Policy I Y) : Nat → I.Node → Option Y
  | 0, h => match p h with
    | .inl y => some y
    | .inr _ => none
  | d + 1, h => match p h with
    | .inl y => some y
    | .inr a => run E p d (I.next h a (E h a))

def Agree (E F : Source I) : Nat → I.Node → Prop
  | 0, _ => True
  | d + 1, h => ∀ a, E h a = F h a ∧ Agree E F d (I.next h a (E h a))

theorem same_decision (E F : Source I) (p : Policy I Y) (d : Nat) (h : I.Node)
    (ok : Agree E F d h) : run E p d h = run F p d h := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    cases e : p h with
    | inl y => simp [run, e]
    | inr a =>
      obtain ⟨eq, rest⟩ := ok a
      simp only [run, e, ← eq]
      exact ih _ rest

def Invariant (E F : Source I) (R : I.Node → Prop) :=
  ∀ h, R h → ∀ a, E h a = F h a ∧ R (I.next h a (E h a))

theorem all_depths {E F : Source I} {R : I.Node → Prop} (step : Invariant E F R)
    (d : Nat) (h : I.Node) (initial : R h) : Agree E F d h := by
  induction d generalizing h with
  | zero => trivial
  | succ d ih =>
    intro a
    obtain ⟨eq, again⟩ := step h initial a
    exact ⟨eq, ih _ again⟩

theorem answer_unique (E : Source I) (p : Policy I Y) {a b : Y}
    (d k : Nat) (h : I.Node) (s : run E p d h = some a) (q : run E p k h = some b) :
    a = b := by
  induction d generalizing k h with
  | zero =>
    cases e : p h with
    | inr _ => simp [run, e] at s
    | inl _ => cases k <;> simp only [run, e, Option.some.injEq] at s q <;> exact s.symm.trans q
  | succ d ih =>
    cases e : p h with
    | inl _ => cases k <;> simp only [run, e, Option.some.injEq] at s q <;> exact s.symm.trans q
    | inr a =>
      cases k with
      | zero => simp [run, e] at q
      | succ k =>
        simp only [run, e] at s q
        exact ih _ _ s q

def Recovers (E : X → Source I) (h : I.Node) (f : X → Y) :=
  ∃ p : Policy I Y, ∀ x, ∃ d, run (E x) p d h = some (f x)

theorem persistent_limit {E : X → Source I} {h : I.Node} {f : X → Y}
    {x y : X} (sep : f x ≠ f y) {R : I.Node → Prop}
    (initial : R h) (step : Invariant (E x) (E y) R) : ¬ Recovers E h f := by
  rintro ⟨p, ok⟩
  obtain ⟨d, doneX⟩ := ok x
  obtain ⟨k, doneY⟩ := ok y
  have eq := same_decision (E x) (E y) p d h (all_depths step d h initial)
  exact sep (answer_unique (E y) p d k h (eq.symm.trans doneX) doneY)

theorem no_finite_certificate {W : Type z} (E : W → Source I) (P : W → Prop)
    (h : I.Node) (actual : W)
    (openFuture : ∀ d, ∃ w, Agree (E actual) (E w) d h ∧ ¬ P w)
    (p : Policy I Bool) (sound : ∀ w d, run (E w) p d h = some true → P w) :
    ∀ d, run (E actual) p d h ≠ some true := by
  intro d yes
  obtain ⟨w, eq, bad⟩ := openFuture d
  exact bad (sound w d ((same_decision _ _ p d h eq).symm.trans yes))

namespace Witness

abbrev History := List (Nat × Option Bool)

abbrev protocol : Interface.{0} where
  Node := History
  Move := fun h => Fin (h.length + 1)
  Reply := fun _ _ => Option Bool
  next := fun h a o => (a.val, o) :: h

abbrev Mode := Option Nat

def source (mode : Mode) (b : Bool) : Source protocol :=
  fun _ a => if mode = some a.val then some b else none

theorem sealed_blind : ¬ Recovers (source none) [] id := by
  apply persistent_limit (x := false) (y := true) (R := fun _ => True)
  · decide
  · trivial
  · exact fun _ _ _ => ⟨rfl, trivial⟩

theorem same_prefix (n d : Nat) (b : Bool) (h : History) (limit : h.length + d ≤ n) :
    Agree (source none b) (source (some n) b) d h := by
  induction d generalizing h with
  | zero => trivial
  | succ d ih =>
    intro a
    have small : a.val < h.length + 1 := a.isLt
    have ne : n ≠ a.val := by omega
    refine ⟨by simp [source, ne], ?_⟩
    apply ih
    change (h.length + 1) + d ≤ n
    omega

def lastReply : History → Option Bool
  | [] => none
  | (_, v) :: _ => v

def askNext {Y : Type} (f : Bool → Y) : Policy protocol Y := fun h =>
  match lastReply h with
  | some b => .inl (f b)
  | none => .inr ⟨h.length, Nat.lt_succ_self _⟩

theorem retrieve {Y : Type} (n k : Nat) (f : Bool → Y) (b : Bool) (h : History)
    (silent : lastReply h = none) (eq : h.length + k = n) :
    run (source (some n) b) (askNext f) (k + 1) h = some (f b) := by
  induction k generalizing h with
  | zero =>
    have yes : n = h.length := by omega
    rw [run]
    simp only [askNext, silent]
    simp [run, askNext, source, yes, protocol, lastReply]
  | succ k ih =>
    have no : n ≠ h.length := by omega
    have rest : ((h.length, none) :: h).length + k = n := by simp; omega
    have ok := ih ((h.length, none) :: h) rfl rest
    rw [run]
    simp only [askNext, silent, source, protocol, Option.some.injEq, no, ↓reduceIte]
    exact ok

theorem eventually_reads {Y : Type} (n : Nat) (f : Bool → Y) :
    Recovers (source (some n)) [] f :=
  ⟨askNext f, fun b => ⟨n + 1, retrieve n n f b [] rfl (Nat.zero_add n)⟩⟩

def exhausted (mode : Mode) : Prop := ¬ Recovers (source mode) [] id

theorem exhausted_iff (m : Mode) : exhausted m ↔ m = none := by
  cases m with
  | none => exact ⟨fun _ => rfl, fun _ => sealed_blind⟩
  | some n => exact ⟨fun h => False.elim (h (eventually_reads n id)), fun h => by cases h⟩

theorem cannot_certify_exhaustion (b : Bool) (p : Policy protocol Bool)
    (sound : ∀ m d, run (source m b) p d [] = some true → exhausted m) :
    ∀ d, run (source none b) p d [] ≠ some true := by
  apply no_finite_certificate (fun m => source m b) exhausted [] none _ p sound
  intro d
  exact ⟨some d, same_prefix d d b [] (by simp), fun bad => bad (eventually_reads d id)⟩

def inspect (D : Nat) : Policy protocol Bool := fun h =>
  match lastReply h with
  | some _ => .inl false
  | none => if h.length < D then .inr ⟨h.length, Nat.lt_succ_self _⟩ else .inl true

theorem inspect_silent (D k : Nat) (b : Bool) (h : History)
    (e : h.length + k = D) (blank : lastReply h = none) :
    run (source none b) (inspect D) k h = some true := by
  induction k generalizing h with
  | zero =>
    have no : ¬ h.length < D := by omega
    simp [run, inspect, blank, no]
  | succ k ih =>
    have allow : h.length < D := by omega
    have rest : ((h.length, none) :: h).length + k = D := by simp; omega
    rw [run]
    simp only [inspect, blank, allow, ↓reduceIte]
    exact ih ((h.length, none) :: h) rest rfl

theorem inspect_live (D n k : Nat) (b : Bool) (h : History)
    (inRange : n < D) (e : h.length + k = n) (blank : lastReply h = none) :
    run (source (some n) b) (inspect D) (k + 1) h = some false := by
  induction k generalizing h with
  | zero =>
    have yes : n = h.length := by omega
    have ok : h.length < D := by omega
    rw [run]
    simp only [inspect, blank, ok, ↓reduceIte]
    simp [run, source, yes, protocol, inspect, lastReply]
  | succ k ih =>
    have no : n ≠ h.length := by omega
    have ok : h.length < D := by omega
    have rest : ((h.length, none) :: h).length + k = n := by simp; omega
    rw [run]
    simp only [inspect, blank, ok, ↓reduceIte, source, protocol, Option.some.injEq, no]
    exact ih ((h.length, none) :: h) rest rfl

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

theorem exhaustion_by_D_iff (A : Nat → Prop) (D : Nat) :
    (∃ p : Policy protocol Bool, Sound A p ∧
      ∀ b, run (source none b) p D [] = some true) ↔
    (∀ n, A n → n < D) := by
  constructor
  · rintro ⟨p, sound, cert⟩ n allowed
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

end Witness
end OpenTerms

/-! ## 2. Witness Tower (`experiments/myasi/Myasi.lean`) -/

namespace Tower

inductive Move where
  | discharge
  | build
  | enlarge
  | refuse
  deriving DecidableEq, Repr

structure Demand where
  previous : Nat
  discharged : Nat
  born : Nat
  discharged_subset : discharged ≤ previous

def nextCount (a : Demand) : Nat :=
  a.previous - a.discharged + a.born

theorem noDecoder {X R A : Type} (q : X → R) (f : X → A) (x y : X)
    (same : q x = q y) (diff : f x ≠ f y) :
    ¬ ∃ dec : R → A, ∀ z, dec (q z) = f z := by
  rintro ⟨dec, hdec⟩
  apply diff
  have hx : dec (q x) = f x := hdec x
  have hy : dec (q y) = f y := hdec y
  rw [← hx, same, hy]

def twoPointBoundary : Int × Int := (-1, 1)

theorem twoPointNotZero : twoPointBoundary ≠ (0, 0) := by decide

def triangleBoundary (c : Int × Int × Int) : Int × Int × Int :=
  let (x, y, w) := c
  (-x + w, x - y, y - w)

theorem triangleBoundaryCancels : triangleBoundary (1, 1, 1) = (0, 0, 0) := rfl

theorem triangleCycleNotZero : ((1, 1, 1) : Int × Int × Int) ≠ (0, 0, 0) := by decide

structure Enlargement where
  k : Nat
  workingSpelling : Bool
  cheaperAllFail : Bool
  positive : 0 < k

theorem noZeroEnlargement (k : Nat) (h : k = 0) : ¬ ∃ e : Enlargement, e.k = k := by
  rintro ⟨e, hk⟩
  have hk0 : 0 < k := hk ▸ e.positive
  omega

structure Receipt where
  move : Move
  before : Bool
  after : Bool
  judgeSameReport : Bool
  splitFiber : Bool

def dischargeAccepted (r : Receipt) : Bool :=
  decide (r.move = Move.discharge) && r.before && !r.after &&
    !(r.judgeSameReport && r.splitFiber)

theorem split_fiber_refused :
    dischargeAccepted ⟨.discharge, true, false, true, true⟩ = false := by
  decide

theorem valid_discharge_accepted :
    dischargeAccepted ⟨.discharge, true, false, true, false⟩ = true := by
  decide

end Tower

/-! ## 3. Exact Finite Quantum Checks (`experiments/qm_reasoner`) -/

namespace QuantumFinite

def swapMat4 (i j : Fin 4) : Int :=
  if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 1 else 0

def matMul4 (A B : Fin 4 → Fin 4 → Int) (i j : Fin 4) : Int :=
  A i ⟨0, by decide⟩ * B ⟨0, by decide⟩ j +
  A i ⟨1, by decide⟩ * B ⟨1, by decide⟩ j +
  A i ⟨2, by decide⟩ * B ⟨2, by decide⟩ j +
  A i ⟨3, by decide⟩ * B ⟨3, by decide⟩ j

def ruleLap4 (r : Fin 4 → Fin 4 → Int) (i j : Fin 4) : Int :=
  matMul4 r r i j - r i j

theorem swapMat4_tripotent :
    ∀ i j : Fin 4, matMul4 (matMul4 swapMat4 swapMat4) swapMat4 i j = swapMat4 i j := by
  decide

theorem swapMat4_laplacian_twice :
    ∀ i j : Fin 4, matMul4 (ruleLap4 swapMat4) (ruleLap4 swapMat4) i j = 2 * ruleLap4 swapMat4 i j := by
  decide

def pathSwap01 (i j : Fin 3) : Int :=
  if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 1 else 0

def pathSwap12 (i j : Fin 3) : Int :=
  if (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) then 1 else 0

def matMul3 (A B : Fin 3 → Fin 3 → Int) (i j : Fin 3) : Int :=
  A i ⟨0, by decide⟩ * B ⟨0, by decide⟩ j +
  A i ⟨1, by decide⟩ * B ⟨1, by decide⟩ j +
  A i ⟨2, by decide⟩ * B ⟨2, by decide⟩ j

def pathLap3 (i j : Fin 3) : Int :=
  (matMul3 pathSwap01 pathSwap01 i j - pathSwap01 i j) +
  (matMul3 pathSwap12 pathSwap12 i j - pathSwap12 i j)

theorem pathLap3_constant_zero :
    ∀ i : Fin 3, pathLap3 i ⟨0, by decide⟩ + pathLap3 i ⟨1, by decide⟩ + pathLap3 i ⟨2, by decide⟩ = 0 := by
  decide

theorem maxent_bloch_nonneg (z : Int) (hlo : (-1 : Int) ≤ z) (hhi : z ≤ 1) :
    0 ≤ 1 + z ∧ 0 ≤ 1 - z ∧ (1 + z) + (1 - z) = 2 := by
  have h1 : 0 ≤ 1 + z := by
    have hs := Int.add_le_add_left hlo 1
    exact hs
  have h2 : 0 ≤ 1 - z := Int.sub_nonneg.mpr hhi
  have hsum : (1 + z) + (1 - z) = 2 := by
    rw [Int.sub_eq_add_neg, Int.add_assoc, ← Int.add_assoc z 1 (-z),
        Int.add_comm z 1, Int.add_assoc 1 z (-z), Int.add_right_neg, Int.add_zero]
    decide
  exact ⟨h1, h2, hsum⟩

end QuantumFinite

/-! ## 4. Woland Single-Variant Authority Firewall (`experiments/woland_swarm`) -/

namespace Firewall

inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr

structure IntegratedReceipt where
  authority : AuthorityEffect
  authorized : Bool
  towerAccepted : Bool
  tripotentOk : Bool
  deriving DecidableEq, Repr

def verifyReceipt (r : IntegratedReceipt) : Bool :=
  (r.authority == .none) && !r.authorized && r.towerAccepted && r.tripotentOk

theorem receipt_never_authorizes (r : IntegratedReceipt) (h : verifyReceipt r = true) :
    r.authority = .none ∧ r.authorized = false := by
  unfold verifyReceipt at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  cases r.authority
  exact ⟨rfl, h.1.1.2⟩

theorem sample_receipt_passes :
    verifyReceipt { authority := .none, authorized := false, towerAccepted := true, tripotentOk := true } = true := by
  decide

end Firewall

end ZeroAsi

/-! ## Axiom Audit -/

#print axioms ZeroAsi.OpenTerms.same_decision
#print axioms ZeroAsi.OpenTerms.persistent_limit
#print axioms ZeroAsi.OpenTerms.no_finite_certificate
#print axioms ZeroAsi.OpenTerms.Witness.sealed_blind
#print axioms ZeroAsi.OpenTerms.Witness.cannot_certify_exhaustion
#print axioms ZeroAsi.OpenTerms.Witness.exhaustion_by_D_iff
#print axioms ZeroAsi.Tower.noDecoder
#print axioms ZeroAsi.Tower.noZeroEnlargement
#print axioms ZeroAsi.Tower.split_fiber_refused
#print axioms ZeroAsi.Tower.valid_discharge_accepted
#print axioms ZeroAsi.QuantumFinite.swapMat4_tripotent
#print axioms ZeroAsi.QuantumFinite.swapMat4_laplacian_twice
#print axioms ZeroAsi.QuantumFinite.pathLap3_constant_zero
#print axioms ZeroAsi.QuantumFinite.maxent_bloch_nonneg
#print axioms ZeroAsi.Firewall.receipt_never_authorizes
#print axioms ZeroAsi.Firewall.sample_receipt_passes
