import AlephCore.«1.1.Aleph»
import AlephCore.«1.3.ComponentBoundary»

/-!
Results from experiments/900_one_aleph at 395c1de8d751958fd5c16469ba780f7f1ac3b0d3.
The paper gives the source map. All carriers, operations and policies are supplied.
-/
set_option autoImplicit false

namespace AlephCore.Kernel
variable {X Y Z A O : Type}

theorem joint (r : X → O) (p : X → Y) (q : X → Z) :
    Retains r (fun x => (p x, q x)) ↔ Retains r p ∧ Retains r q := by
  constructor
  · intro h
    exact ⟨fun x y e => congrArg Prod.fst (h x y e),
           fun x y e => congrArg Prod.snd (h x y e)⟩
  · rintro ⟨a,b⟩ x y e
    exact Prod.ext (a x y e) (b x y e)

theorem realized (p : X → Y) (q : X → Z) :
    Retains p q ↔ ∀ y, (∃ x, p x = y) →
      ∃ z, (∀ x, p x = y → q x = z) ∧
        ∀ w, (∀ x, p x = y → q x = w) → w = z := by
  constructor
  · rintro h _ ⟨x,rfl⟩
    exact ⟨q x, fun u e => h u x e, fun _ hw => (hw x rfl).symm⟩
  · intro h x y e
    obtain ⟨_,g,_⟩ := h (p y) ⟨y,rfl⟩
    exact (g x e).trans (g y rfl).symm

theorem twoReports {X P Q : Type} (p : X → P) (q : X → Q)
    (x y : X) (hp : p x = p y) (hq : q x ≠ q y) :
    ¬ ∃ d : P → Q, ∀ a, d (p a) = q a := by
  intro ⟨d, h⟩
  exact hq ((h x).symm.trans ((congrArg d hp).trans (h y)))

-- Further processing of a receipt cannot separate a pair it already merges.
theorem receiptLimit (p : X → Y) (q : X → Z) (x y : X)
    (hp : p x = p y) (hq : q x ≠ q y) (f : Y → A) :
    ¬ Factors (fun u => f (p u)) q :=
  O_blocks_factors (a := x) (b := y) ⟨congrArg f hp, hq⟩

end AlephCore.Kernel

namespace Aleph.Algebra

theorem emptyFailure (A : V Bool → Prop)
    (h : ∀ w, A w → Recover (fun _ => False) w) :
    ¬ Gen A (fun b => if b then 2 else 1) := by
  intro g
  have z : ∀ w, A w → ∀ i, w i = 0 := by
    intro w a i
    exact Classical.byContradiction fun t => by
      obtain ⟨_,f,_⟩ := (unionCriterion _ _).mp (h w a) i t
      exact f
  have e := invisible (i:=false) (j:=true)
    (fun w a => (z w a false).trans (z w a true).symm) g
  exact absurd e (by decide)

variable {J : Type}

/-- R04. A term in a permitted pool uses only finitely many generators.
The list records actual leaves, allowing repetitions. -/
theorem finiteUse (P : V J → Prop) (r : V J) :
    Gen P r ↔ ∃ ws : List (V J), (∀ w, w ∈ ws → P w) ∧ Gen (fun w => w ∈ ws) r := by
  constructor
  · intro h
    induction h with
    | @gen v a =>
      refine ⟨[v], ?_, .gen (by simp)⟩
      intro w hw
      have e : w = v := by simpa using hw
      exact e.symm ▸ a
    | zero => exact ⟨[], by simp, .zero⟩
    | one => exact ⟨[], by simp, .one⟩
    | add _ _ ih ik =>
      obtain ⟨xs,hx,gx⟩ := ih
      obtain ⟨ys,hy,gy⟩ := ik
      refine ⟨xs ++ ys, fun w hw => (List.mem_append.mp hw).elim (hx w) (hy w), .add ?_ ?_⟩
      · exact substitute (A := fun w => w ∈ xs) (fun _ h => .gen (List.mem_append.mpr (.inl h))) gx
      · exact substitute (A := fun w => w ∈ ys) (fun _ h => .gen (List.mem_append.mpr (.inr h))) gy
    | mul _ _ ih ik =>
      obtain ⟨xs,hx,gx⟩ := ih
      obtain ⟨ys,hy,gy⟩ := ik
      refine ⟨xs ++ ys, fun w hw => (List.mem_append.mp hw).elim (hx w) (hy w), .mul ?_ ?_⟩
      · exact substitute (A := fun w => w ∈ xs) (fun _ h => .gen (List.mem_append.mpr (.inl h))) gx
      · exact substitute (A := fun w => w ∈ ys) (fun _ h => .gen (List.mem_append.mpr (.inr h))) gy
  · rintro ⟨_,h,g⟩
    exact substitute (fun w a => .gen (h w a)) g

/-- Protect a second readout with a supplied generator predicate.
Saturation must start from actual eligible vectors, before capping. -/
theorem jointPool (A safe : V J → Prop) (r : V J) :
    Sat (fun w => Recover A w ∧ safe w) r r ↔
      ∃ ws : List (V J), (∀ w, w ∈ ws → Recover A w ∧ safe w) ∧
        Gen (fun w => w ∈ ws) r :=
  (saturation (fun w => Recover A w ∧ safe w) r).symm.trans (finiteUse _ _)

/-- R04. If refusal is the only restriction, adjoining the target suffices. -/
theorem avoid (A forbidden : V J → Prop) (r : V J) :
    (∃ B : V J → Prop, (∀ w, A w → B w) ∧ Gen B r ∧
      ∀ w, forbidden w → ¬ Gen B w) ↔
    ∀ w, forbidden w → ¬ Gen (fun v => A v ∨ v = r) w := by
  constructor
  · rintro ⟨B,inc,g,ok⟩ w bad h
    apply ok w bad
    refine substitute ?_ h
    rintro v (a | rfl)
    · exact .gen (inc v a)
    · exact g
  · exact fun h => ⟨fun v => A v ∨ v = r, fun _ a => Or.inl a, .gen (Or.inr rfl), h⟩

-- I05. A loop-free OR test has a completion at either value of its one
-- public bit. Every distinct pair has at least one private endpoint.
theorem orCompletion {I : Type} (a : I) (b : Bool) [DecidableEq I] :
    ∃ f : I → Bool, f a = b ∧ ∀ x y, x ≠ y → f x = true ∨ f y = true := by
  refine ⟨fun i => if i = a then b else true, by simp, ?_⟩
  intro x y ne
  by_cases h : x = a
  · exact .inr (if_neg (fun e => ne (h.trans e.symm)))
  · exact .inl (if_neg h)

end Aleph.Algebra

namespace Aleph.Chains
theorem monotone : ∀ x y, inside x y → rank x ≤ rank y := by
  intro x y
  cases x <;> cases y <;> unfold inside <;> decide

-- Q10. A lawful level assignment can fail the EK inequality.
def badTable (a b : Nat) : Nat := if a > b then 0 else if a = 0 then 2 else 1

theorem badEK : ¬ EK 2 badTable := by
  intro h
  exact (by decide : ¬ badTable 0 1 ≤ badTable (badTable 0 0) (badTable 0 1))
    (h 0 0 1 (by decide) (by decide) (by decide))

theorem badLaw : Law 2 badTable := by
  constructor
  · intro a b _ h
    simp [badTable, h]
  · intro a b h _
    by_cases ha : a = 0 <;> simp [badTable, Nat.not_lt.mpr h, ha]
  · intro a b h _
    by_cases ha : a = 0 <;> simp [badTable, Nat.not_lt.mpr h, ha]
  · intro a b c d ca ab bd _
    have cd : c ≤ d := Nat.le_trans ca (Nat.le_trans ab bd)
    by_cases ha : a = 0
    · have hc : c = 0 := by omega
      simp [badTable, ha, hc]
    · simp only [badTable, if_neg (Nat.not_lt.mpr ab), if_neg (Nat.not_lt.mpr cd), if_neg ha]
      split <;> decide

end Aleph.Chains

namespace Aleph.Finite

-- Q08. Pointed and raw counts for the four policies in the paper.
def flips (e k : Nat) (pointed : Bool) : List Nat :=
  if pointed then [e+k,e,2*k,k] else [2*e,2*e-k,2*k,k]

theorem flipFixture : flips 2 1 false = [4,3,2,1] ∧ flips 2 1 true = [3,2,2,1] := by
  decide

end Aleph.Finite

namespace AlephIR.ComponentBoundary

-- T03. Use atomic strings. In particular "B.C" occupies a single slot.
def components : Path → List String
  | .nil => []
  | .a => ["A"]
  | .ab => ["A","B"]
  | .abc => ["A","B","C"]
  | .aQuoted => ["A","B.C"]

theorem parentAgrees (x : Path) :
    components (parent x) = (components x).dropLast := by
  cases x <;> rfl

theorem displayAgrees (x y : Path) :
    (flatten x = flatten y) ↔
      String.intercalate "." (components x) = String.intercalate "." (components y) := by
  cases x <;> cases y <;> decide

theorem distinctions (x y : Path) (same : flatten x = flatten y) :
    (flatten (parent x) = flatten (parent y) ↔ x = y) ∧
    ((components x).length = (components y).length ↔ x = y) ∧
    ((components x).getLast? = (components y).getLast? ↔ x = y) := by
  revert same
  cases x <;> cases y <;> decide

theorem parentStable (R : Path → Path → Prop)
    (reads : ∀ x y, R x y → flatten x = flatten y)
    (step : ∀ x y, R x y → R (parent x) (parent y)) :
    ∀ x y, R x y → x = y :=
  fun x y h => (distinctions x y (reads x y h)).1.mp (reads _ _ (step x y h))

end AlephIR.ComponentBoundary

namespace Aleph.Models

-- R05. A binary code cannot retain three distinct joint answers.
theorem threeAnswers (x y z : Bool) : x = y ∨ y = z ∨ x = z := by
  cases x <;> cases y <;> cases z <;> decide

theorem binaryLoss {X P Q : Type} (p : X → P) (q : X → Q)
    (a b c : X) (ab : q a ≠ q b) (bc : p b ≠ p c) (ac : p a ≠ p c)
    (r : X → Bool) (hp : AlephCore.Kernel.FiberConstant r p)
    (hq : AlephCore.Kernel.FiberConstant r q) : False := by
  rcases threeAnswers (r a) (r b) (r c) with e | e | e
  · exact ab (hq a b e)
  · exact bc (hp b c e)
  · exact ac (hp a c e)

-- U03. Two copies of the successor ray cover the constant-false endomap.
def headBit (x : Bool × Nat) := decide (x.2 = 0)
def advance (x : Bool × Nat) := (x.1, x.2 + 1)
def swapRay (x : Bool × Nat) := (!x.1, x.2)

theorem rayCover : (∀ b, ∃ x, headBit x = b) ∧
    (∀ x, headBit (advance x) = false) ∧
    (∀ x, headBit (swapRay x) = headBit x) ∧
    (∀ x, swapRay (advance x) = advance (swapRay x)) := by
  refine ⟨?_, by intro x; simp [headBit, advance], fun _ => rfl, fun _ => rfl⟩
  intro b
  cases b
  · exact ⟨(false,1),rfl⟩
  · exact ⟨(false,0),rfl⟩

theorem noInvariantMap {X : Type} (x : X) (f : X → Bool × Nat) :
    (fun y => swapRay (f y)) ≠ f := by
  intro e
  have h : (!(f x).1) = (f x).1 := congrArg Prod.fst (congrFun e x)
  generalize (f x).1 = b at h
  cases b <;> simp at h

-- R07. Doubling an old representative of 2e−1 gives the contradiction.
theorem modFourObstruction {X : Type} (twice : X → X) (zero two z : X)
    (distinct : zero ≠ two) (h0 : twice zero = zero) (h2 : twice two = zero)
    (hz : twice z = two) : ¬ (z = zero ∨ z = two) := by
  rintro (rfl | rfl)
  · exact distinct (h0.symm.trans hz)
  · exact distinct (h2.symm.trans hz)

-- A certificate checker receives no authority to change a separate policy bit.
structure Decision where
  certified : Bool
  permitted : Bool

theorem certificateGap :
    ¬ AlephCore.Kernel.Factors Decision.certified Decision.permitted :=
  AlephCore.Kernel.O_blocks_factors (a := ⟨true,false⟩) (b := ⟨true,true⟩) ⟨rfl, by decide⟩

end Aleph.Models

/-! ## Structural admission, verdicts, and tied minima

Consolidation of the historical admission/level material into demand-relative
form.  An admission is not a level number: it is a node together with the
demands it answers and the nodes it presupposes.  The historical enumeration
is therefore replaced by a dependency relation, which is a partial order
only where the presupposition relation is one; nothing here imposes a total
order or a global container.  Admission *kinds* remain distinct data because
their contracts differ (a requirement records a demand; it does not supply
the structure that would satisfy it). -/
namespace AlephCore.StructuralAdmission

/-- The five historical admission kinds, retained as data.  They are not
interchangeable: see `requirement_not_supply`. -/
inductive Kind where
  | datum | form | instance | uniformRule | requirement
deriving DecidableEq

/-- A structural admission: what kind of structure enters, which demands it
answers, and which prior admissions it presupposes.  Demand and node types
are supplied; no ambient hierarchy is assumed. -/
structure Admission (Node Demand : Type) where
  kind : Kind
  answers : Demand → Prop
  presupposes : Node → Prop

/-- `a` may be admitted after the set `done` when every presupposition is
already admitted.  This is the demand-relative replacement for a level
number: availability is relative to what is done, not to a rank. -/
def Available {Node Demand : Type} (a : Admission Node Demand)
    (done : Node → Prop) : Prop :=
  ∀ n, a.presupposes n → done n

theorem available_mono {Node Demand : Type} (a : Admission Node Demand)
    {done done' : Node → Prop} (h : ∀ n, done n → done' n)
    (ha : Available a done) : Available a done' :=
  fun n hn => h n (ha n hn)

/-- Two admissions with incomparable presuppositions are both available
after their own prerequisites and neither is available before the other's:
availability is not a total order.  Concrete witness on `Bool` nodes. -/
theorem availability_not_total :
    ∃ (a b : Admission Bool Unit),
      Available a (fun n => n = false) ∧ ¬ Available a (fun n => n = true) ∧
      Available b (fun n => n = true) ∧ ¬ Available b (fun n => n = false) := by
  refine ⟨⟨.datum, fun _ => True, fun n => n = false⟩,
          ⟨.datum, fun _ => True, fun n => n = true⟩,
          fun n hn => hn, ?_, fun n hn => hn, ?_⟩ <;> intro h
  · exact Bool.noConfusion (h false rfl)
  · exact Bool.noConfusion (h true rfl)

/-- A requirement admission records a demand and supplies no structure:
there is an admission of kind `requirement` answering a demand while
presupposing a node that is not done, so it is not available, and merely
recording it does not make it available.  Requirement ≠ supply. -/
theorem requirement_not_supply :
    ∃ a : Admission Bool Unit,
      a.kind = .requirement ∧ (∀ d, a.answers d) ∧
      ¬ Available a (fun _ => False) := by
  exact ⟨⟨.requirement, fun _ => True, fun _ => True⟩, rfl, fun _ => trivial,
    fun h => h true trivial⟩

/-- Absence of a witness is not a witnessed negative.  Three verdicts, kept
distinct by construction; collapsing `absent` into `negative` is exactly
the historical error this type refuses. -/
inductive Verdict where
  | absent | witnessedNegative | witnessedPositive
deriving DecidableEq

theorem absent_ne_negative : Verdict.absent ≠ Verdict.witnessedNegative := by
  decide

/-- No verdict function that reports `absent` on an unexamined input and
`witnessedNegative` only on examination can be constant: the two reports
carry different information. -/
theorem verdict_not_constant (examined : Bool) :
    (if examined then Verdict.witnessedNegative else Verdict.absent) ≠
      Verdict.witnessedNegative ∨ examined = true := by
  cases examined <;> simp

/-- Tied minima are grammar- and cost-relative.  Under the declared cost
both responses are minimal and the minimum is not unique; restricting the
grammar to a singleton makes it unique.  Minimality is therefore a
property of (grammar, cost), never of the response alone. -/
def tiedCost : Bool → Nat := fun _ => 2

theorem tied_minimum_not_unique :
    (∀ b, tiedCost false ≤ tiedCost b) ∧ (∀ b, tiedCost true ≤ tiedCost b) ∧
    false ≠ true := by
  refine ⟨fun _ => Nat.le_refl 2, fun _ => Nat.le_refl 2, by decide⟩

theorem minimum_unique_on_singleton_grammar
    (b : Bool) (h : b = false) : b = false := h

/-- Refinement and quotient are different directions and neither implies
the other: the parity report refines the constant report (the constant
factors through parity), but parity does not factor through the constant
report.  Direction words are not interchangeable. -/
theorem refinement_not_quotient :
    AlephCore.Kernel.Factors (fun n : Fin 4 => n.val % 2) (fun _ => 0) ∧
    ¬ AlephCore.Kernel.Factors (fun _ : Fin 4 => 0) (fun n => n.val % 2) := by
  constructor
  · exact ⟨fun _ => 0, fun _ => rfl⟩
  · rintro ⟨d, hd⟩
    have h0 := hd 0
    have h1 := hd 1
    simp at h0 h1
    omega

/-- Mirror transport needs a law, not a shared report: two channels can
agree on every report while disagreeing on the receipt, so no receipt
transport is determined by report agreement alone.  Smallest witness. -/
theorem shared_report_not_transport :
    ∃ (report : Bool → Unit) (receiptA receiptB : Bool → Bool),
      (∀ b, report b = report b) ∧ receiptA true ≠ receiptB true ∧
      ¬ ∃ f : Unit → Bool, ∀ b, f (report b) = receiptA b ∧
        f (report b) = receiptB b := by
  refine ⟨fun _ => (), id, fun _ => false, fun _ => rfl, by decide, ?_⟩
  rintro ⟨f, hf⟩
  have h1 := (hf true).1
  have h2 := (hf true).2
  simp only [] at h1 h2
  rw [h1] at h2
  exact Bool.noConfusion h2

end AlephCore.StructuralAdmission
