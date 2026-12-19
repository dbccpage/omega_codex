import One.«1.1.Aleph»
import One.«1.3.ComponentBoundary»

/-!
Results from experiments/900_one_aleph at 395c1de8d751958fd5c16469ba780f7f1ac3b0d3.
The paper gives the source map. All carriers, operations and policies are supplied.
-/
set_option autoImplicit false

namespace One.Kernel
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

end One.Kernel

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
    (r : X → Bool) (hp : One.Kernel.FiberConstant r p)
    (hq : One.Kernel.FiberConstant r q) : False := by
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
    ¬ One.Kernel.Factors Decision.certified Decision.permitted :=
  One.Kernel.O_blocks_factors (a := ⟨true,false⟩) (b := ⟨true,true⟩) ⟨rfl, by decide⟩

end Aleph.Models
