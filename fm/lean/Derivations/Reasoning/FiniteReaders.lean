import Lean

namespace Reasoning.AgentFour.FiniteReaders

-- OWE-6042
def chainEdges := [(0,1),(1,2),(2,3)]
def ringEdges := chainEdges ++ [(0,3)]
/-- The occupation-order sign for a hop counts occupied sites strictly between its ends. -/
def hopSign (occupied : Nat → Bool) (u v : Nat) : Int :=
  (-1)^((List.range v).countP (fun j => decide (u < j) && occupied j))

theorem closing_bond :
    (0,3) ∉ chainEdges ∧ (0,3) ∈ ringEdges ∧
    hopSign (· == 1) 0 3 = -1 ∧ hopSign (fun _ => false) 0 3 = 1 ∧
    (∀ occ, hopSign occ 0 1 = 1) := by
  exact ⟨by decide,by decide,rfl,rfl,fun _ => rfl⟩

-- OWE-6070
/-- Inversion on the probability interval. For independent trials f(p)=(1-p)^n.
    Its value at u=1-0.05^(1/n) is 0.05 for n>0. -/
theorem invert_zero_failures (f : Rat → Rat) (u : Rat)
    (strict : ∀ x y, (0:Rat) ≤ x → x < y → y ≤ 1 → f y < f x)
    (lower : 0 ≤ u) (upper : u ≤ 1) (tail : f u = 1/20) :
    (∀ p, 0 ≤ p → p ≤ 1 → (1/20 ≤ f p ↔ p ≤ u)) ∧
    ((1/2:Rat) ≠ (1/2)*(1/2)) := by
  refine ⟨?_,by decide +kernel⟩
  intro p hp h1
  constructor
  · intro h; apply Rat.not_lt.mp; intro hlt; have := strict u p lower hlt h1; grind
  · intro h
    by_cases eq : p = u
    · grind
    · have hlt : p < u := by grind
      have := strict p u hp hlt upper; grind

/-- Independence multiplies the per-trial no-failure probabilities. A common
    Bernoulli bit instead has the same no-failure probability at every trial. -/
theorem independent_tail (n : Nat) (x y : Rat) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    (1-y)^(n+1) < (1-x)^(n+1) := by
  have base : 1-y < 1-x := by grind
  have pos : 0 < 1-x := by grind
  have nn : 0 ≤ 1-y := by grind
  induction n with
  | zero => simpa [Rat.pow_one] using base
  | succ n ih =>
    have hp := Rat.pow_pos (n := n+1) pos
    have lo := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt ih) nn
    have hi := Rat.mul_lt_mul_of_pos_left base hp
    rw [Rat.pow_succ (1-y) (n+1),Rat.pow_succ (1-x) (n+1)]
    grind

def triggers (bits : List (Bool × Bool)) :=
  bits.countP (fun b => b.1 && !b.2)
def score (a b : Nat) : Rat := (a : Rat) / (b : Rat)
def unlabelled (matchCount : Nat) : Rat := if matchCount = 0 then 0 else 1

-- OWE-6073
theorem toxicity_denominators :
    let r := [(true,false),(true,true),(true,true),(false,false),(false,false),(false,false)]
    score (triggers r) r.length = 1/6 ∧ score (triggers r) (r.countP Prod.fst) = 1/3 ∧
    ¬ (1/5 : Rat) ≤ 1/6 ∧ (1/5 : Rat) ≤ score 1 5 ∧
    ∀ n, unlabelled n = 0 ∨ unlabelled n = 1 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro n; cases n <;> simp [unlabelled]

def readCtx (c : Bool) (d : Nat) : Bool :=
  -- The only admitted tuple is (0,0). The contexts are (_,_) and (_,0).
  (d,if c then 0 else d) == (0,0)
def parity (cs : List Bool) (d : Nat) := cs.foldl (fun acc ctx => acc ^^ readCtx ctx d) false
def blocks (cs : List Bool) := (([0,1].map (parity cs)).eraseDups).length

-- OWE-6227
theorem parity_blocks : blocks [false] = 2 ∧ blocks [false,true] = 1 := by decide

def twist (k : Nat) := List.range k ++ [k,k+1] ++ List.range k ++ [k+2,k+3]
def windows (k : Nat) (xs : List Nat) :=
  (List.range (xs.length-k)).map (fun i => ((xs.drop i).take k,xs[i+k]!))
def functional (k : Nat) (xs : List Nat) := (windows k xs).all fun a =>
  (windows k xs).all fun b => a.1 != b.1 || a.2 == b.2

-- OWE-6238
theorem twist_depths : [1,2,3,4,5].all (fun k =>
    !functional k (twist k) && functional (k+1) (twist k)) = true := by decide +kernel

-- OWE-6295
theorem constant_controls (renames : List (A → A)) (controls : List (A → Bool))
    (included : (fun _ => false) ∈ controls) :
    ¬ (∀ c ∈ controls, ∃ r ∈ renames, ∃ x, c (r x) ≠ c x) := by
  intro h
  obtain ⟨_,_,_,hbad⟩ := h _ included
  exact hbad rfl

-- OWE-6325
theorem standard_beq (n : Nat) : (n == n) = true := beq_self_eq_true n

theorem direct_beq (n : Nat) : (n == n) = true := by
  change decide (n = n) = true
  exact decide_eq_true rfl

open Lean Elab Term in
elab "beqDependencies%" : term => do
  let a ← collectAxioms `Reasoning.AgentFour.FiniteReaders.standard_beq
  let b ← collectAxioms `Reasoning.AgentFour.FiniteReaders.direct_beq
  return toExpr (a.contains ``Classical.choice, b.isEmpty)

theorem beq_dependency_comparison : beqDependencies% = (true,true) := rfl

def zeroRel (P : Prop) (a b : Bool) := a=b ∨ P

-- OWE-6326
theorem flag_decision (P : Prop) : (zeroRel P false true ↔ P) ∧
    (Nonempty (Decidable (zeroRel P false true)) → Nonempty (Decidable P)) := by
  have h : zeroRel P false true ↔ P := by simp [zeroRel]
  refine ⟨h,?_⟩
  rintro ⟨d⟩
  cases d with
  | isTrue yes => exact ⟨isTrue (h.mp yes)⟩
  | isFalse no => exact ⟨isFalse (fun p => no (h.mpr p))⟩

-- OWE-6394
theorem matched_speed (exp : Rat → Rat) (atZero : exp 0 = 1) :
    let exponent : Rat := -1*(1-1*1)
    exponent = 0 ∧ min 1 ((1/4)*exp exponent) = 1/4 ∧
    (1/4:Rat) ≠ 0 ∧ (1/4:Rat) ≠ 1 := by
  have h : (-1*(1-1*1):Rat) = 0 := by decide +kernel
  dsimp only
  rw [h,atZero]
  decide +kernel

end Reasoning.AgentFour.FiniteReaders
