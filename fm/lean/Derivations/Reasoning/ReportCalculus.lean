import Std

namespace Reasoning.AgentFour.ReportCalculus

-- OWE-4994
/-- An internally consistent chain remains consistent at every prefix.
    Pinning length and tip gives an external completeness condition. -/
def Valid (step : S → S → Prop) (tip : S) : List S → Prop
  | [] => True
  | x :: xs => step tip x ∧ Valid step x xs

theorem prefix_integrity (step : S → S → Prop) (tip : S) (xs ys : List S) :
    (Valid step tip (xs ++ ys) → Valid step tip xs) ∧
    (ys ≠ [] → xs.length ≠ (xs ++ ys).length) := by
  constructor
  · induction xs generalizing tip with
    | nil => exact fun _ => trivial
    | cons x xs ih => exact fun h => ⟨h.1, ih x h.2⟩
  · cases ys <;> simp

/-- The endpoint of a truncated history must also match the independent tip. -/
theorem anchor_distinguishes (xs ys : List S) (tip : S)
    (full : (xs ++ ys).getLast? = some tip) (different : xs.getLast? ≠ (xs ++ ys).getLast?) :
    xs.getLast? ≠ some tip := full ▸ different

def peak : List Nat → Nat := List.foldr max 0
def deletePeak (xs : List Nat) := xs.erase (peak xs)
def topTwo (xs : List Nat) := (peak xs,peak (deletePeak xs))

-- OWE-6001
theorem runner_up :
    peak [10,9] = peak [10,2] ∧ peak (deletePeak [10,9]) = 9 ∧
    peak (deletePeak [10,2]) = 2 ∧
    ∀ xs ys, topTwo xs = topTwo ys → peak (deletePeak xs) = peak (deletePeak ys) :=
  ⟨rfl,rfl,rfl,fun _ _ h => congrArg Prod.snd h⟩

-- OWE-6003
theorem small_parameter (a C : Rat) (h : ∀ g : Rat, 0 < g → a ≤ C*(g*g)) : a ≤ 0 := by
  apply Rat.not_lt.mp
  intro ha
  have atOne := h 1 (by decide +kernel)
  have hC : 0 < C := by grind
  have hD : 0 < 2*C := by grind
  let g := a/(2*C)
  have hg : 0 < g := (Rat.lt_div_iff hD).2 (by grind)
  have hle : g < 1 := (Rat.div_lt_iff hD).2 (by grind)
  have cancel : g*(2*C) = a := Rat.div_mul_cancel (by grind)
  have hCg : 0 < C*g := Rat.mul_pos hC hg
  have bound := Rat.mul_lt_mul_of_pos_left hle hCg
  have low := h g hg
  grind

structure TerminalizerEvidence where
  source : String
  judgment : String
  terminal : Bool

-- OWE-6016
theorem evidence_inhabited : ¬ (TerminalizerEvidence → False) := fun h => h ⟨"","",false⟩

def policyRatio (phi gamma eps : Rat) := if phi ≤ eps ∧ gamma ≤ eps then 0 else gamma/phi

-- OWE-6024
theorem policy_ratio_zero :
    policyRatio (1/4000) (1/2000) (1/1000) = 0 ∧ (1/2000 : Rat)/(1/4000) = 2 ∧
    policyRatio (1/4000) (1/2000) (1/1000) ≤ 1 ∧ ¬ ((1/2000 : Rat)/(1/4000) ≤ 1) := by decide +kernel

def edgeCost (t a b : Rat) := max (t-(b-a)) ((b-a)-t)

-- OWE-6026
theorem edge_residual (t : Rat) :
    edgeCost t 0 t = 0 ∧ (∀ a b, 0 ≤ edgeCost t a b) ∧
    (([] : List Rat).sum = 0) ∧
    (∀ cap : Rat, ∃ w : Rat, cap < w ∧ edgeCost w 0 w = 0) := by
  have fits (w : Rat) : edgeCost w 0 w = 0 := by unfold edgeCost; grind
  refine ⟨fits t,?_,rfl,fun cap => ⟨cap+1,by grind,fits _⟩⟩
  intro a b
  unfold edgeCost; grind

def diffs (a b c : Rat) := (b-a,c-b,a-c)

-- OWE-6029
theorem changing_reports (a b c : Rat) :
    (∃ x y z, diffs a b c = diffs x y z) ∧ ¬ (∃ x y z, diffs x y z = (1,1,1)) := by
  refine ⟨⟨a,b,c,rfl⟩,?_⟩
  rintro ⟨x,y,z,h⟩
  simp [diffs,Prod.mk.injEq] at h
  grind

def dyadic : Nat → Rat
  | 0 => 1
  | t+1 => dyadic t / 2

-- OWE-6030
theorem infinite_descent (t : Nat) : 0 < dyadic t ∧ dyadic (t+1) < dyadic t := by
  have positive : ∀ k, 0 < dyadic k := by
    intro k
    induction k with
    | zero => decide +kernel
    | succ k ih => exact (Rat.lt_div_iff (by decide +kernel : (0:Rat)<2)).2 (by grind)
  refine ⟨positive t,(Rat.div_lt_iff (by decide +kernel : (0:Rat)<2)).2 ?_⟩
  have := positive t; grind

def bits (a b c : Bool) := (a ^^ b,b ^^ c,c ^^ a)

-- OWE-6031
theorem parity_obstructions : (∀ a : Bool, a ^^ a ≠ true) ∧
    bits false true false = (true,true,false) ∧ ∀ a b c, bits a b c ≠ (true,true,true) := by decide

-- OWE-6035
theorem oriented_residual :
    let p := diffs 0 (1/3) (2/3)
    let s := (-p.1,-p.2.1,-p.2.2)
    s ≠ p ∧ s.1+s.2.1+s.2.2 = 0 ∧ (1/3-s.1)+(1/3-s.2.1)+(1/3-s.2.2) = 1 := by decide +kernel

-- OWE-6043
def lex3 (u v : Nat × Nat × Nat) := u.1 < v.1 ∨ u.1 = v.1 ∧
  (u.2.1 < v.2.1 ∨ u.2.1 = v.2.1 ∧ u.2.2 < v.2.2)

theorem lex_active : lex3 (0,0,0) (0,0,1) := Or.inr ⟨rfl,Or.inr ⟨rfl,by decide⟩⟩

def absQ (x : Rat) := if x < 0 then -x else x
def weightedCost (x y z : Rat) :=
  absQ (1-(y-x)) + 2*absQ (1-(z-y)) + 3*absQ (1-(x-z))

-- OWE-6072
theorem weighted_triangle :
    weightedCost 0 (-2) (-1) = 3 ∧ (∀ x y z, 3 ≤ weightedCost x y z) ∧
    (((-2: Rat)-0,(-1:Rat)-(-2),(0:Rat)-(-1)) = (-2,1,1)) := by
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  intro x y z
  have bound (r : Rat) : r ≤ absQ r ∧ 0 ≤ absQ r := by
    unfold absQ; split <;> grind
  have := bound (1-(y-x))
  have := bound (1-(z-y))
  have := bound (1-(x-z))
  unfold weightedCost
  grind

-- OWE-6094
theorem prefix_order :
    (∃ x1 : Bool, ∀ x2 : Bool, ∃ x3 : Bool, ∀ x4 : Bool, ∃ x5 : Bool,
      x3 = x2 ∧ x5 = x4 ∧ x1 = false) ∧
    ¬ (∃ x1 x3 : Bool, ∀ x2 x4 : Bool, ∃ x5 : Bool, x3 = x2 ∧ x5 = x4 ∧ x1 = false) := by decide

-- OWE-6103
theorem supplied_preimage (d : B → Z) (boundary : Z → A) (zero : A)
    (chain : ∀ b, boundary (d b) = zero) (beta : B) :
    (∃ b, d b = d beta) ∧ boundary (d beta) = zero := ⟨⟨beta,rfl⟩,chain beta⟩

-- OWE-6397
theorem directed_potential (p : V → Int) (u v : V) :
    (∀ w, w = p u - p u ↔ w=0) ∧ p u - p v = -(p v-p u) := by
  constructor
  · intro w; omega
  · omega

end Reasoning.AgentFour.ReportCalculus
