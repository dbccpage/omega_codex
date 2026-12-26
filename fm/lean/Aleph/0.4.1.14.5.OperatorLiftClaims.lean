import Aleph.«0.4.1.14.0.Undischarged»

/-!
# Finite operator-lift claims from paper 010

Statements of the proved rows whose Aleph types were missing.
Classical Banach and square-root readings stay outside this file.

AuthorityEffect: None.
-/

namespace Aleph.Discovery

def liftMass : List Int → Nat
  | [] => 0
  | x :: xs => x.natAbs + liftMass xs

def liftSumSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + liftSumSq xs

def liftDot : List Int → List Int → Int
  | [], [] => 0
  | x :: xs, y :: ys => x * y + liftDot xs ys
  | _, _ => 0

def liftSub : List Int → List Int → List Int
  | [], [] => []
  | x :: xs, y :: ys => (x - y) :: liftSub xs ys
  | _, _ => []

def liftAdd : List Int → List Int → List Int
  | [], [] => []
  | x :: xs, y :: ys => (x + y) :: liftAdd xs ys
  | _, _ => []

theorem liftMass_scale (c : Int) (v : List Int) :
    liftMass (v.map fun x => c * x) = c.natAbs * liftMass v := by
  induction v with
  | nil => simp [liftMass]
  | cons x xs ih =>
    simp only [List.map_cons, liftMass, Int.natAbs_mul, ih, Nat.mul_add]

/-- Paper 010 C02. Absolute weights agree under a nonzero integer scale,
and mass strictly increases when the scale is larger than one. -/
theorem foc010_c02 (c x : Int) (v : List Int) (hc : 1 < c.natAbs) (hv : 0 < liftMass v) :
    (c * x).natAbs * liftMass v = x.natAbs * liftMass (v.map fun y => c * y) ∧
      liftMass v < liftMass (v.map fun y => c * y) := by
  refine ⟨?_, ?_⟩
  · rw [Int.natAbs_mul, liftMass_scale]
    calc
      c.natAbs * x.natAbs * liftMass v = c.natAbs * (x.natAbs * liftMass v) := by
        rw [Nat.mul_assoc]
      _ = x.natAbs * (c.natAbs * liftMass v) := by rw [Nat.mul_left_comm]
  · rw [liftMass_scale]
    have hsplit : c.natAbs = (c.natAbs - 1) + 1 := by omega
    rw [hsplit, Nat.add_mul, Nat.one_mul]
    have hrest : 0 < (c.natAbs - 1) * liftMass v := by
      have hpos : 0 < c.natAbs - 1 := by omega
      exact Nat.mul_pos hpos hv
    omega

structure LiftGate where
  phi : Rat
  gamma : Rat
  finiteRatio : Bool
  rcl : Rat
  xi : Rat

def liftAdmits (rMax eps : Rat) (cur cand : LiftGate) : Bool :=
  if cand.finiteRatio = false then
    false
  else if rMax < cand.rcl then
    false
  else if cand.phi < cur.phi - eps then
    true
  else if cur.phi < cand.phi then
    false
  else if cand.gamma < cur.gamma - eps then
    true
  else if cur.gamma < cand.gamma then
    false
  else if cand.xi < cur.xi - eps then
    true
  else
    false

def liftFeasible (rMax : Rat) (g : LiftGate) : Bool :=
  g.finiteRatio && decide (g.rcl ≤ rMax)

def liftCompare (rMax : Rat) (a b : LiftGate) : Int :=
  if liftFeasible rMax a && !(liftFeasible rMax b) then
    -1
  else if liftFeasible rMax b && !(liftFeasible rMax a) then
    1
  else if !(liftFeasible rMax a) && !(liftFeasible rMax b) then
    0
  else if a.phi < b.phi then
    -1
  else if b.phi < a.phi then
    1
  else if a.gamma < b.gamma then
    -1
  else if b.gamma < a.gamma then
    1
  else if a.xi < b.xi then
    -1
  else if b.xi < a.xi then
    1
  else
    0

theorem liftGuardrailRejects (rMax eps : Rat) (cur cand : LiftGate)
    (_hdown : cand.phi < cur.phi - eps)
    (hbad : cand.finiteRatio = false ∨ rMax < cand.rcl) :
    liftAdmits rMax eps cur cand = false := by
  cases hbad with
  | inl hf => simp [liftAdmits, hf]
  | inr hgate =>
    cases hfin : cand.finiteRatio with
    | false => simp [liftAdmits, hfin]
    | true => simp [liftAdmits, hfin, hgate]

theorem liftPrimaryDecreaseAccepts (rMax eps : Rat) (cur cand : LiftGate)
    (hf : cand.finiteRatio = true) (hgate : ¬ rMax < cand.rcl)
    (hdown : cand.phi < cur.phi - eps) :
    liftAdmits rMax eps cur cand = true := by
  simp [liftAdmits, hf, hgate, hdown]

theorem liftNotLtOfGt (a b e : Rat) (he : 0 ≤ e) (h : a < b) : ¬ b < a - e := by
  grind

theorem liftPrimaryIncreaseRejects (rMax eps : Rat) (cur cand : LiftGate)
    (hf : cand.finiteRatio = true) (hgate : cand.rcl ≤ rMax)
    (heps : 0 ≤ eps) (hphi : cur.phi < cand.phi) :
    liftAdmits rMax eps cur cand = false := by
  have hnotGate : ¬ rMax < cand.rcl := by grind
  have hnotDown : ¬ cand.phi < cur.phi - eps :=
    liftNotLtOfGt cur.phi cand.phi eps heps hphi
  simp [liftAdmits, hf, hnotGate, hnotDown, hphi]

theorem liftSecondaryIncreaseRejects (rMax eps : Rat) (cur cand : LiftGate)
    (hf : cand.finiteRatio = true) (hgate : ¬ rMax < cand.rcl)
    (heps : 0 ≤ eps)
    (hlo : cur.phi - eps ≤ cand.phi) (hhi : cand.phi ≤ cur.phi)
    (hgamma : cur.gamma < cand.gamma) :
    liftAdmits rMax eps cur cand = false := by
  have hnotDown : ¬ cand.phi < cur.phi - eps := by
    grind
  have hnotInc : ¬ cur.phi < cand.phi := by
    grind
  have hnotGamma : ¬ cand.gamma < cur.gamma - eps :=
    liftNotLtOfGt cur.gamma cand.gamma eps heps hgamma
  simp [liftAdmits, hf, hgate, hnotDown, hnotInc, hnotGamma, hgamma]

theorem liftFeasibleDominates (rMax : Rat) (a b : LiftGate)
    (ha : liftFeasible rMax a = true) (hb : liftFeasible rMax b = false) :
    liftCompare rMax a b = -1 := by
  simp [liftCompare, ha, hb]

theorem liftLowerPhiPreferred (rMax : Rat) (a b : LiftGate)
    (ha : liftFeasible rMax a = true) (hb : liftFeasible rMax b = true)
    (hphi : a.phi < b.phi) :
    liftCompare rMax a b = -1 := by
  simp [liftCompare, ha, hb, hphi]

/-- Paper 010 C04. The ratio ceiling is tested before a primary decrease,
a primary or secondary increase is refused after the guardrail passes,
and a feasible or lower-primary candidate is preferred. -/
theorem foc010_c04 :
    (∀ rMax eps cur cand,
      cand.phi < cur.phi - eps →
      (cand.finiteRatio = false ∨ rMax < cand.rcl) →
      liftAdmits rMax eps cur cand = false) ∧
    (∀ rMax eps cur cand,
      cand.finiteRatio = true →
      ¬ rMax < cand.rcl →
      cand.phi < cur.phi - eps →
      liftAdmits rMax eps cur cand = true) ∧
    (∀ rMax eps cur cand,
      cand.finiteRatio = true →
      cand.rcl ≤ rMax →
      0 ≤ eps →
      cur.phi < cand.phi →
      liftAdmits rMax eps cur cand = false) ∧
    (∀ rMax eps cur cand,
      cand.finiteRatio = true →
      ¬ rMax < cand.rcl →
      0 ≤ eps →
      cur.phi - eps ≤ cand.phi →
      cand.phi ≤ cur.phi →
      cur.gamma < cand.gamma →
      liftAdmits rMax eps cur cand = false) ∧
    (∀ rMax a b,
      liftFeasible rMax a = true →
      liftFeasible rMax b = false →
      liftCompare rMax a b = -1) ∧
    (∀ rMax a b,
      liftFeasible rMax a = true →
      liftFeasible rMax b = true →
      a.phi < b.phi →
      liftCompare rMax a b = -1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rMax eps cur cand hdown hbad
    exact liftGuardrailRejects rMax eps cur cand hdown hbad
  · intro rMax eps cur cand hf hgate hdown
    exact liftPrimaryDecreaseAccepts rMax eps cur cand hf hgate hdown
  · intro rMax eps cur cand hf hgate heps hphi
    exact liftPrimaryIncreaseRejects rMax eps cur cand hf hgate heps hphi
  · intro rMax eps cur cand hf hgate heps hlo hhi hgamma
    exact liftSecondaryIncreaseRejects rMax eps cur cand hf hgate heps hlo hhi hgamma
  · intro rMax a b ha hb
    exact liftFeasibleDominates rMax a b ha hb
  · intro rMax a b ha hb hphi
    exact liftLowerPhiPreferred rMax a b ha hb hphi

/-- Paper 010 C05. Trace embedding states no physical emergence. -/
def foc010_c05 : ScopeFence
    "Mathematical trace embedding carries no physical state or quantum emergence claim" :=
  ⟨()⟩

/-- Paper 010 C06. Clearing an integer scale from a ratio does not change the cross product. -/
theorem foc010_c06 (c : Int) (n d : Nat) :
    (c.natAbs * n) * d = n * (c.natAbs * d) := by
  calc
    (c.natAbs * n) * d = c.natAbs * (n * d) := by rw [Nat.mul_assoc]
    _ = n * (c.natAbs * d) := by rw [Nat.mul_left_comm]

theorem liftSqSub (x y : Int) :
    (x - y) * (x - y) = x * x + y * y - 2 * (x * y) := by
  grind

theorem liftSqAdd (x y : Int) :
    (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by
  grind

theorem liftSumSq_sub (xs ys : List Int) (hlen : xs.length = ys.length) :
    liftSumSq (liftSub xs ys) = liftSumSq xs + liftSumSq ys - 2 * liftDot xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [liftSub, liftSumSq, liftDot]
    | cons => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have ih' := ih ys hlen
      simp only [liftSub, liftSumSq, liftDot]
      rw [liftSqSub, ih']
      omega

theorem liftSumSq_add (xs ys : List Int) (hlen : xs.length = ys.length) :
    liftSumSq (liftAdd xs ys) = liftSumSq xs + liftSumSq ys + 2 * liftDot xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [liftAdd, liftSumSq, liftDot]
    | cons => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have ih' := ih ys hlen
      simp only [liftAdd, liftSumSq, liftDot]
      rw [liftSqAdd, ih']
      omega

/-- Paper 010 C07. Equal squared lengths give the four-times gap identity. -/
theorem foc010_c07 (xs ys : List Int) (hlen : xs.length = ys.length)
    (hq : liftSumSq xs = liftSumSq ys) :
    liftSumSq (liftSub xs ys) * liftSumSq (liftAdd xs ys) =
      4 * (liftSumSq xs * liftSumSq ys - liftDot xs ys * liftDot xs ys) := by
  rw [liftSumSq_sub xs ys hlen, liftSumSq_add xs ys hlen]
  have hprod :
      (liftSumSq xs + liftSumSq ys - 2 * liftDot xs ys) *
        (liftSumSq xs + liftSumSq ys + 2 * liftDot xs ys) =
        (liftSumSq xs + liftSumSq ys) * (liftSumSq xs + liftSumSq ys) -
          4 * (liftDot xs ys * liftDot xs ys) := by
    grind
  rw [hprod, hq]
  grind

#print axioms foc010_c02
#print axioms foc010_c04
#print axioms foc010_c06
#print axioms foc010_c07

end Aleph.Discovery
