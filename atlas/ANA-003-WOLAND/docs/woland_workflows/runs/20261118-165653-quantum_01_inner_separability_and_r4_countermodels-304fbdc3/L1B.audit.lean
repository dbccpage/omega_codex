namespace QM1

abbrev P := Int × Int

def padd (x y : P) : P := (x.1 + y.1, x.2 + y.2)
def psub (x y : P) : P := (x.1 - y.1, x.2 - y.2)
def pneg (x : P) : P := (-x.1, -x.2)
def psmul (k : Int) (x : P) : P := (k*x.1, k*x.2)
def M (x : P) : P := (x.1 + x.2, x.1 - x.2)
def MixLaw (f : P → Int) (p k : Int) : Prop :=
  ∀ z, k * f (M z) = p * f z
def Keeps (f g : P × P → Int) (p k : Int) : Prop :=
  ∀ z : P × P, k * g (padd z.1 z.2, psub z.1 z.2) = p * f z
def Split (f : P → Int) : Prop :=
  ∀ m n, f (m,n) = f (m,0) + f (0,n)
def CoprimeCount (f : P → Int) : Prop :=
  ∀ d : Int, (∀ z, d ∣ f z) → d ∣ 1
def disjointSlots {α : Type} (o : α) (x y : α × α) : Prop :=
  (x.1 = o ∨ y.1 = o) ∧ (x.2 = o ∨ y.2 = o)
def SlotDisjointAdd (f : P → Int) : Prop :=
  ∀ x y, disjointSlots 0 x y → f (padd x y) = f x + f y

namespace UnitCalibration
def E (z : P) : Int := z.1*z.1 + z.2*z.2
end UnitCalibration

def qCoupled (z : P) : Int := z.1*z.1 - z.1*z.2 + 2*z.2*z.2
def rCoupled (z : P × P) : Int := qCoupled z.1 + qCoupled z.2

private theorem twice (x : Int) : 2*x = x+x := by omega

theorem four_mul_qCoupled_sq_sum (m n : Int) :
    4*qCoupled (m,n) = (2*m-n)*(2*m-n) + 7*(n*n) := by
  simp only [qCoupled, twice, Int.mul_sub, Int.sub_mul, Int.add_mul, Int.mul_add]
  have h := Int.mul_comm n m
  omega

private theorem sqpos {a : Int} (h : a ≠ 0) : 0 < a*a := by
  by_cases hp : 0 < a
  · exact Int.mul_pos hp hp
  · have hn : 0 < -a := by omega
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using Int.mul_pos hn hn

private theorem sqnn (a : Int) : 0 ≤ a*a := by
  by_cases h : a = 0
  · subst a; decide
  · have hp := sqpos h
    omega

theorem qCoupled_nonneg (z : P) : 0 ≤ qCoupled z := by
  rcases z with ⟨m,n⟩
  have h := four_mul_qCoupled_sq_sum m n
  have ha := sqnn (2*m-n)
  have hb := sqnn n
  omega

theorem qCoupled_eq_zero_iff (z : P) : qCoupled z = 0 ↔ z = (0,0) := by
  rcases z with ⟨m,n⟩
  constructor
  · intro h
    have hz : n = 0 := by
      by_cases hn : n = 0
      · exact hn
      · have hp := sqpos hn
        have ha := sqnn (2*m-n)
        have he := four_mul_qCoupled_sq_sum m n
        omega
    subst n
    have hm : m*m = 0 := by simpa [qCoupled] using h
    by_cases hh : m = 0
    · subst m; rfl
    · have hp := sqpos hh
      omega
  · intro h
    rw [h]
    decide

theorem qCoupled_inner_mix : MixLaw qCoupled 2 1 := by
  intro ⟨m,n⟩
  simp only [qCoupled, M, Int.one_mul, twice, Int.mul_add, Int.add_mul,
    Int.mul_sub, Int.sub_mul]
  have h := Int.mul_comm n m
  omega

def outerAdd (x y : P × P) : P × P := (padd x.1 y.1, padd x.2 y.2)

private theorem paddL (x : P) : padd (0,0) x = x := by
  cases x; simp [padd]
private theorem paddR (x : P) : padd x (0,0) = x := by
  cases x; simp [padd]
private theorem qc0 : qCoupled (0,0) = 0 := by decide

theorem rCoupled_outer_disjoint_add (x y : P × P)
    (h : disjointSlots ((0,0) : P) x y) :
    rCoupled (outerAdd x y) = rCoupled x + rCoupled y := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  change (a = (0,0) ∨ c = (0,0)) ∧ (b = (0,0) ∨ d = (0,0)) at h
  rcases h with ⟨h₁,h₂⟩
  change qCoupled (padd a c) + qCoupled (padd b d) =
    (qCoupled a + qCoupled b) + (qCoupled c + qCoupled d)
  rcases h₁ with ha|ha <;> rcases h₂ with hb|hb <;>
    simp only [ha, hb, paddL, paddR, qc0, Int.add_zero, Int.zero_add] <;> omega

theorem rCoupled_outer_swap (a b : P) : rCoupled (b,a) = rCoupled (a,b) :=
  Int.add_comm _ _

theorem rCoupled_outer_mix : Keeps rCoupled rCoupled 2 1 := by
  intro ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp only [rCoupled, qCoupled, padd, psub, twice, Int.one_mul,
    Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  omega

theorem qCoupled_unit_atom : qCoupled (1,0) = 1 := by decide

theorem qCoupled_coprimeCount : CoprimeCount qCoupled := by
  intro d h
  rw [← qCoupled_unit_atom]
  exact h (1,0)

theorem not_split_qCoupled : ¬ Split qCoupled := by
  intro h
  have hh := h 1 1
  change (2 : Int) = 3 at hh
  omega

theorem qCoupled_not_isotropic_square :
    ¬ ∃ w : Int, ∀ z, qCoupled z = w * UnitCalibration.E z := by
  rintro ⟨w,h⟩
  have ha := h (1,0)
  have hb := h (0,1)
  change (1 : Int) = w*1 at ha
  change (2 : Int) = w*1 at hb
  omega

theorem slotDisjointAdd_iff (f : P → Int) :
    SlotDisjointAdd f ↔ f (0,0) = 0 ∧ Split f := by
  constructor
  · intro h
    have hz := h (0,0) (0,0) (by decide)
    change f (0,0) = f (0,0) + f (0,0) at hz
    constructor
    · omega
    · intro m n
      simpa [padd] using
        h (m,0) (0,n) (by simp [disjointSlots])
  · rintro ⟨hz,hs⟩ ⟨a,b⟩ ⟨c,d⟩ hh
    change (a = 0 ∨ c = 0) ∧ (b = 0 ∨ d = 0) at hh
    rcases hh with ⟨h₁,h₂⟩
    change f (a+c,b+d) = f (a,b) + f (c,d)
    rw [hs (a+c) (b+d), hs a b, hs c d]
    rcases h₁ with ha|ha <;> rcases h₂ with hb|hb <;>
      simp only [ha, hb, hz, Int.zero_add, Int.add_zero] <;> omega

-- Concrete reports: lineage, probe, origin. Extra report tags are unnecessary.
abbrev Report := Nat × Nat × Nat

def origins (s p : Nat) : List Report → List Nat
  | [] => []
  | r :: rs =>
    if r.1 = s ∧ r.2.1 = p then r.2.2 :: origins s p rs else origins s p rs

def countIds : List Nat → Nat
  | [] => 0
  | i :: t => if i ∈ t then countIds t else (countIds t).succ

def witnessCount (s p : Nat) (rs : List Report) : Nat :=
  countIds (origins s p rs)

private theorem countDup (i : Nat) (t : List Nat) :
    countIds (i :: i :: t) = countIds (i :: t) := by
  simp [countIds]

theorem witnessCount_dup (s p : Nat) (r : Report) (rs : List Report) :
    witnessCount s p (r :: r :: rs) = witnessCount s p (r :: rs) := by
  by_cases h : r.1 = s ∧ r.2.1 = p <;>
    simp [witnessCount, origins, h, countDup]

def issued (s p : Nat) : Nat → List Report
  | 0 => []
  | n+1 => (s,p,n) :: issued s p n

private def marks : Nat → List Nat
  | 0 => []
  | n+1 => n :: marks n

private theorem issuedIds (s p n : Nat) : origins s p (issued s p n) = marks n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [issued, origins, marks, ih]

private theorem markLt (k n : Nat) (h : k ∈ marks n) : k < n := by
  induction n with
  | zero => simp [marks] at h
  | succ n ih =>
    change k ∈ n :: marks n at h
    rcases List.mem_cons.mp h with e|t
    · omega
    · have hh := ih t
      omega

private theorem marksCount (n : Nat) : countIds (marks n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : n ∉ marks n := fun t => (Nat.lt_irrefl n) (markLt n n t)
    simp [marks, countIds, hn, ih]

def readOnce (z : P) : Int :=
  Int.ofNat (witnessCount 0 0 (issued 0 0 (UnitCalibration.E z).toNat))

theorem readOnce_spec (z : P) : readOnce z = UnitCalibration.E z := by
  unfold readOnce witnessCount
  rw [issuedIds, marksCount]
  have h : 0 ≤ UnitCalibration.E z := Int.add_nonneg (sqnn z.1) (sqnn z.2)
  omega

theorem countOnce_counterexample :
    (∀ s p r rs, witnessCount s p (r :: r :: rs) = witnessCount s p (r :: rs)) ∧
    readOnce (1,0) = 1 ∧ MixLaw readOnce 2 1 := by
  refine ⟨witnessCount_dup, ?_, ?_⟩
  · rw [readOnce_spec]
    decide
  · intro ⟨a,b⟩
    simp only [readOnce_spec, UnitCalibration.E, M, Int.one_mul, twice,
      Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
    omega

namespace TwoMoves

structure Comparison where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : Int → Carrier → Carrier
  cost : Carrier → Int
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  neg_add : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul 1 x = x
  mul_smul : ∀ k l x, smul (k*l) x = smul k (smul l x)
  add_smul : ∀ k l x, smul (k+l) x = add (smul k x) (smul l x)
  smul_add : ∀ k x y, smul k (add x y) = add (smul k x) (smul k y)
  cost_zero : cost zero = 0
  cost_nonneg : ∀ x, 0 ≤ cost x
  cost_neg : ∀ x, cost (neg x) = cost x
  cost_double : ∀ x, cost (add x x) = 2*cost x

namespace Comparison

def N (S : Comparison) (x : S.Carrier) : Int := S.cost x * S.cost x
def CapacityConservation (S : Comparison) : Prop :=
  ∀ u v, S.N (S.add u v) + S.N (S.add u (S.neg v)) = 2*(S.N u + S.N v)
def ProbeIndependent (S : Comparison) (u v : S.Carrier) : Prop :=
  ∀ p q : Int, 0 < q → q*q*S.N u ≤ S.N (S.add (S.smul q u) (S.smul p v))
def Reciprocity (S : Comparison) : Prop :=
  ∀ u v, S.ProbeIndependent u v → S.ProbeIndependent v u

end Comparison
end TwoMoves

def mag (a : Int) : Int := Int.ofNat a.natAbs
def cost (x : P) : Int := mag x.1 + mag x.2

private theorem magIf (a : Int) : mag a = if 0 ≤ a then a else -a := by
  cases a with
  | ofNat n =>
    rw [if_pos (by omega)]
    rfl
  | negSucc n =>
    rw [if_neg (by omega)]
    rfl

private theorem leMag (a : Int) : a ≤ mag a := by
  rw [magIf]
  split <;> omega

private theorem magNeg (a : Int) : mag (-a) = mag a := by
  simp only [magIf]
  split <;> (try split) <;> omega

private theorem magDbl (a : Int) : mag (a+a) = mag a + mag a := by
  simp only [magIf]
  split <;> (try split) <;> omega

def l1PairComparison : TwoMoves.Comparison where
  Carrier := P
  zero := (0,0)
  add := padd
  neg := pneg
  smul := psmul
  cost := cost
  add_assoc := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
    simp [padd, Int.add_assoc]
  add_comm := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    simp [padd, Int.add_comm]
  zero_add := paddL
  neg_add := by rintro ⟨a,b⟩; simp [padd, pneg]
  one_smul := by rintro ⟨a,b⟩; simp [psmul]
  mul_smul := by rintro k l ⟨a,b⟩; simp [psmul, Int.mul_assoc]
  add_smul := by rintro k l ⟨a,b⟩; simp [padd, psmul, Int.add_mul]
  smul_add := by rintro k ⟨a,b⟩ ⟨c,d⟩; simp [padd, psmul, Int.mul_add]
  cost_zero := by decide
  cost_nonneg := by
    intro x
    change 0 ≤ Int.ofNat x.1.natAbs + Int.ofNat x.2.natAbs
    omega
  cost_neg := by rintro ⟨a,b⟩; simp [cost, pneg, magNeg]
  cost_double := by
    rintro ⟨a,b⟩
    change mag (a+a) + mag (b+b) = 2*(mag a + mag b)
    rw [magDbl, magDbl]
    omega

theorem not_l1Pair_capacityConservation :
    ¬ l1PairComparison.CapacityConservation := by
  intro h
  have hh := h (1,0) (0,1)
  change (8 : Int) = 4 at hh
  omega

theorem l1Pair_forward : l1PairComparison.ProbeIndependent (1,0) (1,-1) := by
  intro p q hq
  have ha := leMag (q+p)
  have hb := leMag (-p)
  let t := mag (q+p) + mag (-p)
  have ht : q ≤ t := by dsimp [t]; omega
  have h₁ := Int.mul_le_mul_of_nonneg_left ht (show 0 ≤ q by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ t by omega)
  have hv : padd (psmul q (1,0)) (psmul p (1,-1)) = (q+p,-p) := by
    simp [padd, psmul, Int.mul_neg]
  change q*q*(cost (1,0)*cost (1,0)) ≤
    cost (padd (psmul q (1,0)) (psmul p (1,-1))) *
    cost (padd (psmul q (1,0)) (psmul p (1,-1)))
  rw [hv, show cost (1,0)*cost (1,0) = 1 from by decide, Int.mul_one]
  exact Int.le_trans h₁ h₂

theorem not_l1Pair_reciprocity : ¬ l1PairComparison.Reciprocity := by
  intro h
  have hh := h (1,0) (1,-1) l1Pair_forward (-1) 1 (by decide)
  change (4 : Int) ≤ 1 at hh
  omega

end QM1

#check QM1.four_mul_qCoupled_sq_sum
#print axioms QM1.four_mul_qCoupled_sq_sum
#check QM1.qCoupled_nonneg
#print axioms QM1.qCoupled_nonneg
#check QM1.qCoupled_eq_zero_iff
#print axioms QM1.qCoupled_eq_zero_iff
#check QM1.qCoupled_inner_mix
#print axioms QM1.qCoupled_inner_mix
#check QM1.rCoupled_outer_disjoint_add
#print axioms QM1.rCoupled_outer_disjoint_add
#check QM1.rCoupled_outer_swap
#print axioms QM1.rCoupled_outer_swap
#check QM1.rCoupled_outer_mix
#print axioms QM1.rCoupled_outer_mix
#check QM1.qCoupled_unit_atom
#print axioms QM1.qCoupled_unit_atom
#check QM1.qCoupled_coprimeCount
#print axioms QM1.qCoupled_coprimeCount
#check QM1.not_split_qCoupled
#print axioms QM1.not_split_qCoupled
#check QM1.qCoupled_not_isotropic_square
#print axioms QM1.qCoupled_not_isotropic_square
#check QM1.slotDisjointAdd_iff
#print axioms QM1.slotDisjointAdd_iff
#check QM1.witnessCount_dup
#print axioms QM1.witnessCount_dup
#check QM1.readOnce_spec
#print axioms QM1.readOnce_spec
#check QM1.countOnce_counterexample
#print axioms QM1.countOnce_counterexample
#check QM1.l1PairComparison
#print axioms QM1.l1PairComparison
#check QM1.not_l1Pair_capacityConservation
#print axioms QM1.not_l1Pair_capacityConservation
#check QM1.l1Pair_forward
#print axioms QM1.l1Pair_forward
#check QM1.not_l1Pair_reciprocity
#print axioms QM1.not_l1Pair_reciprocity
