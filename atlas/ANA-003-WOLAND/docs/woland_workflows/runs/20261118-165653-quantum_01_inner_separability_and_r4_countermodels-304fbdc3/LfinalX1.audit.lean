namespace DER14600

abbrev P := Int × Int
def padd (x y : P) : P := (x.1 + y.1, x.2 + y.2)
def psub (x y : P) : P := (x.1 - y.1, x.2 - y.2)
def pneg (x : P) : P := (-x.1, -x.2)
def psmul (k : Int) (x : P) : P := (k*x.1, k*x.2)
def M (z : P) : P := (z.1 + z.2, z.1 - z.2)

def MixLaw (f : P → Int) (p k : Int) : Prop :=
  ∀ z, k * f (M z) = p * f z
def Keeps (f g : P × P → Int) (p k : Int) : Prop :=
  ∀ a b, k * g (padd a b, psub a b) = p * f (a,b)
def Split (f : P → Int) : Prop :=
  ∀ m n, f (m,n) = f (m,0) + f (0,n)
def CoprimeCount (f : P → Int) : Prop :=
  ∀ d : Int, (∀ z, d ∣ f z) → d ∣ (1 : Int)
def disj {U : Type} (o : U) (x y : U × U) : Prop :=
  (x.1 = o ∨ y.1 = o) ∧ (x.2 = o ∨ y.2 = o)
def SlotDisjointAdd (f : P → Int) : Prop :=
  ∀ x y, disj 0 x y → f (padd x y) = f x + f y

namespace UnitCalibration
def E (z : P) : Int := z.1*z.1 + z.2*z.2
end UnitCalibration

def qCoupled (z : P) : Int := z.1*z.1 - z.1*z.2 + 2*(z.2*z.2)
def rCoupled (z : P × P) : Int := qCoupled z.1 + qCoupled z.2

private theorem twoMul (x : Int) : 2*x = x+x := by omega

theorem four_mul_qCoupled_sq_sum (m n : Int) :
    4*qCoupled (m,n) = (2*m-n)*(2*m-n) + 7*(n*n) := by
  simp only [qCoupled, twoMul, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have h := Int.mul_comm n m
  omega

private theorem sqPos {x : Int} (h : x ≠ 0) : 0 < x*x := by
  by_cases hp : 0 < x
  · exact Int.mul_pos hp hp
  · have hn : 0 < -x := by omega
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using Int.mul_pos hn hn

private theorem sqNN (x : Int) : 0 ≤ x*x := by
  by_cases h : x = 0
  · subst x; decide
  · have hh := sqPos h
    omega

theorem qCoupled_nonneg (z : P) : 0 ≤ qCoupled z := by
  rcases z with ⟨m,n⟩
  have h := four_mul_qCoupled_sq_sum m n
  have h₁ := sqNN (2*m-n)
  have h₂ := sqNN n
  omega

theorem qCoupled_eq_zero_iff (z : P) : qCoupled z = 0 ↔ z = (0,0) := by
  constructor
  · rcases z with ⟨m,n⟩
    intro h
    have hn : n = 0 := by
      by_cases he : n = 0
      · exact he
      · have hp := sqPos he
        have ha := sqNN (2*m-n)
        have hb := four_mul_qCoupled_sq_sum m n
        omega
    subst n
    have hm : m*m = 0 := by simpa [qCoupled] using h
    by_cases e : m = 0
    · subst m; rfl
    · have hp := sqPos e
      omega
  · rintro rfl
    rfl

theorem qCoupled_inner_mix : MixLaw qCoupled 2 1 := by
  rintro ⟨m,n⟩
  simp only [qCoupled, M, Int.one_mul, twoMul, Int.add_mul, Int.mul_add,
    Int.sub_mul, Int.mul_sub]
  have h := Int.mul_comm n m
  omega

private theorem paddL (x : P) : padd (0,0) x = x := by cases x; simp [padd]
private theorem paddR (x : P) : padd x (0,0) = x := by cases x; simp [padd]
private theorem qcZero : qCoupled (0,0) = 0 := rfl

theorem rCoupled_outer_disjoint_add (a b c d : P)
    (hh : disj ((0,0) : P) (a,b) (c,d)) :
    rCoupled (padd a c,padd b d) = rCoupled (a,b) + rCoupled (c,d) := by
  rcases hh with ⟨h,k⟩
  change a = (0,0) ∨ c = (0,0) at h
  change b = (0,0) ∨ d = (0,0) at k
  rcases h with h|h <;> rcases k with k|k <;>
    simp only [rCoupled, h, k, paddL, paddR, qcZero, Int.zero_add, Int.add_zero] <;>
    omega

theorem rCoupled_outer_swap (a b : P) : rCoupled (a,b) = rCoupled (b,a) :=
  Int.add_comm _ _

theorem rCoupled_outer_mix : Keeps rCoupled rCoupled 2 1 := by
  rintro ⟨m,n⟩ ⟨a,b⟩
  simp only [rCoupled, qCoupled, padd, psub, twoMul, Int.one_mul,
    Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  omega

theorem qCoupled_unit_atom : qCoupled (1,0) = 1 := rfl

theorem qCoupled_coprimeCount : CoprimeCount qCoupled := by
  intro d h
  exact h (1,0)

theorem not_split_qCoupled : ¬ Split qCoupled := by
  intro h
  have e := h 1 1
  change (2 : Int) = 3 at e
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
    have hz := h (0,0) (0,0) ⟨Or.inl rfl, Or.inl rfl⟩
    change f (0,0) = f (0,0) + f (0,0) at hz
    refine ⟨by omega, ?_⟩
    intro m n
    simpa only [padd, Int.zero_add, Int.add_zero] using
      h (m,0) (0,n) ⟨Or.inr rfl, Or.inl rfl⟩
  · rintro ⟨hz,hs⟩ ⟨a,b⟩ ⟨c,d⟩ hh
    change (a = 0 ∨ c = 0) ∧ (b = 0 ∨ d = 0) at hh
    rcases hh with ⟨ha,hb⟩
    change f (a+c,b+d) = f (a,b) + f (c,d)
    rw [hs (a+c) (b+d), hs a b, hs c d]
    rcases ha with h|h <;> rcases hb with k|k <;>
      simp only [h, k, Int.add_zero, Int.zero_add, hz] <;> omega

-- No constraints on a counter besides the indicated supply equation.
theorem mix_of_supply {R : Type} (W : List R → Nat) (I : Nat → List R)
    (hI : ∀ n, W (I n) = n) :
    ∃ L : P → List R, (∀ z, Int.ofNat (W (L z)) = qCoupled z) ∧
      MixLaw (fun z => Int.ofNat (W (L z))) 2 1 := by
  let L := fun z : P => I (qCoupled z).toNat
  have he (z : P) : Int.ofNat (W (L z)) = qCoupled z := by
    change Int.ofNat (W (I (qCoupled z).toNat)) = qCoupled z
    rw [hI]
    have hh := qCoupled_nonneg z
    omega
  refine ⟨L, he, ?_⟩
  intro z
  change 1 * Int.ofNat (W (L (M z))) = 2 * Int.ofNat (W (L z))
  simpa only [he] using qCoupled_inner_mix z

abbrev Report := Nat × Nat × Nat
def ids (s p : Nat) : List Report → List Nat
  | [] => []
  | r :: rs =>
    if r.1 = s ∧ r.2.1 = p then r.2.2 :: ids s p rs else ids s p rs

def countIds : List Nat → Nat
  | [] => 0
  | i :: t => if i ∈ t then countIds t else (countIds t).succ

def witnessCount (s p : Nat) (rs : List Report) : Nat := countIds (ids s p rs)

private theorem countDup (i : Nat) (t : List Nat) :
    countIds (i :: i :: t) = countIds (i :: t) := by simp [countIds]

theorem witnessCount_dup (s p : Nat) (r : Report) (rs : List Report) :
    witnessCount s p (r :: r :: rs) = witnessCount s p (r :: rs) := by
  by_cases h : r.1 = s ∧ r.2.1 = p <;> simp [witnessCount, ids, h, countDup]

def issued (s p : Nat) : Nat → List Report
  | 0 => []
  | n+1 => (s,p,n) :: issued s p n

private def marks : Nat → List Nat
  | 0 => []
  | n+1 => n :: marks n

private theorem issuedIds (s p n : Nat) : ids s p (issued s p n) = marks n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [issued, ids, marks, ih]

private theorem markLt (k n : Nat) : k ∈ marks n → k < n := by
  induction n with
  | zero => simp [marks]
  | succ n ih =>
    intro h
    change k ∈ n :: marks n at h
    rcases List.mem_cons.mp h with e|t
    · omega
    · have hlt := ih t
      omega

private theorem marksCount (n : Nat) : countIds (marks n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : n ∉ marks n := fun t => (Nat.lt_irrefl n) (markLt n n t)
    simp [marks, countIds, hn, ih]

theorem issuedCount (s p n : Nat) : witnessCount s p (issued s p n) = n := by
  unfold witnessCount
  rw [issuedIds, marksCount]

theorem observation_counterexample (s p : Nat) :
    (∀ r rs, witnessCount s p (r :: r :: rs) = witnessCount s p (r :: rs)) ∧
    ∃ L : P → List Report,
      (∀ z, Int.ofNat (witnessCount s p (L z)) = qCoupled z) ∧
      MixLaw (fun z => Int.ofNat (witnessCount s p (L z))) 2 1 :=
  ⟨witnessCount_dup s p, mix_of_supply _ _ (issuedCount s p)⟩

theorem doubling_obstruction (f : P → Int) (z : P)
    (hd : f (psmul 2 z) = f z) (hn : f z ≠ 0) :
    ¬ (f (M z) = 2*f z ∧ f (M (M z)) = 2*f (M z)) := by
  have hm : M (M z) = psmul 2 z := by
    apply Prod.ext <;> simp only [M, psmul] <;> omega
  rintro ⟨ha,hb⟩
  rw [hm, hd] at hb
  omega

-- Operations-only predicates, also usable with projections of another type.
def N {U : Type} (c : U → Int) (x : U) : Int := c x * c x
def Capacity {U : Type} (a : U → U → U) (n : U → U) (c : U → Int) : Prop :=
  ∀ u v, N c (a u v) + N c (a u (n v)) = 2*(N c u + N c v)
def Probe {U : Type} (a : U → U → U) (s : Int → U → U) (c : U → Int)
    (u v : U) : Prop :=
  ∀ p q : Int, 0 < q → q*q*N c u ≤ N c (a (s q u) (s p v))
def Reciprocal {U : Type} (a : U → U → U) (s : Int → U → U) (c : U → Int) : Prop :=
  ∀ u v, Probe a s c u v → Probe a s c v u

structure ComparisonTerms where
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
  zero_smul : ∀ x, smul 0 x = zero
  one_smul : ∀ x, smul 1 x = x
  mul_smul : ∀ k l x, smul (k*l) x = smul k (smul l x)
  add_smul : ∀ k l x, smul (k+l) x = add (smul k x) (smul l x)
  smul_add : ∀ k x y, smul k (add x y) = add (smul k x) (smul k y)
  cost_nonneg : ∀ x, 0 ≤ cost x
  cost_neg : ∀ x, cost (neg x) = cost x
  cost_double : ∀ x, cost (add x x) = 2*cost x

def ComparisonTerms.CapacityConservation (T : ComparisonTerms) :=
  Capacity T.add T.neg T.cost
def ComparisonTerms.Reciprocity (T : ComparisonTerms) :=
  Reciprocal T.add T.smul T.cost

def mag (a : Int) : Int := Int.ofNat a.natAbs
def pairCost (u : P) : Int := mag u.1 + mag u.2

private theorem magCases (a : Int) :
    (0 ≤ a ∧ mag a = a) ∨ (a ≤ 0 ∧ mag a = -a) := by
  cases a with
  | ofNat n => exact Or.inl ⟨by omega, rfl⟩
  | negSucc n => exact Or.inr ⟨by omega, rfl⟩

private theorem leMag (a : Int) : a ≤ mag a := by
  rcases magCases a with ⟨h,e⟩ | ⟨h,e⟩ <;> omega

private theorem magNeg (a : Int) : mag (-a) = mag a := by
  rcases magCases a with ⟨h,e⟩ | ⟨h,e⟩ <;>
    rcases magCases (-a) with ⟨k,f⟩ | ⟨k,f⟩ <;> omega

private theorem magDouble (a : Int) : mag (a+a) = 2*mag a := by
  rcases magCases a with ⟨h,e⟩ | ⟨h,e⟩ <;>
    rcases magCases (a+a) with ⟨k,f⟩ | ⟨k,f⟩ <;> omega

def l1PairComparison : ComparisonTerms where
  Carrier := P
  zero := (0,0)
  add := padd
  neg := pneg
  smul := psmul
  cost := pairCost
  add_assoc := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
    simp [padd, Int.add_assoc]
  add_comm := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    simp [padd, Int.add_comm]
  zero_add := paddL
  neg_add := by rintro ⟨a,b⟩; simp [padd, pneg]
  zero_smul := by rintro ⟨a,b⟩; simp [psmul]
  one_smul := by rintro ⟨a,b⟩; simp [psmul]
  mul_smul := by rintro k l ⟨a,b⟩; simp [psmul, Int.mul_assoc]
  add_smul := by rintro k l ⟨a,b⟩; simp [psmul, padd, Int.add_mul]
  smul_add := by rintro k ⟨a,b⟩ ⟨c,d⟩; simp [psmul, padd, Int.mul_add]
  cost_nonneg := by
    intro x
    change 0 ≤ Int.ofNat x.1.natAbs + Int.ofNat x.2.natAbs
    omega
  cost_neg := by rintro ⟨a,b⟩; simp [pairCost, pneg, magNeg]
  cost_double := by
    rintro ⟨a,b⟩
    change mag (a+a) + mag (b+b) = 2*(mag a + mag b)
    rw [magDouble a, magDouble b]
    omega

theorem not_l1Pair_capacityConservation : ¬ l1PairComparison.CapacityConservation := by
  intro h
  have e := h (1,0) (0,1)
  change (8 : Int) = 4 at e
  omega

theorem l1Pair_forward : Probe padd psmul pairCost (1,0) (1,-1) := by
  intro p q hq
  have hv : padd (psmul q (1,0)) (psmul p (1,-1)) = (q+p,-p) := by
    simp [padd, psmul, Int.mul_neg]
  rw [hv, show N pairCost (1,0) = 1 from rfl, Int.mul_one]
  let t := mag (q+p) + mag (-p)
  change q*q ≤ t*t
  have ht : q ≤ t := by
    have h₁ := leMag (q+p)
    have h₂ := leMag (-p)
    dsimp only [t]
    omega
  have hp := Int.mul_nonneg (show 0 ≤ t-q by omega) (show 0 ≤ t+q by omega)
  have he : (t-q)*(t+q) = t*t - q*q := by
    simp only [Int.sub_mul, Int.mul_add]
    have hh := Int.mul_comm q t
    omega
  omega

theorem not_l1Pair_reciprocity : ¬ l1PairComparison.Reciprocity := by
  intro h
  have e := h (1,0) (1,-1) l1Pair_forward (-1) 1 (by decide)
  change (4 : Int) ≤ 1 at e
  omega

theorem pair_image_failures {U : Type} (a : U → U → U) (n : U → U)
    (s : Int → U → U) (c : U → Int) (i : P → U)
    (ha : ∀ x y, a (i x) (i y) = i (padd x y))
    (hn : ∀ x, n (i x) = i (pneg x))
    (hs : ∀ k x, s k (i x) = i (psmul k x))
    (hc : ∀ x, c (i x) = pairCost x) :
    (¬ Capacity a n c) ∧ (¬ Reciprocal a s c) := by
  have hp (x y : P) : Probe a s c (i x) (i y) ↔ Probe padd psmul pairCost x y := by
    simp only [Probe, N, hs, ha, hc]
  constructor
  · intro h
    apply not_l1Pair_capacityConservation
    intro x y
    change N pairCost (padd x y) + N pairCost (padd x (pneg y)) =
      2*(N pairCost x + N pairCost y)
    simpa only [N, hn, ha, hc] using h (i x) (i y)
  · intro h
    apply not_l1Pair_reciprocity
    intro x y hxy
    exact (hp y x).mp (h (i x) (i y) ((hp x y).mpr hxy))

end DER14600

#check DER14600.MixLaw
#print axioms DER14600.MixLaw
#check DER14600.Keeps
#print axioms DER14600.Keeps
#check DER14600.Split
#print axioms DER14600.Split
#check DER14600.CoprimeCount
#print axioms DER14600.CoprimeCount
#check DER14600.SlotDisjointAdd
#print axioms DER14600.SlotDisjointAdd
#check DER14600.UnitCalibration.E
#print axioms DER14600.UnitCalibration.E
#check DER14600.qCoupled
#print axioms DER14600.qCoupled
#check DER14600.rCoupled
#print axioms DER14600.rCoupled
#check DER14600.four_mul_qCoupled_sq_sum
#print axioms DER14600.four_mul_qCoupled_sq_sum
#check DER14600.qCoupled_nonneg
#print axioms DER14600.qCoupled_nonneg
#check DER14600.qCoupled_eq_zero_iff
#print axioms DER14600.qCoupled_eq_zero_iff
#check DER14600.qCoupled_inner_mix
#print axioms DER14600.qCoupled_inner_mix
#check DER14600.rCoupled_outer_disjoint_add
#print axioms DER14600.rCoupled_outer_disjoint_add
#check DER14600.rCoupled_outer_swap
#print axioms DER14600.rCoupled_outer_swap
#check DER14600.rCoupled_outer_mix
#print axioms DER14600.rCoupled_outer_mix
#check DER14600.qCoupled_unit_atom
#print axioms DER14600.qCoupled_unit_atom
#check DER14600.qCoupled_coprimeCount
#print axioms DER14600.qCoupled_coprimeCount
#check DER14600.not_split_qCoupled
#print axioms DER14600.not_split_qCoupled
#check DER14600.qCoupled_not_isotropic_square
#print axioms DER14600.qCoupled_not_isotropic_square
#check DER14600.slotDisjointAdd_iff
#print axioms DER14600.slotDisjointAdd_iff
#check DER14600.mix_of_supply
#print axioms DER14600.mix_of_supply
#check DER14600.witnessCount
#print axioms DER14600.witnessCount
#check DER14600.witnessCount_dup
#print axioms DER14600.witnessCount_dup
#check DER14600.issuedCount
#print axioms DER14600.issuedCount
#check DER14600.observation_counterexample
#print axioms DER14600.observation_counterexample
#check DER14600.doubling_obstruction
#print axioms DER14600.doubling_obstruction
#check DER14600.N
#print axioms DER14600.N
#check DER14600.Capacity
#print axioms DER14600.Capacity
#check DER14600.Probe
#print axioms DER14600.Probe
#check DER14600.Reciprocal
#print axioms DER14600.Reciprocal
#check DER14600.ComparisonTerms
#print axioms DER14600.ComparisonTerms
#check DER14600.ComparisonTerms.CapacityConservation
#print axioms DER14600.ComparisonTerms.CapacityConservation
#check DER14600.ComparisonTerms.Reciprocity
#print axioms DER14600.ComparisonTerms.Reciprocity
#check DER14600.pairCost
#print axioms DER14600.pairCost
#check DER14600.l1PairComparison
#print axioms DER14600.l1PairComparison
#check DER14600.not_l1Pair_capacityConservation
#print axioms DER14600.not_l1Pair_capacityConservation
#check DER14600.l1Pair_forward
#print axioms DER14600.l1Pair_forward
#check DER14600.not_l1Pair_reciprocity
#print axioms DER14600.not_l1Pair_reciprocity
#check DER14600.pair_image_failures
#print axioms DER14600.pair_image_failures
