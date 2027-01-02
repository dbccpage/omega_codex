namespace DER14600

abbrev P := Int × Int

def pzero : P := (0, 0)
def padd (x y : P) : P := (x.1 + y.1, x.2 + y.2)
def psub (x y : P) : P := (x.1 - y.1, x.2 - y.2)
def pneg (x : P) : P := (-x.1, -x.2)
def psmul (k : Int) (x : P) : P := (k * x.1, k * x.2)

def inner (z : P) : P := (z.1 + z.2, z.1 - z.2)
def MixLaw (f : P → Int) (p k : Int) : Prop :=
  ∀ z, p * f z = k * f (inner z)

def Keeps (r t : P × P → Int) (p k : Int) : Prop :=
  ∀ a b, p * r (a, b) = k * t (padd a b, psub a b)

def Split (q : P → Int) : Prop :=
  ∀ z, q z = q (z.1, 0) + q (0, z.2)

def SlotDisjointAdd (q : P → Int) : Prop :=
  ∀ x y : P, ((x.1 = 0 ∨ y.1 = 0) ∧ (x.2 = 0 ∨ y.2 = 0)) →
    q (padd x y) = q x + q y

def CoprimeCount (q : P → Int) : Prop :=
  ∀ d : Int, (∀ z, d ∣ q z) → d ∣ (1 : Int)

namespace UnitCalibration
def E (z : P) : Int := z.1 * z.1 + z.2 * z.2
end UnitCalibration

def qCoupled (z : P) : Int :=
  z.1 * z.1 - z.1 * z.2 + 2 * (z.2 * z.2)

def rCoupled (z : P × P) : Int := qCoupled z.1 + qCoupled z.2

private theorem sq_add (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_comm b a]
  omega

private theorem sq_sub (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm b a]
  omega

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have ha : 0 ≤ -a := by omega
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using
      Int.mul_nonneg ha ha

private theorem sq_eq_zero (a : Int) (h : a * a = 0) : a = 0 := by
  by_cases ha : a = 0
  · exact ha
  · by_cases hp : 0 < a
    · have hh := Int.mul_pos hp hp
      omega
    · have hn : 0 < -a := by omega
      have hh : 0 < a * a := by
        simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using
          Int.mul_pos hn hn
      omega

theorem four_mul_qCoupled_sq_sum (m n : Int) :
    4 * qCoupled (m, n) = (2 * m - n) * (2 * m - n) + 7 * (n * n) := by
  rw [sq_sub]
  have h : (2 * m) * (2 * m) = 4 * (m * m) := by
    calc
      (2 * m) * (2 * m) = (2 * 2) * (m * m) := by ac_rfl
      _ = 4 * (m * m) := rfl
  rw [h, Int.mul_assoc 2 m n]
  simp only [qCoupled]
  omega

theorem qCoupled_nonneg (z : P) : 0 ≤ qCoupled z := by
  rcases z with ⟨m, n⟩
  have h := four_mul_qCoupled_sq_sum m n
  have h₁ := sq_nonneg (2 * m - n)
  have h₂ := sq_nonneg n
  omega

theorem qCoupled_eq_zero_iff (z : P) : qCoupled z = 0 ↔ z = (0, 0) := by
  constructor
  · rcases z with ⟨m, n⟩
    intro hz
    have h := four_mul_qCoupled_sq_sum m n
    have h₁ := sq_nonneg (2 * m - n)
    have h₂ := sq_nonneg n
    have hn : n = 0 := sq_eq_zero n (by omega)
    have hl : 2 * m - n = 0 := sq_eq_zero (2 * m - n) (by omega)
    have hm : m = 0 := by omega
    simp [hm, hn]
  · intro hz
    cases hz
    rfl

theorem qCoupled_inner_mix : MixLaw qCoupled 2 1 := by
  rintro ⟨m, n⟩
  have h : (m + n) * (m - n) = m * m - n * n := by
    simp only [Int.add_mul, Int.mul_sub, Int.mul_comm n m]
    omega
  simp only [qCoupled, inner, Int.one_mul]
  rw [sq_add, sq_sub, h]
  omega

theorem rCoupled_outer_disjoint_add (a b c d : P)
    (h₁ : a = pzero ∨ c = pzero) (h₂ : b = pzero ∨ d = pzero) :
    rCoupled (padd a c, padd b d) = rCoupled (a, b) + rCoupled (c, d) := by
  rcases h₁ with h | h <;> rcases h₂ with k | k <;>
    simp [h, k, pzero, padd, rCoupled, qCoupled, Int.add_comm]

theorem rCoupled_outer_swap (a b : P) : rCoupled (a, b) = rCoupled (b, a) :=
  Int.add_comm _ _

private theorem sq_pair (a b : Int) :
    (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b) := by
  rw [sq_add, sq_sub]
  omega

private theorem cross_pair (m n u v : Int) :
    (m + u) * (n + v) + (m - u) * (n - v) = 2 * (m * n + u * v) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  omega

theorem rCoupled_outer_mix : Keeps rCoupled rCoupled 2 1 := by
  intro a b
  have h₁ := sq_pair a.1 b.1
  have h₂ := cross_pair a.1 a.2 b.1 b.2
  have h₃ := sq_pair a.2 b.2
  simp only [rCoupled, qCoupled, padd, psub, Int.one_mul]
  omega

theorem qCoupled_unit_atom : qCoupled (1, 0) = 1 := rfl

theorem qCoupled_coprimeCount : CoprimeCount qCoupled := by
  intro d h
  simpa only [qCoupled_unit_atom] using h (1, 0)

theorem not_split_qCoupled : ¬ Split qCoupled := by
  intro h
  have hh := h (1, 1)
  change (2 : Int) = 3 at hh
  omega

theorem qCoupled_not_isotropic_square :
    ¬ ∃ w : Int, ∀ z, qCoupled z = w * UnitCalibration.E z := by
  rintro ⟨w, h⟩
  have h₁ := h (1, 0)
  have h₂ := h (0, 1)
  change (1 : Int) = w * 1 at h₁
  change (2 : Int) = w * 1 at h₂
  omega

theorem slotDisjointAdd_iff (q : P → Int) :
    SlotDisjointAdd q ↔ q (0, 0) = 0 ∧ Split q := by
  constructor
  · intro h
    have hz := h (0, 0) (0, 0) ⟨Or.inl rfl, Or.inl rfl⟩
    change q (0, 0) = q (0, 0) + q (0, 0) at hz
    refine ⟨by omega, ?_⟩
    rintro ⟨m, n⟩
    simpa only [padd, Int.add_zero, Int.zero_add] using
      h (m, 0) (0, n) ⟨Or.inr rfl, Or.inl rfl⟩
  · rintro ⟨hz, hs⟩
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨h₁, h₂⟩
    have ha : q (a + c, 0) = q (a, 0) + q (c, 0) := by
      rcases h₁ with e | e <;> simp [e, hz]
    have hb : q (0, b + d) = q (0, b) + q (0, d) := by
      rcases h₂ with e | e <;> simp [e, hz]
    change q (a + c, b + d) = q (a, b) + q (c, d)
    rw [hs (a + c, b + d)]
    change q (a + c, 0) + q (0, b + d) = q (a, b) + q (c, d)
    rw [ha, hb, hs (a, b), hs (c, d)]
    change q (a, 0) + q (c, 0) + (q (0, b) + q (0, d)) =
      q (a, 0) + q (0, b) + (q (c, 0) + q (0, d))
    ac_rfl

private def selected {S T R : Type} (select : S → T → R → Option Nat)
    (s : S) (p : T) : List R → List Nat
  | [] => []
  | r :: rs =>
    match select s p r with
    | none => selected select s p rs
    | some k => k :: selected select s p rs

private def seen (k : Nat) : List Nat → Bool
  | [] => false
  | j :: js => (k == j) || seen k js

private def countOnce : List Nat → Nat
  | [] => 0
  | k :: ks => if seen k ks then countOnce ks else Nat.succ (countOnce ks)

def witnessCount {S T R : Type} (select : S → T → R → Option Nat)
    (s : S) (p : T) (rs : List R) : Nat :=
  countOnce (selected select s p rs)

theorem witnessCount_duplicate {S T R : Type}
    (select : S → T → R → Option Nat) (s : S) (p : T) (r : R) (rs : List R) :
    witnessCount select s p (r :: r :: rs) = witnessCount select s p (r :: rs) := by
  cases h : select s p r with
  | none => simp [witnessCount, selected, h]
  | some k => simp [witnessCount, selected, h, countOnce, seen]

def allOrigins (_ _ : Unit) (k : Nat) : Option Nat := some k

private def origins : Nat → List Nat
  | 0 => []
  | n + 1 => n :: origins n

private theorem selected_origins (n : Nat) :
    selected allOrigins () () (origins n) = origins n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [origins, selected, allOrigins, ih]

private theorem seen_origins (k n : Nat) : n ≤ k → seen k (origins n) = false := by
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have hne : k ≠ n := by omega
    have hn : n ≤ k := by omega
    simp [origins, seen, hne, ih hn]

private theorem count_origins (n : Nat) : countOnce (origins n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [origins, countOnce, seen_origins n n (Nat.le_refl n), ih]

def encodeOrigins (z : P) : List Nat := origins (qCoupled z).toNat

def countRead (z : P) : Int := Int.ofNat (witnessCount allOrigins () () (encodeOrigins z))

theorem countRead_eq (z : P) : countRead z = qCoupled z := by
  unfold countRead witnessCount encodeOrigins
  rw [selected_origins, count_origins]
  have h := qCoupled_nonneg z
  omega

theorem observation_counterexample :
    ∃ encode : P → List Nat,
      (∀ k rs, witnessCount allOrigins () () (k :: k :: rs) =
        witnessCount allOrigins () () (k :: rs)) ∧
      MixLaw (fun z => Int.ofNat (witnessCount allOrigins () () (encode z))) 2 1 ∧
      (∀ z : P, z ≠ (0, 0) →
        0 < Int.ofNat (witnessCount allOrigins () () (encode z))) := by
  refine ⟨encodeOrigins, witnessCount_duplicate allOrigins () (), ?_, ?_⟩
  · change MixLaw countRead 2 1
    intro z
    change 2 * countRead z = 1 * countRead (inner z)
    simpa only [countRead_eq] using qCoupled_inner_mix z
  · intro z hz
    change 0 < countRead z
    rw [countRead_eq]
    have hn := qCoupled_nonneg z
    have hne : qCoupled z ≠ 0 := fun h => hz ((qCoupled_eq_zero_iff z).mp h)
    omega

theorem mix_incompatible_with_carrier_duplication (q : P → Int) (z : P)
    (hdup : q (psmul 2 z) = q z) (hnz : q z ≠ 0) :
    ¬ (2 * q z = q (inner z) ∧ 2 * q (inner z) = q (inner (inner z))) := by
  have hm : inner (inner z) = psmul 2 z := by
    apply Prod.ext <;> simp only [inner, psmul] <;> omega
  rintro ⟨h₁, h₂⟩
  rw [hm, hdup] at h₂
  omega

namespace TwoMoves

structure Comparison where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : Int → Carrier → Carrier
  cost : Carrier → Int
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add : ∀ a, add (neg a) a = zero
  zero_smul : ∀ a, smul 0 a = zero
  one_smul : ∀ a, smul 1 a = a
  add_smul : ∀ k l a, smul (k + l) a = add (smul k a) (smul l a)
  smul_add : ∀ k a b, smul k (add a b) = add (smul k a) (smul k b)
  mul_smul : ∀ k l a, smul (k * l) a = smul k (smul l a)
  cost_nonneg : ∀ a, 0 ≤ cost a
  cost_neg : ∀ a, cost (neg a) = cost a
  cost_double : ∀ a, cost (add a a) = 2 * cost a

def Comparison.N (C : Comparison) (u : C.Carrier) : Int := C.cost u * C.cost u

def Comparison.CapacityConservation (C : Comparison) : Prop :=
  ∀ u v : C.Carrier,
    C.N (C.add u v) + C.N (C.add u (C.neg v)) = 2 * (C.N u + C.N v)

def Comparison.ProbeIndependent (C : Comparison) (u v : C.Carrier) : Prop :=
  ∀ p q : Int, 0 < q →
    q * q * C.N u ≤ C.N (C.add (C.smul q u) (C.smul p v))

def Comparison.Reciprocity (C : Comparison) : Prop :=
  ∀ u v : C.Carrier, C.ProbeIndependent u v → C.ProbeIndependent v u

end TwoMoves

def absInt (a : Int) : Int := Int.ofNat a.natAbs
def pairCost (a : P) : Int := absInt a.1 + absInt a.2
def pairN (a : P) : Int := pairCost a * pairCost a

private theorem abs_cases (a : Int) :
    (0 ≤ a ∧ absInt a = a) ∨ (a ≤ 0 ∧ absInt a = -a) := by
  cases a with
  | ofNat n => exact Or.inl ⟨by omega, rfl⟩
  | negSucc n => exact Or.inr ⟨by omega, rfl⟩

private theorem abs_lower (a : Int) : a ≤ absInt a := by
  rcases abs_cases a with ⟨h, e⟩ | ⟨h, e⟩ <;> omega

private theorem abs_nonneg (a : Int) : 0 ≤ absInt a := by
  rcases abs_cases a with ⟨h, e⟩ | ⟨h, e⟩ <;> omega

private theorem abs_neg (a : Int) : absInt (-a) = absInt a := by
  rcases abs_cases a with ⟨h, e⟩ | ⟨h, e⟩ <;>
    rcases abs_cases (-a) with ⟨k, f⟩ | ⟨k, f⟩ <;> omega

private theorem abs_double (a : Int) : absInt (a + a) = 2 * absInt a := by
  rcases abs_cases a with ⟨h, e⟩ | ⟨h, e⟩ <;>
    rcases abs_cases (a + a) with ⟨k, f⟩ | ⟨k, f⟩ <;> omega

def l1PairComparison : TwoMoves.Comparison where
  Carrier := P
  zero := pzero
  add := padd
  neg := pneg
  smul := psmul
  cost := pairCost
  add_assoc := by
    intro a b c
    apply Prod.ext <;> simp [padd, Int.add_assoc]
  add_comm := by
    intro a b
    apply Prod.ext <;> simp [padd, Int.add_comm]
  zero_add := by
    intro a
    apply Prod.ext <;> simp [padd, pzero]
  neg_add := by
    intro a
    apply Prod.ext <;> simp only [padd, pneg, pzero] <;> omega
  zero_smul := by
    intro a
    apply Prod.ext <;> simp [psmul, pzero]
  one_smul := by
    intro a
    apply Prod.ext <;> simp [psmul]
  add_smul := by
    intro k l a
    apply Prod.ext <;> simp [psmul, padd, Int.add_mul]
  smul_add := by
    intro k a b
    apply Prod.ext <;> simp [psmul, padd, Int.mul_add]
  mul_smul := by
    intro k l a
    apply Prod.ext <;> simp [psmul, Int.mul_assoc]
  cost_nonneg := by
    intro a
    have h₁ := abs_nonneg a.1
    have h₂ := abs_nonneg a.2
    change 0 ≤ absInt a.1 + absInt a.2
    omega
  cost_neg := by
    intro a
    simp only [pairCost, pneg, abs_neg]
  cost_double := by
    intro a
    simp only [pairCost, padd, abs_double]
    omega

theorem not_l1Pair_capacityConservation : ¬ l1PairComparison.CapacityConservation := by
  intro h
  have e := h (1, 0) (0, 1)
  change (8 : Int) = 4 at e
  omega

theorem l1Pair_forward :
    l1PairComparison.ProbeIndependent (1, 0) (1, -1) := by
  intro p q hq
  change q * q * pairN (1, 0) ≤ pairN (padd (psmul q (1, 0)) (psmul p (1, -1)))
  have hv : padd (psmul q (1, 0)) (psmul p (1, -1)) = (q + p, -p) := by
    apply Prod.ext <;> simp [padd, psmul, Int.mul_neg]
  have hu : pairN (1, 0) = 1 := rfl
  rw [hv, hu, Int.mul_one]
  let c := pairCost (q + p, -p)
  have hc : q ≤ c := by
    have h₁ := abs_lower (q + p)
    have h₂ := abs_lower (-p)
    change q ≤ absInt (q + p) + absInt (-p)
    omega
  have hprod : 0 ≤ (c - q) * (c + q) :=
    Int.mul_nonneg (by omega) (by omega)
  have he : (c - q) * (c + q) = c * c - q * q := by
    simp only [Int.sub_mul, Int.mul_add, Int.mul_comm q c]
    omega
  change q * q ≤ c * c
  omega

theorem not_l1Pair_reciprocity : ¬ l1PairComparison.Reciprocity := by
  intro h
  have e := h (1, 0) (1, -1) l1Pair_forward (-1) 1 (by decide)
  change (4 : Int) ≤ 1 at e
  omega

end DER14600

#check DER14600.MixLaw
#print axioms DER14600.MixLaw
#check DER14600.Keeps
#print axioms DER14600.Keeps
#check DER14600.Split
#print axioms DER14600.Split
#check DER14600.SlotDisjointAdd
#print axioms DER14600.SlotDisjointAdd
#check DER14600.CoprimeCount
#print axioms DER14600.CoprimeCount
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
#check DER14600.witnessCount
#print axioms DER14600.witnessCount
#check DER14600.witnessCount_duplicate
#print axioms DER14600.witnessCount_duplicate
#check DER14600.allOrigins
#print axioms DER14600.allOrigins
#check DER14600.encodeOrigins
#print axioms DER14600.encodeOrigins
#check DER14600.countRead
#print axioms DER14600.countRead
#check DER14600.countRead_eq
#print axioms DER14600.countRead_eq
#check DER14600.observation_counterexample
#print axioms DER14600.observation_counterexample
#check DER14600.mix_incompatible_with_carrier_duplication
#print axioms DER14600.mix_incompatible_with_carrier_duplication
#check DER14600.TwoMoves.Comparison
#print axioms DER14600.TwoMoves.Comparison
#check DER14600.TwoMoves.Comparison.N
#print axioms DER14600.TwoMoves.Comparison.N
#check DER14600.TwoMoves.Comparison.CapacityConservation
#print axioms DER14600.TwoMoves.Comparison.CapacityConservation
#check DER14600.TwoMoves.Comparison.ProbeIndependent
#print axioms DER14600.TwoMoves.Comparison.ProbeIndependent
#check DER14600.TwoMoves.Comparison.Reciprocity
#print axioms DER14600.TwoMoves.Comparison.Reciprocity
#check DER14600.absInt
#print axioms DER14600.absInt
#check DER14600.pairCost
#print axioms DER14600.pairCost
#check DER14600.pairN
#print axioms DER14600.pairN
#check DER14600.l1PairComparison
#print axioms DER14600.l1PairComparison
#check DER14600.not_l1Pair_capacityConservation
#print axioms DER14600.not_l1Pair_capacityConservation
#check DER14600.l1Pair_forward
#print axioms DER14600.l1Pair_forward
#check DER14600.not_l1Pair_reciprocity
#print axioms DER14600.not_l1Pair_reciprocity
