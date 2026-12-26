/-!
# Claim objects for 050 B4, 006 B2, and 006 C5

`phi21` is the minimum sum of stalk Euclidean lengths over gradient repairs.
`dualMax` is the maximum pairing of a divergence-free Euclidean unit witness.
`NCF` is the largest mass dominated by both marginals, divided by the model mass.
`inConvHull` is a convex combination of the eight deterministic atoms.
Carrier standing is the layer of the constructor a process output inhabits.

AuthorityEffect: None.
-/

namespace Aleph.Discovery

def vadd (x y : Rat × Rat) : Rat × Rat := (x.1 + y.1, x.2 + y.2)

def vsub (x y : Rat × Rat) : Rat × Rat := (x.1 - y.1, x.2 - y.2)

def vneg (x : Rat × Rat) : Rat × Rat := (-x.1, -x.2)

def circ3 (e1 e2 e3 : Rat × Rat) : Rat × Rat := vadd (vadd e1 e2) e3

def resA (e p q : Rat × Rat) : Rat × Rat := vsub e (vsub q p)

def resB (e q r : Rat × Rat) : Rat × Rat := vsub e (vsub r q)

def resC (e p r : Rat × Rat) : Rat × Rat := vsub e (vsub p r)

def rpair (x y : Rat × Rat) : Rat := x.1 * y.1 + x.2 * y.2

/-- A nonnegative rational whose square is the squared Euclidean length. -/
structure ENorm (v : Rat × Rat) where
  len : Rat
  nonneg : 0 ≤ len
  sq : len * len = v.1 * v.1 + v.2 * v.2

structure EdgeLens (r1 r2 r3 : Rat × Rat) where
  n1 : ENorm r1
  n2 : ENorm r2
  n3 : ENorm r3

/-- Sum of the three stalk Euclidean lengths. -/
def J21 {r1 r2 r3 : Rat × Rat} (L : EdgeLens r1 r2 r3) : Rat :=
  L.n1.len + L.n2.len + L.n3.len

def gradPair (φ1 φ2 φ3 p q r : Rat × Rat) : Rat :=
  rpair φ1 (vsub q p) + rpair φ2 (vsub r q) + rpair φ3 (vsub p r)

def DivFree (φ1 φ2 φ3 : Rat × Rat) : Prop :=
  ∀ p q r, gradPair φ1 φ2 φ3 p q r = 0

def dualPairing (φ1 φ2 φ3 e1 e2 e3 : Rat × Rat) : Rat :=
  rpair φ1 e1 + rpair φ2 e2 + rpair φ3 e3

def EuclidUnit (φ : Rat × Rat) : Prop :=
  ∃ n : ENorm φ, n.len ≤ 1

/-- `m` is attained as a sum of stalk Euclidean lengths, and no repair is shorter. -/
def phi21 (e1 e2 e3 : Rat × Rat) (m : Rat) : Prop :=
  (∃ p q r, ∃ L : EdgeLens (resA e1 p q) (resB e2 q r) (resC e3 p r), J21 L = m) ∧
    ∀ p q r, ∀ L : EdgeLens (resA e1 p q) (resB e2 q r) (resC e3 p r), m ≤ J21 L

/-- `m` is attained by a divergence-free Euclidean unit witness, and no such witness pairs higher. -/
def dualMax (e1 e2 e3 : Rat × Rat) (m : Rat) : Prop :=
  (∃ φ1 φ2 φ3, DivFree φ1 φ2 φ3 ∧ EuclidUnit φ1 ∧ EuclidUnit φ2 ∧ EuclidUnit φ3 ∧
      dualPairing φ1 φ2 φ3 e1 e2 e3 = m) ∧
    ∀ φ1 φ2 φ3, DivFree φ1 φ2 φ3 → EuclidUnit φ1 → EuclidUnit φ2 → EuclidUnit φ3 →
      dualPairing φ1 φ2 φ3 e1 e2 e3 ≤ m

theorem phi_sq_nonneg (a : Rat) : 0 ≤ a * a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact Rat.mul_nonneg h h
  · have hneg : 0 ≤ -a := by simpa [Rat.neg_zero] using Rat.neg_le_neg h
    rw [show a * a = (-a) * (-a) by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]]
    exact Rat.mul_nonneg hneg hneg

theorem phi_le_add_right {p q : Rat} (hp : 0 ≤ p) : q ≤ q + p := by
  have h := (Rat.add_le_add_left (a := 0) (b := p) (c := q)).mpr hp
  simpa [Rat.add_zero] using h

theorem phi_le_add_left {p q : Rat} (hp : 0 ≤ p) : q ≤ p + q := by
  have h := (Rat.add_le_add_right (a := 0) (b := p) (c := q)).mpr hp
  simpa [Rat.zero_add] using h

theorem phi_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have hleft := (Rat.add_le_add_right (a := a) (b := b) (c := c)).mpr h1
  have hright := (Rat.add_le_add_left (a := c) (b := d) (c := b)).mpr h2
  exact Rat.le_trans hleft hright

theorem phi_sq_sum_zero {a b : Rat} (h : a * a + b * b = 0) : a = 0 ∧ b = 0 := by
  have ha : 0 ≤ a * a := phi_sq_nonneg a
  have hb : 0 ≤ b * b := phi_sq_nonneg b
  have ha0 : a * a = 0 := by
    have hle : a * a ≤ a * a + b * b := phi_le_add_right hb
    rw [h] at hle
    exact Rat.le_antisymm hle ha
  have hb0 : b * b = 0 := by
    have hle : b * b ≤ a * a + b * b := phi_le_add_left ha
    rw [h] at hle
    exact Rat.le_antisymm hle hb
  exact ⟨(Rat.mul_eq_zero.mp ha0).elim id id, (Rat.mul_eq_zero.mp hb0).elim id id⟩

theorem phi_le_of_sq {a b : Rat} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  rcases Rat.le_total (a := a) (b := b) with hab | hba
  · exact hab
  · have ha : 0 ≤ a := Rat.le_trans hb hba
    have hdiff : (a - b) * (a + b) = a * a - b * b := by grind
    have hsub : 0 ≤ a - b := by
      have hstep := (Rat.add_le_add_right (a := b) (b := a) (c := -b)).mpr hba
      rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at hstep
      exact hstep
    have hsum : 0 ≤ a + b := Rat.add_nonneg ha hb
    have hpos : 0 ≤ (a - b) * (a + b) := Rat.mul_nonneg hsub hsum
    have hneg : (a - b) * (a + b) ≤ 0 := by
      rw [hdiff]
      have hstep := (Rat.add_le_add_right (a := a * a) (b := b * b) (c := -(b * b))).mpr h
      rw [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at hstep
      exact hstep
    have hzero : (a - b) * (a + b) = 0 := Rat.le_antisymm hneg hpos
    rcases (Rat.mul_eq_zero).mp hzero with hz | hz
    · have heq : a = b := by
        calc
          a = (a - b) + b := by grind
          _ = 0 + b := by rw [hz]
          _ = b := Rat.zero_add b
      rw [heq]
      exact Rat.le_refl
    · have ha0 : a = 0 := by
        have hle : a ≤ a + b := phi_le_add_right hb
        rw [hz] at hle
        exact Rat.le_antisymm hle ha
      have hb0 : b = 0 := by
        have hle : b ≤ a + b := phi_le_add_left ha
        rw [hz] at hle
        exact Rat.le_antisymm hle hb
      rw [ha0, hb0]
      exact Rat.le_refl

theorem phi_cs_id (a b x y : Rat) :
    (a * x + b * y) * (a * x + b * y) + (a * y - b * x) * (a * y - b * x) =
      (a * a + b * b) * (x * x + y * y) := by
  grind

theorem phi_cs (a b x y : Rat) :
    (a * x + b * y) * (a * x + b * y) ≤ (a * a + b * b) * (x * x + y * y) := by
  have hle : (a * x + b * y) * (a * x + b * y) ≤
      (a * x + b * y) * (a * x + b * y) + (a * y - b * x) * (a * y - b * x) :=
    phi_le_add_right (phi_sq_nonneg (a * y - b * x))
  exact Rat.le_trans hle (by rw [phi_cs_id a b x y]; exact Rat.le_refl)

theorem len_prod_sq (p q : Rat) : (p * p) * (q * q) = (p * q) * (p * q) := by
  grind

theorem rpair_le_len {φ v : Rat × Rat} (nφ : ENorm φ) (nv : ENorm v) :
    rpair φ v ≤ nφ.len * nv.len := by
  have hcs := phi_cs φ.1 φ.2 v.1 v.2
  rw [← nφ.sq, ← nv.sq, len_prod_sq] at hcs
  exact phi_le_of_sq (Rat.mul_nonneg nφ.nonneg nv.nonneg) hcs

theorem rpair_le_of_unit {φ v : Rat × Rat} (nφ : ENorm φ) (nv : ENorm v)
    (hu : nφ.len ≤ 1) : rpair φ v ≤ nv.len := by
  have hmul := Rat.mul_le_mul_of_nonneg_right hu nv.nonneg
  rw [Rat.one_mul] at hmul
  exact Rat.le_trans (rpair_le_len nφ nv) hmul

theorem rat_zero_le_one : (0 : Rat) ≤ 1 := by
  rw [← Rat.natCast_ofNat (a := 1)]
  exact Rat.natCast_nonneg

theorem sq_div (c L : Rat) : (c / L) * (c / L) = (c * c) / (L * L) := by
  grind

theorem sq_over_self (L : Rat) (hL : L ≠ 0) : (L * L) / L = L := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel L hL, Rat.mul_one]

theorem div_self_one (L : Rat) (hL : L ≠ 0) : (L * L) / (L * L) = 1 := by
  have hne : L * L ≠ 0 := by
    intro h
    rcases (Rat.mul_eq_zero).mp h with hz | hz
    · exact hL hz
    · exact hL hz
  rw [Rat.div_def, Rat.mul_inv_cancel (L * L) hne]

def enormZero : ENorm ((0 : Rat), 0) where
  len := 0
  nonneg := Rat.le_refl
  sq := by simp [Rat.mul_zero, Rat.add_zero]

def ENorm.ofEq {v w : Rat × Rat} (h : v = w) (n : ENorm v) : ENorm w where
  len := n.len
  nonneg := n.nonneg
  sq := by simpa [h] using n.sq

theorem enorm_len_zero {v : Rat × Rat} (n : ENorm v) (h : n.len = 0) : v = (0, 0) := by
  have hsq := n.sq
  rw [h] at hsq
  have h0 : (0 : Rat) * 0 = 0 := by simp [Rat.mul_zero]
  rw [h0] at hsq
  obtain ⟨ha, hb⟩ := phi_sq_sum_zero hsq.symm
  exact Prod.ext ha hb

def unitVec (c : Rat × Rat) (n : ENorm c) : Rat × Rat :=
  if n.len = 0 then (0, 0) else (c.1 / n.len, c.2 / n.len)

theorem unit_len_sq (c : Rat × Rat) (n : ENorm c) (hL : n.len ≠ 0) :
    (c.1 / n.len) * (c.1 / n.len) + (c.2 / n.len) * (c.2 / n.len) = 1 := by
  rw [sq_div, sq_div]
  have hadd :
      (c.1 * c.1) / (n.len * n.len) + (c.2 * c.2) / (n.len * n.len) =
        (c.1 * c.1 + c.2 * c.2) / (n.len * n.len) := by
    rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.div_def]
  rw [hadd, ← n.sq]
  exact div_self_one n.len hL

theorem unit_pairs (c : Rat × Rat) (n : ENorm c) (hL : n.len ≠ 0) :
    rpair (c.1 / n.len, c.2 / n.len) c = n.len := by
  have h1 : (c.1 / n.len) * c.1 = (c.1 * c.1) / n.len := by grind
  have h2 : (c.2 / n.len) * c.2 = (c.2 * c.2) / n.len := by grind
  have hadd : (c.1 * c.1) / n.len + (c.2 * c.2) / n.len =
      (c.1 * c.1 + c.2 * c.2) / n.len := by
    rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.div_def]
  simp only [rpair]
  rw [h1, h2, hadd, ← n.sq]
  exact sq_over_self n.len hL

def unitNorm (c : Rat × Rat) (n : ENorm c) : ENorm (unitVec c n) :=
  if hL : n.len = 0 then
    { len := 0
      nonneg := Rat.le_refl
      sq := by simp [unitVec, hL, Rat.mul_zero, Rat.add_zero] }
  else
    { len := 1
      nonneg := rat_zero_le_one
      sq := by simp [unitVec, hL]; exact (unit_len_sq c n hL).symm }

theorem unitNorm_bound (c : Rat × Rat) (n : ENorm c) : (unitNorm c n).len ≤ 1 := by
  by_cases hL : n.len = 0
  · simp [unitNorm, hL, rat_zero_le_one]
  · simp [unitNorm, hL]

theorem unit_pair_len (c : Rat × Rat) (n : ENorm c) :
    rpair (unitVec c n) c = n.len := by
  by_cases hL : n.len = 0
  · have hv : c = (0, 0) := enorm_len_zero n hL
    simp [unitVec, rpair, hL, hv, Rat.mul_zero, Rat.add_zero]
  · simp [unitVec, hL]
    exact unit_pairs c n hL

def concQ (e2 e3 : Rat × Rat) : Rat × Rat := vneg (vadd e2 e3)

def concR (e3 : Rat × Rat) : Rat × Rat := vneg e3

theorem conc_resA (e1 e2 e3 : Rat × Rat) :
    resA e1 (0, 0) (concQ e2 e3) = circ3 e1 e2 e3 := by
  apply Prod.ext <;> simp [resA, concQ, vsub, vneg, vadd, circ3] <;> grind

theorem conc_resB (e2 e3 : Rat × Rat) :
    resB e2 (concQ e2 e3) (concR e3) = (0, 0) := by
  apply Prod.ext <;> simp [resB, concQ, concR, vsub, vneg, vadd] <;> grind

theorem conc_resC (e3 : Rat × Rat) :
    resC e3 (0, 0) (concR e3) = (0, 0) := by
  apply Prod.ext <;> simp [resC, concR, vsub, vneg] <;> grind

theorem concentrated_cost (e1 e2 e3 : Rat × Rat) (n : ENorm (circ3 e1 e2 e3)) :
    ∃ p q r, ∃ L : EdgeLens (resA e1 p q) (resB e2 q r) (resC e3 p r), J21 L = n.len := by
  refine ⟨(0, 0), concQ e2 e3, concR e3, ⟨{
      n1 := ENorm.ofEq (conc_resA e1 e2 e3).symm n
      n2 := ENorm.ofEq (conc_resB e2 e3).symm enormZero
      n3 := ENorm.ofEq (conc_resC e3).symm enormZero
    }, ?_⟩⟩
  simp [J21, ENorm.ofEq, enormZero, Rat.add_zero]

theorem res_sum (e1 e2 e3 p q r : Rat × Rat) :
    vadd (vadd (resA e1 p q) (resB e2 q r)) (resC e3 p r) = circ3 e1 e2 e3 := by
  apply Prod.ext <;> simp [vadd, resA, resB, resC, vsub, circ3] <;> grind

theorem rpair_res_sum (φ e1 e2 e3 p q r : Rat × Rat) :
    rpair φ (resA e1 p q) + rpair φ (resB e2 q r) + rpair φ (resC e3 p r) =
      rpair φ (circ3 e1 e2 e3) := by
  simp [rpair, resA, resB, resC, vsub, circ3, vadd]
  grind

theorem repair_at_least (e1 e2 e3 : Rat × Rat) (n : ENorm (circ3 e1 e2 e3))
    (p q r : Rat × Rat)
    (L : EdgeLens (resA e1 p q) (resB e2 q r) (resC e3 p r)) : n.len ≤ J21 L := by
  have hsum := rpair_res_sum (unitVec (circ3 e1 e2 e3) n) e1 e2 e3 p q r
  rw [unit_pair_len (circ3 e1 e2 e3) n] at hsum
  have hu := unitNorm_bound (circ3 e1 e2 e3) n
  have h1 := rpair_le_of_unit (unitNorm (circ3 e1 e2 e3) n) L.n1 hu
  have h2 := rpair_le_of_unit (unitNorm (circ3 e1 e2 e3) n) L.n2 hu
  have h3 := rpair_le_of_unit (unitNorm (circ3 e1 e2 e3) n) L.n3 hu
  have h123 := phi_add_le_add (phi_add_le_add h1 h2) h3
  have hJ : rpair (unitVec (circ3 e1 e2 e3) n) (resA e1 p q) +
      rpair (unitVec (circ3 e1 e2 e3) n) (resB e2 q r) +
      rpair (unitVec (circ3 e1 e2 e3) n) (resC e3 p r) ≤ J21 L := by
    simpa [J21] using h123
  rw [hsum] at hJ
  exact hJ

theorem divFree_const (φ : Rat × Rat) : DivFree φ φ φ := by
  intro p q r
  simp [gradPair, rpair, vsub]
  grind

theorem dual_const (φ e1 e2 e3 : Rat × Rat) :
    dualPairing φ φ φ e1 e2 e3 = rpair φ (circ3 e1 e2 e3) := by
  simp [dualPairing, rpair, circ3, vadd]
  grind

theorem dual_attained (e1 e2 e3 : Rat × Rat) (n : ENorm (circ3 e1 e2 e3)) :
    ∃ φ1 φ2 φ3, DivFree φ1 φ2 φ3 ∧ EuclidUnit φ1 ∧ EuclidUnit φ2 ∧ EuclidUnit φ3 ∧
      dualPairing φ1 φ2 φ3 e1 e2 e3 = n.len := by
  let φ := unitVec (circ3 e1 e2 e3) n
  refine ⟨φ, φ, φ, divFree_const φ, ?_, ?_, ?_, ?_⟩
  · exact ⟨unitNorm (circ3 e1 e2 e3) n, unitNorm_bound (circ3 e1 e2 e3) n⟩
  · exact ⟨unitNorm (circ3 e1 e2 e3) n, unitNorm_bound (circ3 e1 e2 e3) n⟩
  · exact ⟨unitNorm (circ3 e1 e2 e3) n, unitNorm_bound (circ3 e1 e2 e3) n⟩
  · rw [dual_const, unit_pair_len]

theorem dual_as_res (φ1 φ2 φ3 e1 e2 e3 p q r : Rat × Rat) :
    dualPairing φ1 φ2 φ3 e1 e2 e3 =
      rpair φ1 (resA e1 p q) + rpair φ2 (resB e2 q r) + rpair φ3 (resC e3 p r) +
        gradPair φ1 φ2 φ3 p q r := by
  simp [dualPairing, gradPair, rpair, resA, resB, resC, vsub]
  grind

theorem rpair_zero (φ : Rat × Rat) : rpair φ (0, 0) = 0 := by
  simp [rpair, Rat.mul_zero, Rat.add_zero]

theorem dual_le_len (e1 e2 e3 : Rat × Rat) (n : ENorm (circ3 e1 e2 e3))
    (φ1 φ2 φ3 : Rat × Rat) (hdiv : DivFree φ1 φ2 φ3)
    (u1 : EuclidUnit φ1) (_u2 : EuclidUnit φ2) (_u3 : EuclidUnit φ3) :
    dualPairing φ1 φ2 φ3 e1 e2 e3 ≤ n.len := by
  rcases u1 with ⟨n1, hn1⟩
  have hid := dual_as_res φ1 φ2 φ3 e1 e2 e3 (0, 0) (concQ e2 e3) (concR e3)
  have hgrad : gradPair φ1 φ2 φ3 (0, 0) (concQ e2 e3) (concR e3) = 0 := hdiv _ _ _
  rw [hgrad, Rat.add_zero] at hid
  rw [conc_resA, conc_resB, conc_resC, rpair_zero, rpair_zero, Rat.add_zero, Rat.add_zero] at hid
  rw [hid]
  exact rpair_le_of_unit n1 n hn1

/-- 050 B4. For a circulation that admits a rational Euclidean length, the minimum
sum of stalk lengths equals the maximum divergence-free unit pairing, and both
equal that length. -/
theorem po050_b4 (e1 e2 e3 : Rat × Rat) (hcirc : ENorm (circ3 e1 e2 e3)) :
    ∃ m,
      ((∃ p q r, ∃ L : EdgeLens (resA e1 p q) (resB e2 q r) (resC e3 p r),
          L.n1.len + L.n2.len + L.n3.len = m) ∧
        ∀ p q r, ∀ L : EdgeLens (resA e1 p q) (resB e2 q r) (resC e3 p r),
          m ≤ L.n1.len + L.n2.len + L.n3.len) ∧
      ((∃ φ1 φ2 φ3,
          (∀ p q r, gradPair φ1 φ2 φ3 p q r = 0) ∧
            (∃ n : ENorm φ1, n.len ≤ 1) ∧ (∃ n : ENorm φ2, n.len ≤ 1) ∧
              (∃ n : ENorm φ3, n.len ≤ 1) ∧
                dualPairing φ1 φ2 φ3 e1 e2 e3 = m) ∧
        ∀ φ1 φ2 φ3, (∀ p q r, gradPair φ1 φ2 φ3 p q r = 0) →
          (∃ n : ENorm φ1, n.len ≤ 1) → (∃ n : ENorm φ2, n.len ≤ 1) →
            (∃ n : ENorm φ3, n.len ≤ 1) →
              dualPairing φ1 φ2 φ3 e1 e2 e3 ≤ m) ∧
        m = hcirc.len := by
  refine ⟨hcirc.len, ?_, ?_, rfl⟩
  · exact ⟨concentrated_cost e1 e2 e3 hcirc, fun p q r L =>
      repair_at_least e1 e2 e3 hcirc p q r L⟩
  · exact ⟨dual_attained e1 e2 e3 hcirc, fun φ1 φ2 φ3 hdiv u1 u2 u3 =>
      dual_le_len e1 e2 e3 hcirc φ1 φ2 φ3 hdiv u1 u2 u3⟩

theorem euclid_sq_345 : (5 : Rat) * 5 = 3 * 3 + 4 * 4 := by
  have mul55 : (5 : Rat) * 5 = 25 := by
    rw [← Rat.natCast_ofNat (a := 5), (Rat.natCast_mul 5 5).symm]
    exact (Rat.natCast_ofNat (a := 25)).symm
  have mul33 : (3 : Rat) * 3 = 9 := by
    rw [← Rat.natCast_ofNat (a := 3), (Rat.natCast_mul 3 3).symm]
    exact (Rat.natCast_ofNat (a := 9)).symm
  have mul44 : (4 : Rat) * 4 = 16 := by
    rw [← Rat.natCast_ofNat (a := 4), (Rat.natCast_mul 4 4).symm]
    exact (Rat.natCast_ofNat (a := 16)).symm
  have add916 : (9 : Rat) + 16 = 25 := by
    rw [← Rat.natCast_ofNat (a := 9), ← Rat.natCast_ofNat (a := 16), ← Rat.natCast_add]
    exact (Rat.natCast_ofNat (a := 25)).symm
  rw [mul55, mul33, mul44, add916]

theorem rat_zero_le_five : (0 : Rat) ≤ 5 := by
  rw [← Rat.natCast_ofNat (a := 5)]
  exact Rat.natCast_nonneg

theorem rat_five_ne_seven : (5 : Rat) ≠ 3 + 4 := by
  intro h
  have add34 : (3 : Rat) + 4 = 7 := by
    rw [← Rat.natCast_ofNat (a := 3), ← Rat.natCast_ofNat (a := 4), ← Rat.natCast_add]
    exact (Rat.natCast_ofNat (a := 7)).symm
  rw [add34] at h
  have : (5 : Nat) = 7 := by exact_mod_cast h
  cases this

/-- The Euclidean length of `(3, 4)` is `5`, which is not the coordinate sum `7`. -/
theorem euclidean_345 : ∃ n : ENorm ((3 : Rat), 4), n.len = 5 ∧ n.len ≠ 3 + 4 := by
  refine ⟨⟨5, rat_zero_le_five, euclid_sq_345⟩, rfl, rat_five_ne_seven⟩

/-! ## 006 B2. NCF is a function of the two marginal tables. -/

def jointAB (μ : Bool → Bool → Bool → Nat) (a b : Bool) : Nat :=
  μ a b false + μ a b true

def jointBC (μ : Bool → Bool → Bool → Nat) (b c : Bool) : Nat :=
  μ false b c + μ true b c

def hasGlobalSection (ab bc : Bool → Bool → Nat) : Prop :=
  ∃ μ : Bool → Bool → Bool → Nat,
    (∀ a b, jointAB μ a b = ab a b) ∧ ∀ b c, jointBC μ b c = bc b c

def jointTotal (μ : Bool → Bool → Bool → Nat) : Nat :=
  μ false false false + μ false false true + μ false true false + μ false true true +
    μ true false false + μ true false true + μ true true false + μ true true true

def tableSum (t : Bool → Bool → Nat) : Nat :=
  t false false + t false true + t true false + t true true

def bMargAB (ab : Bool → Bool → Nat) (b : Bool) : Nat :=
  ab false b + ab true b

def bMargBC (bc : Bool → Bool → Nat) (b : Bool) : Nat :=
  bc b false + bc b true

def modelMass (ab bc : Bool → Bool → Nat) : Nat :=
  max (tableSum ab) (tableSum bc)

/-- Largest Nat mass whose B-marginal is dominated by both models. -/
def dominated (ab bc : Bool → Bool → Nat) : Nat :=
  min (bMargAB ab false) (bMargBC bc false) + min (bMargAB ab true) (bMargBC bc true)

/-- Noncontextual fraction of the model. The empty model has fraction one. -/
def NCF (ab bc : Bool → Bool → Nat) : Rat :=
  if modelMass ab bc = 0 then 1 else (dominated ab bc : Rat) / (modelMass ab bc : Rat)

def onAtom (x y z a b c : Bool) : Rat :=
  if a = x && b = y && c = z then 1 else 0

/-- Mixture of the eight deterministic global assignments. -/
def atomMix (lam : Bool → Bool → Bool → Rat) (a b c : Bool) : Rat :=
  lam false false false * onAtom false false false a b c +
    lam false false true * onAtom false false true a b c +
    lam false true false * onAtom false true false a b c +
    lam false true true * onAtom false true true a b c +
    lam true false false * onAtom true false false a b c +
    lam true false true * onAtom true false true a b c +
    lam true true false * onAtom true true false a b c +
    lam true true true * onAtom true true true a b c

def atomSum (lam : Bool → Bool → Bool → Rat) : Rat :=
  lam false false false + lam false false true + lam false true false + lam false true true +
    lam true false false + lam true false true + lam true true false + lam true true true

/-- The normalized model is a convex combination of the eight atoms, or both tables are empty. -/
def inConvHull (ab bc : Bool → Bool → Nat) : Prop :=
  modelMass ab bc = 0 ∨
    ∃ lam : Bool → Bool → Bool → Rat,
      (∀ a b c, 0 ≤ lam a b c) ∧
        atomSum lam = 1 ∧
          (∀ a b, atomMix lam a b false + atomMix lam a b true =
            (ab a b : Rat) / (modelMass ab bc : Rat)) ∧
            ∀ b c, atomMix lam false b c + atomMix lam true b c =
              (bc b c : Rat) / (modelMass ab bc : Rat)

theorem table_bmarg (ab : Bool → Bool → Nat) :
    tableSum ab = bMargAB ab false + bMargAB ab true := by
  simp [tableSum, bMargAB]
  omega

theorem table_bmarg_bc (bc : Bool → Bool → Nat) :
    tableSum bc = bMargBC bc false + bMargBC bc true := by
  simp [tableSum, bMargBC]
  omega

theorem dominated_le_ab (ab bc : Bool → Bool → Nat) : dominated ab bc ≤ tableSum ab := by
  rw [table_bmarg]
  exact Nat.add_le_add (Nat.min_le_left _ _) (Nat.min_le_left _ _)

theorem dominated_le_bc (ab bc : Bool → Bool → Nat) : dominated ab bc ≤ tableSum bc := by
  rw [table_bmarg_bc, dominated, Nat.min_comm (bMargAB ab false), Nat.min_comm (bMargAB ab true)]
  exact Nat.add_le_add (Nat.min_le_left _ _) (Nat.min_le_left _ _)

theorem rat_div_eq_one {n m : Nat} (hm : m ≠ 0) (h : (n : Rat) / (m : Rat) = 1) : n = m := by
  rw [Rat.div_def] at h
  have h' := congrArg (fun z => z * (m : Rat)) h
  have hne : (m : Rat) ≠ 0 := by exact_mod_cast hm
  rw [Rat.mul_assoc, Rat.inv_mul_cancel (m : Rat) hne, Rat.mul_one, Rat.one_mul] at h'
  exact_mod_cast h'

theorem rat_div_cancel {n k m : Nat} (hm : m ≠ 0)
    (h : (n : Rat) / (m : Rat) = (k : Rat) / (m : Rat)) : n = k := by
  rw [Rat.div_def, Rat.div_def] at h
  have h' := congrArg (fun z => z * (m : Rat)) h
  have hne : (m : Rat) ≠ 0 := by exact_mod_cast hm
  rw [Rat.mul_assoc, Rat.inv_mul_cancel (m : Rat) hne, Rat.mul_one, Rat.mul_assoc,
    Rat.inv_mul_cancel (m : Rat) hne, Rat.mul_one] at h'
  exact_mod_cast h'

theorem mass_zero_tables (ab bc : Bool → Bool → Nat) (h : modelMass ab bc = 0) :
    tableSum ab = 0 ∧ tableSum bc = 0 := by
  simp [modelMass] at h
  omega

theorem cells_of_sum_zero (t : Bool → Bool → Nat) (h : tableSum t = 0) : ∀ a b, t a b = 0 := by
  have h0 : t false false = 0 ∧ t false true = 0 ∧ t true false = 0 ∧ t true true = 0 := by
    simp [tableSum] at h
    omega
  intro a b
  cases a <;> cases b
  · exact h0.1
  · exact h0.2.1
  · exact h0.2.2.1
  · exact h0.2.2.2

def zeroJoint : Bool → Bool → Bool → Nat := fun _ _ _ => 0

theorem zero_is_section (ab bc : Bool → Bool → Nat) (ha : tableSum ab = 0) (hb : tableSum bc = 0) :
    hasGlobalSection ab bc := by
  refine ⟨zeroJoint, ?_, ?_⟩
  · intro a b
    simp [jointAB, zeroJoint, cells_of_sum_zero ab ha a b]
  · intro b c
    simp [jointBC, zeroJoint, cells_of_sum_zero bc hb b c]

theorem section_bmarg (ab bc : Bool → Bool → Nat) (μ : Bool → Bool → Bool → Nat)
    (hab : ∀ a b, jointAB μ a b = ab a b) (hbc : ∀ b c, jointBC μ b c = bc b c) (b : Bool) :
    bMargAB ab b = bMargBC bc b := by
  cases b
  · simp only [bMargAB, bMargBC, ← hab false false, ← hab true false,
      ← hbc false false, ← hbc false true, jointAB, jointBC]
    omega
  · simp only [bMargAB, bMargBC, ← hab false true, ← hab true true,
      ← hbc true false, ← hbc true true, jointAB, jointBC]
    omega

theorem section_ab_total (ab : Bool → Bool → Nat) (μ : Bool → Bool → Bool → Nat)
    (hab : ∀ a b, jointAB μ a b = ab a b) : tableSum ab = jointTotal μ := by
  simp only [tableSum, ← hab false false, ← hab false true, ← hab true false, ← hab true true,
    jointAB, jointTotal]
  omega

theorem section_bc_total (bc : Bool → Bool → Nat) (μ : Bool → Bool → Bool → Nat)
    (hbc : ∀ b c, jointBC μ b c = bc b c) : tableSum bc = jointTotal μ := by
  simp only [tableSum, ← hbc false false, ← hbc false true, ← hbc true false, ← hbc true true,
    jointBC, jointTotal]
  omega

theorem ncf_of_section (ab bc : Bool → Bool → Nat) (h : hasGlobalSection ab bc) : NCF ab bc = 1 := by
  rcases h with ⟨μ, hab, hbc⟩
  have habt := section_ab_total ab μ hab
  have hbct := section_bc_total bc μ hbc
  have hmass : modelMass ab bc = jointTotal μ := by
    simp [modelMass, habt, hbct]
  have h0 := section_bmarg ab bc μ hab hbc false
  have h1 := section_bmarg ab bc μ hab hbc true
  have hdom : dominated ab bc = jointTotal μ := by
    simp only [dominated, h0, h1, Nat.min_self]
    rw [← table_bmarg_bc, hbct]
  by_cases hz : modelMass ab bc = 0
  · simp [NCF, hz]
  · rw [NCF, if_neg hz, hdom, hmass, Rat.div_def]
    exact Rat.mul_inv_cancel (jointTotal μ : Rat) (by exact_mod_cast fun h0 => hz (hmass.trans h0))

def transportCell (s0 s1 d0 _d1 : Nat) : Nat × Nat × Nat × Nat :=
  if s0 ≤ d0 then (s0, 0, d0 - s0, s1 - (d0 - s0)) else (d0, s0 - d0, 0, s1)

theorem transport_margins (s0 s1 d0 d1 : Nat) (h : s0 + s1 = d0 + d1) :
    (transportCell s0 s1 d0 d1).1 + (transportCell s0 s1 d0 d1).2.1 = s0 ∧
      (transportCell s0 s1 d0 d1).2.2.1 + (transportCell s0 s1 d0 d1).2.2.2 = s1 ∧
        (transportCell s0 s1 d0 d1).1 + (transportCell s0 s1 d0 d1).2.2.1 = d0 ∧
          (transportCell s0 s1 d0 d1).2.1 + (transportCell s0 s1 d0 d1).2.2.2 = d1 := by
  unfold transportCell
  by_cases hle : s0 ≤ d0
  · rw [if_pos hle]
    dsimp
    omega
  · rw [if_neg hle]
    dsimp
    omega

def glue (ab bc : Bool → Bool → Nat) (a b c : Bool) : Nat :=
  let s0 := ab false b
  let s1 := ab true b
  let d0 := bc b false
  if s0 ≤ d0 then
    if a then
      if c then s1 - (d0 - s0) else d0 - s0
    else
      if c then 0 else s0
  else
    if a then
      if c then s1 else 0
    else
      if c then s0 - d0 else d0

theorem glue_ab (ab bc : Bool → Bool → Nat)
    (hmar : ∀ b, ab false b + ab true b = bc b false + bc b true) (a b : Bool) :
    jointAB (glue ab bc) a b = ab a b := by
  have h := hmar b
  cases a <;> by_cases hle : ab false b ≤ bc b false <;>
    simp [jointAB, glue, hle] <;> omega

theorem glue_bc (ab bc : Bool → Bool → Nat)
    (hmar : ∀ b, ab false b + ab true b = bc b false + bc b true) (b c : Bool) :
    jointBC (glue ab bc) b c = bc b c := by
  have h := hmar b
  cases c <;> by_cases hle : ab false b ≤ bc b false <;>
    simp [jointBC, glue, hle] <;> omega

theorem min_sum_eq (a b c d : Nat) (h : min a c + min b d = a + b) : a ≤ c ∧ b ≤ d := by
  have hx : min a c = a := by omega
  have hy : min b d = b := by omega
  constructor
  · simpa [hx] using Nat.min_le_right a c
  · simpa [hy] using Nat.min_le_right b d

theorem section_of_ncf (ab bc : Bool → Bool → Nat) (hN : NCF ab bc = 1) :
    hasGlobalSection ab bc := by
  by_cases hz : modelMass ab bc = 0
  · obtain ⟨ha, hb⟩ := mass_zero_tables ab bc hz
    exact zero_is_section ab bc ha hb
  · have hdiv : (dominated ab bc : Rat) / (modelMass ab bc : Rat) = 1 := by
      simpa [NCF, hz] using hN
    have heq : dominated ab bc = modelMass ab bc := rat_div_eq_one hz hdiv
    have hab_le : tableSum ab ≤ modelMass ab bc := Nat.le_max_left _ _
    have hbc_le : tableSum bc ≤ modelMass ab bc := Nat.le_max_right _ _
    have hab_eq : tableSum ab = modelMass ab bc := by
      have hdom := dominated_le_ab ab bc
      omega
    have hbc_eq : tableSum bc = modelMass ab bc := by
      have hdom := dominated_le_bc ab bc
      omega
    have hdom_ab : dominated ab bc = bMargAB ab false + bMargAB ab true := by
      rw [heq, ← hab_eq, table_bmarg]
    have hdom_bc : dominated ab bc = bMargBC bc false + bMargBC bc true := by
      rw [heq, ← hbc_eq, table_bmarg_bc]
    obtain ⟨hle0, hle1⟩ := min_sum_eq (bMargAB ab false) (bMargAB ab true)
      (bMargBC bc false) (bMargBC bc true) (by simpa [dominated] using hdom_ab)
    have hflip : min (bMargBC bc false) (bMargAB ab false) +
        min (bMargBC bc true) (bMargAB ab true) = bMargBC bc false + bMargBC bc true := by
      simpa [dominated, Nat.min_comm] using hdom_bc
    obtain ⟨hge0, hge1⟩ := min_sum_eq (bMargBC bc false) (bMargBC bc true)
      (bMargAB ab false) (bMargAB ab true) hflip
    have hm0 : bMargAB ab false = bMargBC bc false := by omega
    have hm1 : bMargAB ab true = bMargBC bc true := by omega
    have hmar : ∀ b, ab false b + ab true b = bc b false + bc b true := by
      intro b
      cases b
      · simpa [bMargAB, bMargBC] using hm0
      · simpa [bMargAB, bMargBC] using hm1
    exact ⟨glue ab bc, glue_ab ab bc hmar, glue_bc ab bc hmar⟩

theorem atomMix_eq (lam : Bool → Bool → Bool → Rat) (a b c : Bool) :
    atomMix lam a b c = lam a b c := by
  cases a <;> cases b <;> cases c <;>
    simp [atomMix, onAtom, Rat.add_zero, Rat.zero_add]

theorem mul_nonpos_of_signs {a b : Rat} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  have hb' : 0 ≤ -b := by simpa [Rat.neg_zero] using Rat.neg_le_neg hb
  have hprod : 0 ≤ a * -b := Rat.mul_nonneg ha hb'
  have hsign : a * b = -(a * -b) := by grind
  rw [hsign]
  simpa [Rat.neg_zero] using Rat.neg_le_neg hprod

theorem inv_nonneg_of_nonneg {a : Rat} (ha : 0 ≤ a) : 0 ≤ a⁻¹ := by
  rcases Rat.le_total (a := 0) (b := a⁻¹) with h | h
  · exact h
  · by_cases hz : a = 0
    · simp [hz]
    · have hmul : a * a⁻¹ ≤ 0 := mul_nonpos_of_signs ha h
      rw [Rat.mul_inv_cancel a hz] at hmul
      have hone : ¬ ((1 : Rat) ≤ 0) := by
        intro hle
        have hnat : (1 : Nat) ≤ 0 := by exact_mod_cast hle
        omega
      exact absurd hmul hone

theorem nat_div_nonneg (k m : Nat) : 0 ≤ (k : Rat) / (m : Rat) := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg Rat.natCast_nonneg (inv_nonneg_of_nonneg Rat.natCast_nonneg)

theorem eight_div (a b c d e f g h : Nat) (m : Rat) :
    (a : Rat) / m + (b : Rat) / m + (c : Rat) / m + (d : Rat) / m + (e : Rat) / m +
        (f : Rat) / m + (g : Rat) / m + (h : Rat) / m =
      ((a + b + c + d + e + f + g + h : Nat) : Rat) / m := by
  grind

theorem section_in_hull (ab bc : Bool → Bool → Nat) (h : hasGlobalSection ab bc) :
    inConvHull ab bc := by
  by_cases hz : modelMass ab bc = 0
  · exact Or.inl hz
  · rcases h with ⟨μ, hab, hbc⟩
    have habt := section_ab_total ab μ hab
    have hmass : modelMass ab bc = jointTotal μ := by
      have hbct := section_bc_total bc μ hbc
      simp [modelMass, habt, hbct]
    have hpos : jointTotal μ ≠ 0 := fun h0 => hz (hmass.trans h0)
    let lam : Bool → Bool → Bool → Rat := fun a b c => (μ a b c : Rat) / (modelMass ab bc : Rat)
    refine Or.inr ⟨lam, ?_, ?_, ?_, ?_⟩
    · intro a b c
      exact nat_div_nonneg (μ a b c) (modelMass ab bc)
    · rw [show atomSum lam =
          (μ false false false : Rat) / (modelMass ab bc : Rat) +
            (μ false false true : Rat) / (modelMass ab bc : Rat) +
            (μ false true false : Rat) / (modelMass ab bc : Rat) +
            (μ false true true : Rat) / (modelMass ab bc : Rat) +
            (μ true false false : Rat) / (modelMass ab bc : Rat) +
            (μ true false true : Rat) / (modelMass ab bc : Rat) +
            (μ true true false : Rat) / (modelMass ab bc : Rat) +
            (μ true true true : Rat) / (modelMass ab bc : Rat) from by simp [atomSum, lam]]
      rw [eight_div (μ false false false) (μ false false true) (μ false true false)
        (μ false true true) (μ true false false) (μ true false true) (μ true true false)
        (μ true true true) (modelMass ab bc : Rat)]
      have htot : μ false false false + μ false false true + μ false true false + μ false true true +
          μ true false false + μ true false true + μ true true false + μ true true true =
          jointTotal μ := by simp [jointTotal]
      rw [htot, ← hmass, Rat.div_def]
      exact Rat.mul_inv_cancel (modelMass ab bc : Rat) (by exact_mod_cast hz)
    · intro a b
      simp only [atomMix_eq, lam]
      have hcells : (μ a b false : Rat) / (modelMass ab bc : Rat) +
          (μ a b true : Rat) / (modelMass ab bc : Rat) =
          ((μ a b false + μ a b true : Nat) : Rat) / (modelMass ab bc : Rat) := by
        grind
      rw [hcells]
      have hμ : μ a b false + μ a b true = ab a b := by simpa [jointAB] using hab a b
      rw [hμ]
    · intro b c
      simp only [atomMix_eq, lam]
      have hcells : (μ false b c : Rat) / (modelMass ab bc : Rat) +
          (μ true b c : Rat) / (modelMass ab bc : Rat) =
          ((μ false b c + μ true b c : Nat) : Rat) / (modelMass ab bc : Rat) := by
        grind
      rw [hcells]
      have hμ : μ false b c + μ true b c = bc b c := by simpa [jointBC] using hbc b c
      rw [hμ]

theorem hull_margins (ab bc : Bool → Bool → Nat) (h : inConvHull ab bc) :
    hasGlobalSection ab bc := by
  cases h with
  | inl hz =>
    obtain ⟨ha, hb⟩ := mass_zero_tables ab bc hz
    exact zero_is_section ab bc ha hb
  | inr hlam =>
    rcases hlam with ⟨lam, _hnn, hsum, hab, hbc⟩
    by_cases hz : modelMass ab bc = 0
    · obtain ⟨ha, hb⟩ := mass_zero_tables ab bc hz
      exact zero_is_section ab bc ha hb
    · have hpair (a b : Bool) :
          (ab a b : Rat) / (modelMass ab bc : Rat) =
            atomMix lam a b false + atomMix lam a b true := (hab a b).symm
      have hpair_bc (b c : Bool) :
          (bc b c : Rat) / (modelMass ab bc : Rat) =
            atomMix lam false b c + atomMix lam true b c := (hbc b c).symm
      have htotal_rat : (tableSum ab : Rat) / (modelMass ab bc : Rat) = atomSum lam := by
        have hdef : tableSum ab =
            ab false false + ab false true + ab true false + ab true true := by simp [tableSum]
        have h4 : (ab false false : Rat) / (modelMass ab bc : Rat) +
            (ab false true : Rat) / (modelMass ab bc : Rat) +
            (ab true false : Rat) / (modelMass ab bc : Rat) +
            (ab true true : Rat) / (modelMass ab bc : Rat) =
            ((ab false false + ab false true + ab true false + ab true true : Nat) : Rat) /
              (modelMass ab bc : Rat) := by grind
        rw [hdef, ← h4]
        simp only [hpair false false, hpair false true, hpair true false, hpair true true,
          atomMix_eq, atomSum]
        ac_rfl
      rw [hsum] at htotal_rat
      have hab_mass : tableSum ab = modelMass ab bc := rat_div_eq_one hz htotal_rat
      have htotal_bc : (tableSum bc : Rat) / (modelMass ab bc : Rat) = atomSum lam := by
        have hdef : tableSum bc =
            bc false false + bc false true + bc true false + bc true true := by simp [tableSum]
        have h4 : (bc false false : Rat) / (modelMass ab bc : Rat) +
            (bc false true : Rat) / (modelMass ab bc : Rat) +
            (bc true false : Rat) / (modelMass ab bc : Rat) +
            (bc true true : Rat) / (modelMass ab bc : Rat) =
            ((bc false false + bc false true + bc true false + bc true true : Nat) : Rat) /
              (modelMass ab bc : Rat) := by grind
        rw [hdef, ← h4]
        simp only [hpair_bc false false, hpair_bc false true, hpair_bc true false,
          hpair_bc true true, atomMix_eq, atomSum]
        ac_rfl
      rw [hsum] at htotal_bc
      have hbc_mass : tableSum bc = modelMass ab bc := rat_div_eq_one hz htotal_bc
      have hmar_rat (b : Bool) :
          (bMargAB ab b : Rat) / (modelMass ab bc : Rat) =
            (bMargBC bc b : Rat) / (modelMass ab bc : Rat) := by
        cases b
        · have hA : (bMargAB ab false : Rat) / (modelMass ab bc : Rat) =
              (ab false false : Rat) / (modelMass ab bc : Rat) +
                (ab true false : Rat) / (modelMass ab bc : Rat) := by
            have hs : bMargAB ab false = ab false false + ab true false := by simp [bMargAB]
            rw [hs]; grind
          have hB : (bMargBC bc false : Rat) / (modelMass ab bc : Rat) =
              (bc false false : Rat) / (modelMass ab bc : Rat) +
                (bc false true : Rat) / (modelMass ab bc : Rat) := by
            have hs : bMargBC bc false = bc false false + bc false true := by simp [bMargBC]
            rw [hs]; grind
          rw [hA, hB]
          simp only [hpair false false, hpair true false, hpair_bc false false,
            hpair_bc false true, atomMix_eq]
          ac_rfl
        · have hA : (bMargAB ab true : Rat) / (modelMass ab bc : Rat) =
              (ab false true : Rat) / (modelMass ab bc : Rat) +
                (ab true true : Rat) / (modelMass ab bc : Rat) := by
            have hs : bMargAB ab true = ab false true + ab true true := by simp [bMargAB]
            rw [hs]; grind
          have hB : (bMargBC bc true : Rat) / (modelMass ab bc : Rat) =
              (bc true false : Rat) / (modelMass ab bc : Rat) +
                (bc true true : Rat) / (modelMass ab bc : Rat) := by
            have hs : bMargBC bc true = bc true false + bc true true := by simp [bMargBC]
            rw [hs]; grind
          rw [hA, hB]
          simp only [hpair false true, hpair true true, hpair_bc true false,
            hpair_bc true true, atomMix_eq]
          ac_rfl
      have hm0 : bMargAB ab false = bMargBC bc false := rat_div_cancel hz (hmar_rat false)
      have hm1 : bMargAB ab true = bMargBC bc true := rat_div_cancel hz (hmar_rat true)
      have hmar : ∀ b, ab false b + ab true b = bc b false + bc b true := by
        intro b
        cases b
        · simpa [bMargAB, bMargBC] using hm0
        · simpa [bMargAB, bMargBC] using hm1
      exact ⟨glue ab bc, glue_ab ab bc hmar, glue_bc ab bc hmar⟩

/-- 006 B2. The model has noncontextual fraction one exactly when a global Nat
section exists, and that is exactly membership of the normalized model in the
convex hull of the eight deterministic atoms. -/
theorem foclggr_b2 (ab bc : Bool → Bool → Nat) :
    ((if max (tableSum ab) (tableSum bc) = 0 then 1 else
        ((min (bMargAB ab false) (bMargBC bc false) +
            min (bMargAB ab true) (bMargBC bc true) : Nat) : Rat) /
          ((max (tableSum ab) (tableSum bc) : Nat) : Rat)) = 1 ↔
      (∃ μ : Bool → Bool → Bool → Nat,
        (∀ a b, μ a b false + μ a b true = ab a b) ∧
          ∀ b c, μ false b c + μ true b c = bc b c)) ∧
      ((∃ μ : Bool → Bool → Bool → Nat,
          (∀ a b, μ a b false + μ a b true = ab a b) ∧
            ∀ b c, μ false b c + μ true b c = bc b c) ↔
        (max (tableSum ab) (tableSum bc) = 0 ∨
          ∃ lam : Bool → Bool → Bool → Rat,
            (∀ a b c, 0 ≤ lam a b c) ∧
              atomSum lam = 1 ∧
                (∀ a b, atomMix lam a b false + atomMix lam a b true =
                  (ab a b : Rat) / ((max (tableSum ab) (tableSum bc) : Nat) : Rat)) ∧
                  ∀ b c, atomMix lam false b c + atomMix lam true b c =
                    (bc b c : Rat) / ((max (tableSum ab) (tableSum bc) : Nat) : Rat))) := by
  refine ⟨?_, ?_⟩
  · constructor
    · exact section_of_ncf ab bc
    · exact ncf_of_section ab bc
  · constructor
    · exact section_in_hull ab bc
    · exact hull_margins ab bc

def abBad : Bool → Bool → Nat
  | false, false => 4
  | _, _ => 0

def bcBad : Bool → Bool → Nat
  | true, false => 4
  | _, _ => 0

theorem foclggr_b2_counterexample :
    ¬ hasGlobalSection abBad bcBad ∧ NCF abBad bcBad ≠ 1 := by
  have hmass : modelMass abBad bcBad = 4 := by
    simp [modelMass, tableSum, abBad, bcBad]
  have hdom : dominated abBad bcBad = 0 := by
    simp [dominated, bMargAB, bMargBC, abBad, bcBad]
  have hN : NCF abBad bcBad = 0 := by
    rw [NCF, hmass, hdom]
    simp [Rat.div_def, Rat.zero_mul]
  refine ⟨?_, ?_⟩
  · intro hsec
    rcases hsec with ⟨μ, hab, hbc⟩
    have hab00 := hab false false
    have hbc00 := hbc false false
    have hbc01 := hbc false true
    simp [jointAB, jointBC, abBad, bcBad] at hab00 hbc00 hbc01
    omega
  · intro hEq
    rw [hN] at hEq
    have : (0 : Nat) = 1 := by exact_mod_cast hEq
    cases this

/-! ## 006 C5. Standing is the carrier layer, not an assumed numeric gap. -/

inductive ProcOut where
  | presentation (code : Int)
  | receipt (code : Int)

/-- A presentation inhabits layer 0. A receipt inhabits the next layer. -/
def carrierLayer : ProcOut → Int
  | .presentation _ => 0
  | .receipt _ => 1

def procStanding (p : ProcOut) : Int := carrierLayer p

def CarriersDisjoint : Prop :=
  ∀ c d : Int, ProcOut.presentation c ≠ ProcOut.receipt d

/-- 006 C5. Constructor separation, export invariance, and a verdict that reads
the export give rename-invariance of the verdict, and a receipt stands one
carrier above the presentation. -/
theorem foclggr_c5 (c : Int) (exportOf renameH verdict : Int → Int)
    (hSep : ∀ c d : Int, ProcOut.presentation c ≠ ProcOut.receipt d)
    (hExp : ∀ h, exportOf (renameH h) = exportOf h)
    (hRead : ∀ h, verdict h = exportOf h) :
    (∀ h, verdict (renameH h) = verdict h) ∧
      carrierLayer (ProcOut.receipt c) = carrierLayer (ProcOut.presentation c) + 1 ∧
        ProcOut.presentation c ≠ ProcOut.receipt c := by
  refine ⟨?_, ?_, hSep c c⟩
  · intro h
    rw [hRead, hRead, hExp]
  · simp [carrierLayer]

end Aleph.Discovery
