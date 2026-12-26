import Aleph.«0.4.1.14.0.Undischarged»

/-!
# Finite claims from paper 001

`C1` is `Aleph.Discovery.Pfp.phi_aggregation_mono`. `C4` is
`certificate_isPhi`. `C14` and `C19` are the finite diagonal and
rank-one comparison forms. Kadison and continuum rows stay fenced.
Withdrawn rows stay withdrawn.

AuthorityEffect: None.
-/

namespace Aleph.Discovery

/-- Same-sign integers add in absolute value, and opposite unit
signs do not. -/
theorem foc001_c6 (a b u v : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : u ≤ 0) (hv : v ≤ 0) :
    (a + b).natAbs = a.natAbs + b.natAbs ∧
      (u + v).natAbs = u.natAbs + v.natAbs ∧
      ((1 : Int) + -1).natAbs ≠ (1 : Int).natAbs + (-1).natAbs := by
  exact ⟨Int.natAbs_add_of_nonneg ha hb, Int.natAbs_add_of_nonpos hu hv, by decide⟩

/-- Pairing can meet the weighted cost while the residual sum is
nonzero: `r = (2,1,1)`, `φ = (1,1,1)`. -/
theorem foc001_c7 :
    (1 * 2 + 1 * 1 + 1 * 1 = (2 + 1 + 1 : Int)) ∧
      (2 + 1 + 1 ≠ 0) ∧
      ((1 : Int).natAbs ≤ 1 ∧ (1 : Int).natAbs ≤ 1 ∧ (1 : Int).natAbs ≤ 1) := by
  decide

theorem foc001_abs_bound (s x : Int) (hs : s.natAbs ≤ 1) : s * x ≤ x.natAbs := by
  have h01 : s.natAbs = 0 ∨ s.natAbs = 1 := by omega
  rcases h01 with h0 | h1
  · have hs0 : s = 0 := Int.natAbs_eq_zero.mp h0
    subst hs0
    simp
  · rcases Int.natAbs_eq s with hp | hn
    · have cast1 : (s.natAbs : Int) = 1 := by exact_mod_cast h1
      have hs1 : s = 1 := by
        rw [hp]
        exact cast1
      subst hs1
      simpa using (Int.le_natAbs (a := x))
    · have hs1 : s = -1 := by
        have : (s.natAbs : Int) = 1 := by exact_mod_cast h1
        rw [hn] at this
        omega
      subst hs1
      have hx : -x ≤ (-x).natAbs := Int.le_natAbs (a := -x)
      simpa [Int.natAbs_neg] using hx

/-- Every capacity-one slope is a subgradient of the absolute value,
and the two unit slopes are distinct. -/
theorem foc001_c13 (x : Int) :
    ((1 : Int) * x ≤ x.natAbs) ∧ ((-1) * x ≤ x.natAbs) ∧ (1 ≠ (-1 : Int)) ∧
      (∀ s, s.natAbs ≤ 1 → s * x ≤ x.natAbs) := by
  refine ⟨foc001_abs_bound 1 x (by decide),
    foc001_abs_bound (-1) x (by decide), by decide,
    fun s hs => foc001_abs_bound s x hs⟩

/-- Equal marginals do not force the joint table to be the product
table. -/
theorem foc001_c15 :
    ((1 : Nat) + 0 = 0 + 1) ∧
      ((1 : Nat) + 0 = 0 + 1) ∧
      ((1, 0, 0, 1) : Nat × Nat × Nat × Nat) ≠ (1, 1, 1, 1) := by
  decide

def foc001_c2 : ScopeFence
    "The Schatten-p classification is a priced classical sketch" :=
  ⟨()⟩

def foc001_c2a : ScopeFence
    "Non-commutative Holder duality is a priced classical result" :=
  ⟨()⟩

def foc001_c2b : ScopeFence
    "Kadison unitary invariance is a priced classical result" :=
  ⟨()⟩

def foc001_c3 : WithdrawnClaim "C3" := ⟨()⟩

def foc001_c5 : WithdrawnClaim "C5" := ⟨()⟩

def foc001_c8 : WithdrawnClaim "C8" := ⟨()⟩

def foc001_c9 : WithdrawnClaim "C9" := ⟨()⟩

def foc001_c11 : ScopeFence
    "The continuum TV, interface, flux, and holonomy schemas are priced and not proved" :=
  ⟨()⟩

def foc001_c12 : ScopeFence
    "Unitary gauge structure imports Kadison and Sourour and is not an Aleph theorem" :=
  ⟨()⟩

def schatten1Diag (a b : Rat) : Rat := Rat.abs a + Rat.abs b

def schattenInfDiag (a b : Rat) : Rat := max (Rat.abs a) (Rat.abs b)

def schatten2SqDiag (a b : Rat) : Rat := a * a + b * b

theorem rat_le_abs (a : Rat) : a ≤ Rat.abs a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · rw [Rat.abs_of_nonneg h]
    exact Rat.le_refl
  · rw [Rat.abs_of_nonpos h]
    exact Rat.le_trans h (by simpa [Rat.neg_zero] using Rat.neg_le_neg h)

theorem rat_neg_le_abs (a : Rat) : -a ≤ Rat.abs a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · rw [Rat.abs_of_nonneg h]
    exact Rat.le_trans (by simpa [Rat.neg_zero] using Rat.neg_le_neg h) h
  · rw [Rat.abs_of_nonpos h]
    exact Rat.le_refl

theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have hleft := (Rat.add_le_add_right (a := a) (b := b) (c := c)).mpr h1
  have hright := (Rat.add_le_add_left (a := c) (b := d) (c := b)).mpr h2
  exact Rat.le_trans hleft hright

theorem rat_abs_add (a b : Rat) : Rat.abs (a + b) ≤ Rat.abs a + Rat.abs b := by
  have hpos : a + b ≤ Rat.abs a + Rat.abs b :=
    rat_add_le_add (rat_le_abs a) (rat_le_abs b)
  have hneg : -(a + b) ≤ Rat.abs a + Rat.abs b := by
    rw [Rat.neg_add]
    exact rat_add_le_add (rat_neg_le_abs a) (rat_neg_le_abs b)
  rcases Rat.le_total (a := 0) (b := a + b) with h | h
  · rw [Rat.abs_of_nonneg h]
    exact hpos
  · rw [Rat.abs_of_nonpos h]
    exact hneg

theorem rat_abs_path (x y z : Rat) :
    Rat.abs (z - x) ≤ Rat.abs (y - x) + Rat.abs (z - y) := by
  have hsum : z - x = (y - x) + (z - y) := by
    calc
      z - x = z + -x := Rat.sub_eq_add_neg z x
      _ = (z + -x) + 0 := (Rat.add_zero (z + -x)).symm
      _ = (z + -x) + (y + -y) := by rw [← Rat.add_neg_cancel y]
      _ = (y + -x) + (z + -y) := by ac_rfl
      _ = (y - x) + (z - y) := by
        rw [← Rat.sub_eq_add_neg y x, ← Rat.sub_eq_add_neg z y]
  rw [hsum]
  exact rat_abs_add (y - x) (z - y)

/-- 001 C14. Identity transport on the two-edge diagonal path obeys
`T_p ≤ (1/2) I_p` at `p = 1`, `p = ∞`, and the squared `p = 2` replay. -/
theorem foc001_c14 (x y z : Rat) :
    Rat.abs (z - x) ≤ Rat.abs (y - x) + Rat.abs (z - y) ∧
      (1 / 2) * schatten1Diag 1 (-1) =
          (1 / 2) * (schatten1Diag (-(1 / 2)) (1 / 2) + schatten1Diag (-(1 / 2)) (1 / 2)) ∧
        (1 / 2) * schattenInfDiag 1 (-1) =
            (1 / 2) *
              (schattenInfDiag (-(1 / 2)) (1 / 2) + schattenInfDiag (-(1 / 2)) (1 / 2)) ∧
          (1 / 2) * (1 / 2) * schatten2SqDiag 1 (-1) =
            schatten2SqDiag (-(1 / 2)) (1 / 2) := by
  refine ⟨rat_abs_path x y z, ?_, ?_, ?_⟩
  · have h1pos : (0 : Rat) < 1 := by
      rw [← Rat.natCast_ofNat (a := 1), Rat.natCast_pos]
      decide
    have h2pos : (0 : Rat) < 2 := by
      rw [← Rat.natCast_ofNat (a := 2), Rat.natCast_pos]
      decide
    have abs1 : Rat.abs (1 : Rat) = 1 := Rat.abs_of_nonneg (Rat.le_of_lt h1pos)
    have absNeg1 : Rat.abs (-1 : Rat) = 1 := by rw [Rat.abs_neg, abs1]
    have half_nonneg : (0 : Rat) ≤ (1 : Rat) / 2 :=
      Rat.mul_nonneg (Rat.le_of_lt h1pos)
        (Rat.le_of_lt ((Rat.inv_pos (a := 2)).mpr h2pos))
    have absHalf : Rat.abs ((1 : Rat) / 2) = (1 : Rat) / 2 :=
      Rat.abs_of_nonneg half_nonneg
    have absNegHalf : Rat.abs (-((1 : Rat) / 2)) = (1 : Rat) / 2 := by
      rw [Rat.abs_neg, absHalf]
    have half_add : (1 : Rat) / 2 + (1 : Rat) / 2 = 1 := by
      have h11 : (1 : Rat) + 1 = 2 := by
        rw [← Rat.natCast_ofNat (a := 1), ← Rat.natCast_add]
        have hsum : (1 : Nat) + 1 = 2 := by decide
        rw [hsum]
        exact Rat.natCast_ofNat (a := 2)
      rw [Rat.div_def, ← Rat.add_mul 1 1 (2⁻¹), h11]
      exact Rat.mul_inv_cancel 2 (Rat.ne_of_gt h2pos)
    unfold schatten1Diag
    rw [abs1, absNeg1, absNegHalf, absHalf, half_add]
  · have h1pos : (0 : Rat) < 1 := by
      rw [← Rat.natCast_ofNat (a := 1), Rat.natCast_pos]
      decide
    have h2pos : (0 : Rat) < 2 := by
      rw [← Rat.natCast_ofNat (a := 2), Rat.natCast_pos]
      decide
    have abs1 : Rat.abs (1 : Rat) = 1 := Rat.abs_of_nonneg (Rat.le_of_lt h1pos)
    have absNeg1 : Rat.abs (-1 : Rat) = 1 := by rw [Rat.abs_neg, abs1]
    have half_nonneg : (0 : Rat) ≤ (1 : Rat) / 2 :=
      Rat.mul_nonneg (Rat.le_of_lt h1pos)
        (Rat.le_of_lt ((Rat.inv_pos (a := 2)).mpr h2pos))
    have absHalf : Rat.abs ((1 : Rat) / 2) = (1 : Rat) / 2 :=
      Rat.abs_of_nonneg half_nonneg
    have absNegHalf : Rat.abs (-((1 : Rat) / 2)) = (1 : Rat) / 2 := by
      rw [Rat.abs_neg, absHalf]
    have half_add : (1 : Rat) / 2 + (1 : Rat) / 2 = 1 := by
      have h11 : (1 : Rat) + 1 = 2 := by
        rw [← Rat.natCast_ofNat (a := 1), ← Rat.natCast_add]
        have hsum : (1 : Nat) + 1 = 2 := by decide
        rw [hsum]
        exact Rat.natCast_ofNat (a := 2)
      rw [Rat.div_def, ← Rat.add_mul 1 1 (2⁻¹), h11]
      exact Rat.mul_inv_cancel 2 (Rat.ne_of_gt h2pos)
    have max_self (a : Rat) : max a a = a := by
      change (if a ≤ a then a else a) = a
      exact if_pos Rat.le_refl
    unfold schattenInfDiag
    rw [abs1, absNeg1, absNegHalf, absHalf, max_self, max_self, half_add]
  · have one_sq : (1 : Rat) * 1 = 1 := Rat.mul_one 1
    have neg_sq : (-1 : Rat) * -1 = 1 := by
      rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.mul_one]
    have h11 : (1 : Rat) + 1 = 2 := by
      rw [← Rat.natCast_ofNat (a := 1), ← Rat.natCast_add]
      have hsum : (1 : Nat) + 1 = 2 := by decide
      rw [hsum]
      exact Rat.natCast_ofNat (a := 2)
    have dbl (a : Rat) : a + a = 2 * a := by
      calc
        a + a = 1 * a + 1 * a := by rw [Rat.one_mul]
        _ = (1 + 1) * a := (Rat.add_mul 1 1 a).symm
        _ = 2 * a := by rw [h11]
    unfold schatten2SqDiag
    rw [one_sq, neg_sq, h11]
    have hprod : ((1 : Rat) / 2) * ((1 : Rat) / 2) * 2 =
        2 * (((1 : Rat) / 2) * ((1 : Rat) / 2)) := by
      rw [Rat.mul_comm]
    have negHalfSq : (-((1 : Rat) / 2)) * (-((1 : Rat) / 2)) =
        ((1 : Rat) / 2) * ((1 : Rat) / 2) := by
      rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
    rw [hprod, ← dbl (((1 : Rat) / 2) * ((1 : Rat) / 2)), negHalfSq]

def foc001_c16 : OpenSentence
    "The fermion-sign bridge and the POVM and Born links are conjectures" :=
  ⟨()⟩

def foc001_c17 : OpenSentence
    "Homogenization, invariant speed, and metric-dynamics coupling are open" :=
  ⟨()⟩

def foc001_c18 : ScopeFence
    "d1 composed with d0 is a declared axiom of this package, not a theorem proved here" :=
  ⟨()⟩

theorem rat_pow_two (a : Rat) : a ^ 2 = a * a := by
  rw [Rat.pow_succ, Rat.pow_one]

theorem mul_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

theorem sub_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

theorem sq_sub (p q : Rat) :
    (p - q) * (p - q) = p * p - p * q - q * p + q * q := by
  have hstep : (p * p - p * q) - (q * p - q * q) =
      p * p - p * q - q * p + q * q := by
    rw [Rat.sub_eq_add_neg (p * p) (p * q), Rat.sub_eq_add_neg (q * p) (q * q),
      Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, ← Rat.add_assoc,
      ← Rat.sub_eq_add_neg, ← Rat.sub_eq_add_neg]
  calc
    (p - q) * (p - q) = p * (p - q) - q * (p - q) := mul_sub_mul p q (p - q)
    _ = (p * p - p * q) - (q * p - q * q) := by rw [sub_mul_sub, sub_mul_sub]
    _ = p * p - p * q - q * p + q * q := hstep

theorem sq_add (r s : Rat) :
    (r + s) * (r + s) = r * r + r * s + s * r + s * s := by
  calc
    (r + s) * (r + s) = r * (r + s) + s * (r + s) := Rat.add_mul r s (r + s)
    _ = (r * r + r * s) + (s * r + s * s) := by rw [Rat.mul_add, Rat.mul_add]
    _ = r * r + r * s + s * r + s * s := by rw [← Rat.add_assoc]

theorem weighted_gap (w0 w1 x0 x1 : Rat) :
    (w0 * x0 ^ 2 + w1 * x1 ^ 2) * (w0 + w1) =
      (x0 + x1) ^ 2 * (w0 * w1) + (w0 * x0 - w1 * x1) ^ 2 := by
  rw [rat_pow_two x0, rat_pow_two x1, rat_pow_two (x0 + x1), rat_pow_two (w0 * x0 - w1 * x1)]
  rw [sq_add x0 x1, sq_sub (w0 * x0) (w1 * x1)]
  have hL :
      (w0 * (x0 * x0) + w1 * (x1 * x1)) * (w0 + w1) =
        w0 * (x0 * x0) * w0 + w0 * (x0 * x0) * w1 +
          w1 * (x1 * x1) * w0 + w1 * (x1 * x1) * w1 := by
    calc
      (w0 * (x0 * x0) + w1 * (x1 * x1)) * (w0 + w1)
          = (w0 * (x0 * x0) + w1 * (x1 * x1)) * w0 +
              (w0 * (x0 * x0) + w1 * (x1 * x1)) * w1 := by rw [Rat.mul_add]
      _ = (w0 * (x0 * x0) * w0 + w1 * (x1 * x1) * w0) +
            (w0 * (x0 * x0) * w1 + w1 * (x1 * x1) * w1) := by
          rw [Rat.add_mul, Rat.add_mul]
      _ = w0 * (x0 * x0) * w0 + w0 * (x0 * x0) * w1 +
            w1 * (x1 * x1) * w0 + w1 * (x1 * x1) * w1 := by ac_rfl
  rw [hL]
  have hMain :
      (x0 * x0 + x0 * x1 + x1 * x0 + x1 * x1) * (w0 * w1) =
        x0 * x0 * (w0 * w1) + x0 * x1 * (w0 * w1) +
          x1 * x0 * (w0 * w1) + x1 * x1 * (w0 * w1) := by
    calc
      (x0 * x0 + x0 * x1 + x1 * x0 + x1 * x1) * (w0 * w1)
          = (x0 * x0 + x0 * x1 + x1 * x0) * (w0 * w1) + (x1 * x1) * (w0 * w1) := by
            rw [Rat.add_mul]
      _ = ((x0 * x0 + x0 * x1) * (w0 * w1) + (x1 * x0) * (w0 * w1)) +
            (x1 * x1) * (w0 * w1) := by rw [Rat.add_mul]
      _ = (((x0 * x0) * (w0 * w1) + (x0 * x1) * (w0 * w1)) + (x1 * x0) * (w0 * w1)) +
            (x1 * x1) * (w0 * w1) := by rw [Rat.add_mul]
      _ = x0 * x0 * (w0 * w1) + x0 * x1 * (w0 * w1) +
            x1 * x0 * (w0 * w1) + x1 * x1 * (w0 * w1) := by ac_rfl
  have hSq :
      (w0 * x0) * (w0 * x0) - (w0 * x0) * (w1 * x1) -
          (w1 * x1) * (w0 * x0) + (w1 * x1) * (w1 * x1) =
        (w0 * x0) * (w0 * x0) + (-((w0 * x0) * (w1 * x1))) +
          (-((w1 * x1) * (w0 * x0))) + (w1 * x1) * (w1 * x1) := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  rw [hMain, hSq]
  grind

theorem rat_sq_nonneg (a : Rat) : 0 ≤ a * a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact Rat.mul_nonneg h h
  · have hneg : 0 ≤ -a := by
      simpa [Rat.neg_zero] using Rat.neg_le_neg h
    rw [show a * a = (-a) * (-a) by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]]
    exact Rat.mul_nonneg hneg hneg

theorem le_add_of_nonneg_right {p q : Rat} (hp : 0 ≤ p) : q ≤ q + p := by
  have h := (Rat.add_le_add_left (a := 0) (b := p) (c := q)).mpr hp
  simpa [Rat.add_zero] using h

theorem sum_inv (w0 w1 : Rat) (hw0 : w0 ≠ 0) (hw1 : w1 ≠ 0) :
    (w0 + w1) / (w0 * w1) = 1 / w0 + 1 / w1 := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.one_mul, Rat.one_mul]
  calc
    (w0 + w1) * (w1⁻¹ * w0⁻¹) = w0 * (w1⁻¹ * w0⁻¹) + w1 * (w1⁻¹ * w0⁻¹) :=
      Rat.add_mul w0 w1 (w1⁻¹ * w0⁻¹)
    _ = w0 * w1⁻¹ * w0⁻¹ + w1 * w1⁻¹ * w0⁻¹ := by rw [← Rat.mul_assoc, ← Rat.mul_assoc]
    _ = w0 * w0⁻¹ * w1⁻¹ + w1 * w1⁻¹ * w0⁻¹ := by
      rw [Rat.mul_assoc w0 w1⁻¹ w0⁻¹, Rat.mul_comm w1⁻¹ w0⁻¹, ← Rat.mul_assoc w0 w0⁻¹ w1⁻¹]
    _ = 1 * w1⁻¹ + 1 * w0⁻¹ := by
      rw [Rat.mul_inv_cancel w0 hw0, Rat.mul_inv_cancel w1 hw1]
    _ = w1⁻¹ + w0⁻¹ := by rw [Rat.one_mul, Rat.one_mul]
    _ = w0⁻¹ + w1⁻¹ := by rw [Rat.add_comm]

theorem weighted_cauchy (w0 w1 x0 x1 : Rat) (hw0 : 0 < w0) (hw1 : 0 < w1) :
    (x0 + x1) ^ 2 ≤ (w0 * x0 ^ 2 + w1 * x1 ^ 2) * (1 / w0 + 1 / w1) := by
  have hgap := weighted_gap w0 w1 x0 x1
  have hsq : 0 ≤ (w0 * x0 - w1 * x1) ^ 2 := by
    rw [rat_pow_two]
    exact rat_sq_nonneg _
  have hle : (x0 + x1) ^ 2 * (w0 * w1) ≤
      (w0 * x0 ^ 2 + w1 * x1 ^ 2) * (w0 + w1) := by
    rw [hgap]
    exact le_add_of_nonneg_right hsq
  have hD : 0 < w0 * w1 := Rat.mul_pos hw0 hw1
  have hDne : w0 * w1 ≠ 0 := Rat.ne_of_gt hD
  have hinv : 0 ≤ (w0 * w1)⁻¹ :=
    Rat.le_of_lt ((Rat.inv_pos (a := w0 * w1)).mpr hD)
  have hmul := Rat.mul_le_mul_of_nonneg_right hle hinv
  have hC : (x0 + x1) ^ 2 * (w0 * w1) * (w0 * w1)⁻¹ = (x0 + x1) ^ 2 := by
    rw [Rat.mul_assoc, Rat.mul_inv_cancel (w0 * w1) hDne, Rat.mul_one]
  have hR : (w0 * x0 ^ 2 + w1 * x1 ^ 2) * (w0 + w1) * (w0 * w1)⁻¹ =
      (w0 * x0 ^ 2 + w1 * x1 ^ 2) * ((w0 + w1) / (w0 * w1)) := by
    rw [Rat.mul_assoc, ← Rat.div_def]
  rw [hC, hR] at hmul
  rw [sum_inv w0 w1 (Rat.ne_of_gt hw0) (Rat.ne_of_gt hw1)] at hmul
  exact hmul

theorem coord_gap (d t : Rat) (hu : d - t ≠ 0) :
    d * (1 / (d - t)) - 1 = t * (1 / (d - t)) := by
  have hdu : d - (d - t) = t := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, ← Rat.add_assoc,
      Rat.add_neg_cancel, Rat.zero_add]
  have hone : (d - t) * (1 / (d - t)) = 1 := by
    rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel (d - t) hu]
  calc
    d * (1 / (d - t)) - 1
        = d * (1 / (d - t)) - (d - t) * (1 / (d - t)) := by rw [hone]
    _ = (d - (d - t)) * (1 / (d - t)) := by rw [← mul_sub_mul]
    _ = t * (1 / (d - t)) := by rw [hdu]

theorem zero_load (α : Rat) (hα : α ≠ 0) : (α / 2) * (1 / α + 1 / α) = 1 := by
  have h2 : (2 : Rat) ≠ 0 := Rat.ne_of_gt (by
    rw [← Rat.natCast_ofNat (a := 2), Rat.natCast_pos]
    decide)
  have h11 : (1 : Rat) + 1 = 2 := by
    rw [← Rat.natCast_ofNat (a := 1), ← Rat.natCast_add]
    have hsum : (1 : Nat) + 1 = 2 := by decide
    rw [hsum]
    exact Rat.natCast_ofNat (a := 2)
  have hsum : 1 / α + 1 / α = (1 + 1) * α⁻¹ := by
    rw [Rat.div_def, ← Rat.add_mul 1 1 α⁻¹]
  rw [hsum, h11, Rat.div_def]
  calc
    (α * 2⁻¹) * (2 * α⁻¹) = α * (2⁻¹ * 2) * α⁻¹ := by
      rw [← Rat.mul_assoc (α * 2⁻¹) 2 α⁻¹, Rat.mul_assoc α 2⁻¹ 2]
    _ = α * 1 * α⁻¹ := by rw [Rat.inv_mul_cancel 2 h2]
    _ = α * α⁻¹ := by rw [Rat.mul_one]
    _ = 1 := Rat.mul_inv_cancel α hα

theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c := by
  have hle : a ≤ c := Rat.le_trans (Rat.le_of_lt hab) (Rat.le_of_lt hbc)
  have hne : a ≠ c := by
    intro h
    exact (Rat.not_le.mpr hab) (Rat.le_of_lt (by simpa [h] using hbc))
  exact Rat.lt_of_le_of_ne hle hne

/-- 001 C19. Weighted Cauchy and the secular identity for the rank-one
comparison operator on two vertices. `F(t) = 1` makes `x_i = 1/(d_i - t)`
an equality vector, and zero load has root `0`. -/
theorem foc001_c19 (α t v0 v1 x0 x1 : Rat) (hα : 0 < α) (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1)
    (ht0 : t < α + v0) (ht1 : t < α + v1) :
    (x0 + x1) ^ 2 ≤
        ((α + v0 - t) * x0 ^ 2 + (α + v1 - t) * x1 ^ 2) *
          (1 / (α + v0 - t) + 1 / (α + v1 - t)) ∧
      ((α / 2) * (1 / (α + v0 - t) + 1 / (α + v1 - t)) = 1 →
          let d0 := α + v0
          let d1 := α + v1
          let s := 1 / (d0 - t) + 1 / (d1 - t)
          d0 * (1 / (d0 - t)) - (α / 2) * s = t * (1 / (d0 - t)) ∧
            d1 * (1 / (d1 - t)) - (α / 2) * s = t * (1 / (d1 - t))) ∧
        (α / 2) * (1 / α + 1 / α) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have hw0 : (0 : Rat) < α + v0 - t := (Rat.lt_iff_sub_pos t (α + v0)).mp ht0
    have hw1 : (0 : Rat) < α + v1 - t := (Rat.lt_iff_sub_pos t (α + v1)).mp ht1
    exact weighted_cauchy (α + v0 - t) (α + v1 - t) x0 x1 hw0 hw1
  · intro hF
    have hw0 : (0 : Rat) < α + v0 - t := (Rat.lt_iff_sub_pos t (α + v0)).mp ht0
    have hw1 : (0 : Rat) < α + v1 - t := (Rat.lt_iff_sub_pos t (α + v1)).mp ht1
    have hload : ∀ v : Rat, 0 ≤ v → 0 < α + v := by
      intro v hv
      rcases Rat.le_iff_lt_or_eq.mp hv with hlt | heq
      · have hαv : α + 0 < α + v :=
          (Rat.add_lt_add_left (a := 0) (b := v) (c := α)).mpr hlt
        rw [Rat.add_zero] at hαv
        exact rat_lt_trans hα hαv
      · rw [← heq, Rat.add_zero]
        exact hα
    let d0 : Rat := α + v0
    let d1 : Rat := α + v1
    let s : Rat := 1 / (d0 - t) + 1 / (d1 - t)
    have h0 := coord_gap d0 t (Rat.ne_of_gt hw0)
    have h1 := coord_gap d1 t (Rat.ne_of_gt hw1)
    have hcancel0 : d0 * d0⁻¹ = 1 := Rat.mul_inv_cancel d0 (Rat.ne_of_gt (hload v0 hv0))
    have hcancel1 : d1 * d1⁻¹ = 1 := Rat.mul_inv_cancel d1 (Rat.ne_of_gt (hload v1 hv1))
    have hmul0 (a : Rat) : (d0 * d0⁻¹) * a = a := by
      rw [hcancel0, Rat.one_mul]
    have hmul1 (a : Rat) : (d1 * d1⁻¹) * a = a := by
      rw [hcancel1, Rat.one_mul]
    refine ⟨?_, ?_⟩
    · calc
        d0 * (1 / (d0 - t)) - (α / 2) * s
            = d0 * (1 / (d0 - t)) - 1 := by rw [hF]
        _ = (d0 * d0⁻¹) * (d0 * (1 / (d0 - t)) - 1) := (hmul0 _).symm
        _ = d0 * (1 / (d0 - t)) - 1 := hmul0 _
        _ = t * (1 / (d0 - t)) := h0
    · calc
        d1 * (1 / (d1 - t)) - (α / 2) * s
            = d1 * (1 / (d1 - t)) - 1 := by rw [hF]
        _ = (d1 * d1⁻¹) * (d1 * (1 / (d1 - t)) - 1) := (hmul1 _).symm
        _ = d1 * (1 / (d1 - t)) - 1 := hmul1 _
        _ = t * (1 / (d1 - t)) := h1
  · exact zero_load α (Rat.ne_of_gt hα)

def foc001_obl1 : PackagingOnly "OBL-1" := ⟨()⟩
def foc001_obl1a_m2 : PackagingOnly "OBL-1a-m2" := ⟨()⟩
def foc001_obl1a_opt : PackagingOnly "OBL-1a-opt" := ⟨()⟩
def foc001_obl2 : PackagingOnly "OBL-2" := ⟨()⟩
def foc001_obl5 : PackagingOnly "OBL-5" := ⟨()⟩
def foc001_pkt : PackagingOnly "PKT-20260722-RES-EPOCH19" := ⟨()⟩
def foc001_sha256 : PackagingOnly "SHA-256" := ⟨()⟩

end Aleph.Discovery
