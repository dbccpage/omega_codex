import Aleph.«0.4.1.14.0.Undischarged»

/-!
# Finite claims from paper 000

Integer three-cycle forms of the `L1C` rows. The classical `L^p`
statements for every real `p`, total unimodularity, and the Schatten
extension stay fenced. `L1C-T3` and `L1C-T4`/`L1C-TG` are already
`Aleph.Discovery.Pfp.weak_duality` and `certificate_isPhi`.

AuthorityEffect: None.
-/

namespace Aleph.Discovery

def n3 (w0 w1 w2 : Nat) (e0 e1 e2 : Int) : Nat :=
  w0 * e0.natAbs + w1 * e1.natAbs + w2 * e2.natAbs

/-- Gauge-fixed coercivity on the integer 3-cycle: `v0 = 0`, and the
weighted coboundary controls `v1` and `v2`. -/
theorem foc000_l1c_t1 (v1 v2 : Int) (w0 w1 w2 wmin : Nat)
    (h0 : wmin ≤ w0) (h1 : wmin ≤ w1) :
    wmin * v1.natAbs ≤ n3 w0 w1 w2 v1 (v2 - v1) v2 ∧
      wmin * v2.natAbs ≤ 2 * n3 w0 w1 w2 v1 (v2 - v1) v2 := by
  have hv1 : wmin * v1.natAbs ≤ w0 * v1.natAbs :=
    Nat.mul_le_mul_right v1.natAbs h0
  have hcost1 : w0 * v1.natAbs ≤ n3 w0 w1 w2 v1 (v2 - v1) v2 := by
    unfold n3
    omega
  have htri : v2.natAbs ≤ v1.natAbs + (v2 - v1).natAbs := by
    have h := Int.natAbs_add_le v1 (v2 - v1)
    have heq : v1 + (v2 - v1) = v2 := by omega
    rwa [heq] at h
  have hmul : wmin * v2.natAbs ≤
      wmin * v1.natAbs + wmin * (v2 - v1).natAbs := by
    have := Nat.mul_le_mul_left wmin htri
    rwa [Nat.mul_add] at this
  have ha : wmin * v1.natAbs ≤ w0 * v1.natAbs := hv1
  have hb : wmin * (v2 - v1).natAbs ≤ w1 * (v2 - v1).natAbs :=
    Nat.mul_le_mul_right (v2 - v1).natAbs h1
  have hab : wmin * v1.natAbs + wmin * (v2 - v1).natAbs ≤
      w0 * v1.natAbs + w1 * (v2 - v1).natAbs :=
    Nat.add_le_add ha hb
  have htail : w0 * v1.natAbs + w1 * (v2 - v1).natAbs ≤
      n3 w0 w1 w2 v1 (v2 - v1) v2 := by
    unfold n3
    omega
  have hv2 : wmin * v2.natAbs ≤ n3 w0 w1 w2 v1 (v2 - v1) v2 :=
    Nat.le_trans hmul (Nat.le_trans hab htail)
  have htwice : n3 w0 w1 w2 v1 (v2 - v1) v2 ≤
      2 * n3 w0 w1 w2 v1 (v2 - v1) v2 := by
    omega
  exact ⟨Nat.le_trans hv1 hcost1, Nat.le_trans hv2 htwice⟩

theorem foc000_n3_triangle (w0 w1 w2 : Nat) (a0 a1 a2 b0 b1 b2 : Int) :
    n3 w0 w1 w2 (a0 + b0) (a1 + b1) (a2 + b2) ≤
      n3 w0 w1 w2 a0 a1 a2 + n3 w0 w1 w2 b0 b1 b2 := by
  have h0 := Int.natAbs_add_le a0 b0
  have h1 := Int.natAbs_add_le a1 b1
  have h2 := Int.natAbs_add_le a2 b2
  have m0 : w0 * (a0 + b0).natAbs ≤ w0 * a0.natAbs + w0 * b0.natAbs := by
    have := Nat.mul_le_mul_left w0 h0
    rwa [Nat.mul_add] at this
  have m1 : w1 * (a1 + b1).natAbs ≤ w1 * a1.natAbs + w1 * b1.natAbs := by
    have := Nat.mul_le_mul_left w1 h1
    rwa [Nat.mul_add] at this
  have m2 : w2 * (a2 + b2).natAbs ≤ w2 * a2.natAbs + w2 * b2.natAbs := by
    have := Nat.mul_le_mul_left w2 h2
    rwa [Nat.mul_add] at this
  unfold n3
  omega

theorem foc000_n3_pos (w0 w1 w2 : Nat) (e0 e1 e2 : Int)
    (hw0 : 0 < w0) (hw1 : 0 < w1) (hw2 : 0 < w2)
    (hz : n3 w0 w1 w2 e0 e1 e2 = 0) :
    e0 = 0 ∧ e1 = 0 ∧ e2 = 0 := by
  have z0 : w0 * e0.natAbs = 0 := by unfold n3 at hz; omega
  have z1 : w1 * e1.natAbs = 0 := by unfold n3 at hz; omega
  have z2 : w2 * e2.natAbs = 0 := by unfold n3 at hz; omega
  have a0 : e0.natAbs = 0 := by
    cases Nat.mul_eq_zero.mp z0 with
    | inl h => omega
    | inr h => exact h
  have a1 : e1.natAbs = 0 := by
    cases Nat.mul_eq_zero.mp z1 with
    | inl h => omega
    | inr h => exact h
  have a2 : e2.natAbs = 0 := by
    cases Nat.mul_eq_zero.mp z2 with
    | inl h => omega
    | inr h => exact h
  exact ⟨Int.natAbs_eq_zero.mp a0, Int.natAbs_eq_zero.mp a1,
    Int.natAbs_eq_zero.mp a2⟩

/-- Three-edge weighted norm: triangle inequality, positive
definiteness, residual addition, and a zero-weight refusal. -/
theorem foc000_l1c_t2 (w0 w1 w2 : Nat) (a0 a1 a2 b0 b1 b2 : Int)
    (hw0 : 0 < w0) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    n3 w0 w1 w2 (a0 + b0) (a1 + b1) (a2 + b2) ≤
        n3 w0 w1 w2 a0 a1 a2 + n3 w0 w1 w2 b0 b1 b2 ∧
      (n3 w0 w1 w2 a0 a1 a2 = 0 → a0 = 0 ∧ a1 = 0 ∧ a2 = 0) ∧
      ((0 : Nat) * (5 : Int).natAbs = 0 ∧ ¬ (5 : Int) = 0) := by
  refine ⟨foc000_n3_triangle w0 w1 w2 a0 a1 a2 b0 b1 b2, ?_, by decide⟩
  intro hz
  exact foc000_n3_pos w0 w1 w2 a0 a1 a2 hw0 hw1 hw2 hz

/-- On the triangle, vanishing circulation is exactness. -/
theorem foc000_l1c_c1 (e01 e12 e02 : Int) :
    e01 + e12 - e02 = 0 ↔
      ∃ a b c, e01 = b - a ∧ e12 = c - b ∧ e02 = c - a := by
  constructor
  · intro h
    refine ⟨0, e01, e01 + e12, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨a, b, c, h01, h12, h02⟩
    omega

def flux3 (e0 e1 e2 : Int) : Int := e0 + e1 - e2

theorem foc000_flux_gauge (e0 e1 e2 a b c : Int) :
    flux3 (e0 + (b - a)) (e1 + (c - b)) (e2 + (c - a)) = flux3 e0 e1 e2 := by
  unfold flux3
  omega

theorem foc000_flux_abs_le (e0 e1 e2 : Int) :
    (flux3 e0 e1 e2).natAbs ≤ e0.natAbs + e1.natAbs + e2.natAbs := by
  have h1 : (e0 + (e1 - e2)).natAbs ≤ e0.natAbs + (e1 - e2).natAbs :=
    Int.natAbs_add_le e0 (e1 - e2)
  have h2 : (e1 + -e2).natAbs ≤ e1.natAbs + (-e2).natAbs :=
    Int.natAbs_add_le e1 (-e2)
  have h2' : (e1 - e2).natAbs ≤ e1.natAbs + e2.natAbs := by
    simpa [Int.sub_eq_add_neg, Int.natAbs_neg] using h2
  have hsum : e0 + e1 - e2 = e0 + (e1 - e2) := by omega
  unfold flux3
  rw [hsum]
  omega

/-- Flux is gauge-invariant, and a one-sparse representative attains
the weight of the cheapest edge. -/
theorem foc000_l1c_t5 (e0 e1 e2 a b c : Int) (w0 w1 w2 wmin : Nat)
    (h0 : wmin ≤ w0) (h1 : wmin ≤ w1) (h2 : wmin ≤ w2) (S : Int) :
    flux3 (e0 + (b - a)) (e1 + (c - b)) (e2 + (c - a)) = flux3 e0 e1 e2 ∧
      wmin * (flux3 e0 e1 e2).natAbs ≤
        n3 w0 w1 w2 (e0 + (b - a)) (e1 + (c - b)) (e2 + (c - a)) ∧
      flux3 S 0 0 = S ∧
      n3 w0 w1 w2 S 0 0 = w0 * S.natAbs := by
  refine ⟨foc000_flux_gauge e0 e1 e2 a b c, ?_, ?_, ?_⟩
  · have hle := foc000_flux_abs_le (e0 + (b - a)) (e1 + (c - b)) (e2 + (c - a))
    rw [foc000_flux_gauge e0 e1 e2 a b c] at hle
    have hm : wmin * (flux3 e0 e1 e2).natAbs ≤
        wmin * ((e0 + (b - a)).natAbs + (e1 + (c - b)).natAbs +
          (e2 + (c - a)).natAbs) :=
      Nat.mul_le_mul_left wmin hle
    rw [Nat.mul_add, Nat.mul_add] at hm
    have a0 : wmin * (e0 + (b - a)).natAbs ≤ w0 * (e0 + (b - a)).natAbs :=
      Nat.mul_le_mul_right _ h0
    have a1 : wmin * (e1 + (c - b)).natAbs ≤ w1 * (e1 + (c - b)).natAbs :=
      Nat.mul_le_mul_right _ h1
    have a2 : wmin * (e2 + (c - a)).natAbs ≤ w2 * (e2 + (c - a)).natAbs :=
      Nat.mul_le_mul_right _ h2
    have hab := Nat.add_le_add (Nat.add_le_add a0 a1) a2
    unfold n3
    exact Nat.le_trans hm hab
  · unfold flux3
    omega
  · unfold n3
    simp

/-- Coboundary circulation vanishes on the triangle, the plaquette,
and the 5-cycle. -/
theorem foc000_l1c_t7 (a b c d e : Int) :
    ((b - a) + (c - b) - (c - a) = 0) ∧
      ((b - a) + (c - b) + (d - c) - (d - a) = 0) ∧
      ((b - a) + (c - b) + (d - c) + (e - d) + (a - e) = 0) := by
  omega

def foc000_lpc_t1 : ScopeFence
    "The weighted Lp quotient infimum for every real p is a priced classical argument" :=
  ⟨()⟩

def foc000_lpc_t2 : ScopeFence
    "Phi_p is a norm on the quotient for every real p; the integer lemma is not that theorem" :=
  ⟨()⟩

def foc000_lpc_t3 : ScopeFence
    "Fenchel-Rockafellar Holder duality for every real p is priced; weak duality on the 3-cycle is L1C-T3" :=
  ⟨()⟩

def foc000_lpc_c1 : ScopeFence
    "Vanishing pairings characterize exactness for every real p; that generality is priced" :=
  ⟨()⟩

def foc000_lpc_t4p : ScopeFence
    "Uniform convexity and the nonlinear p-Laplacian for p in (1, infinity) are priced" :=
  ⟨()⟩

def foc000_lpc_t4h : ScopeFence
    "The Hilbertian L2 Hodge-Helmholtz Moore-Penrose formula is priced" :=
  ⟨()⟩

def foc000_lpc_t4inf : ScopeFence
    "Discrete Chebyshev approximation for arbitrary cochains is priced" :=
  ⟨()⟩

def foc000_lpc_p1 : ScopeFence
    "Secondary selection by weighted entropy as p tends to 1 is priced" :=
  ⟨()⟩

def foc000_l1c_t6 : ScopeFence
    "Integral optima by total unimodularity are a priced classical argument" :=
  ⟨()⟩

def foc000_lpc_t8 : ScopeFence
    "The Schatten-p operator extension is priced" :=
  ⟨()⟩

def foc000_l1c_t8 : ScopeFence
    "The quantum phase cocycle and trace-norm coherence bound are priced" :=
  ⟨()⟩

def foc000_l1c_nc1 : ScopeFence
    "Nonzero classes in real cohomology are a scope definition, not an Aleph theorem" :=
  ⟨()⟩

def foc000_aronsson_withdrawn : WithdrawnClaim
    "The general Aronsson equation for arbitrary cochains is withdrawn" :=
  ⟨()⟩

end Aleph.Discovery
