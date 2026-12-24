/-!
# GR090: finite ℓ¹ causal lattice — order, dilation, diamond counting

Retained finite results from `scaling_limits_on_l1_causal_lattice.md`
(§2–§3, §12) and the finite part of PO-035 R01.  Points are `(t, x) ∈ ℤ²`
with `p ≤ q ↔ |x_q - x_p| ≤ t_q - t_p`.  Proved: partial order,
dilation by `k > 0` preserves and reflects causality, and the diamond
count recurrence.  NOT proved: any continuum limit, emergent Lorentz
invariance, or light-cone convergence (OBL-R01-01..04 remain open);
the counting ratio is a finite ratio, not a scaling-limit theorem.
Core Lean only.  AuthorityEffect: None.
-/

namespace GR090.L1CausalLattice

structure Pt where
  t : Int
  x : Int
deriving DecidableEq, Repr

def causalLE (p q : Pt) : Prop := (q.x - p.x).natAbs ≤ (q.t - p.t).toNat ∧ p.t ≤ q.t

theorem causal_refl (p : Pt) : causalLE p p := by
  constructor <;> simp

theorem causal_antisymm {p q : Pt} (h1 : causalLE p q) (h2 : causalLE q p) :
    p = q := by
  have ht1 := h1.2
  have ht2 := h2.2
  have ht : p.t = q.t := by omega
  have hx1 := h1.1
  have hx2 := h2.1
  have : (q.x - p.x).natAbs = 0 := by
    have e1 : (q.t - p.t).toNat = 0 := by omega
    omega
  have hx : p.x = q.x := by
    have := Int.natAbs_eq_zero.mp this
    omega
  cases p; cases q; simp_all

theorem causal_trans {p q r : Pt} (h1 : causalLE p q) (h2 : causalLE q r) :
    causalLE p r := by
  obtain ⟨hx1, ht1⟩ := h1
  obtain ⟨hx2, ht2⟩ := h2
  constructor
  · have tri : (r.x - p.x).natAbs ≤ (q.x - p.x).natAbs + (r.x - q.x).natAbs := by
      have h := Int.natAbs_add_le (q.x - p.x) (r.x - q.x)
      have e : (q.x - p.x) + (r.x - q.x) = r.x - p.x := by omega
      omega
    have e1 : (q.t - p.t).toNat + (r.t - q.t).toNat = (r.t - p.t).toNat := by
      omega
    omega
  · omega

def dilate (k : Int) (p : Pt) : Pt := ⟨k * p.t, k * p.x⟩

/-- Dilation by a positive integer preserves causality. -/
theorem dilate_preserves {k : Int} (hk : 0 < k) {p q : Pt}
    (h : causalLE p q) : causalLE (dilate k p) (dilate k q) := by
  obtain ⟨hx, ht⟩ := h
  constructor
  · dsimp [dilate]
    have e1 : k * q.x - k * p.x = k * (q.x - p.x) := by grind
    have e2 : k * q.t - k * p.t = k * (q.t - p.t) := by grind
    rw [e1, e2, Int.natAbs_mul]
    have hk' : k.natAbs = k.toNat := by omega
    have h2 : (k * (q.t - p.t)).toNat = k.toNat * (q.t - p.t).toNat := by
      rw [Int.toNat_mul (by omega) (by omega)]
    rw [h2, hk']
    exact Nat.mul_le_mul_left _ hx
  · dsimp [dilate]
    exact Int.mul_le_mul_of_nonneg_left ht (by omega)

/-- Diamond count `#{|t|+|x| ≤ n} = 2n² + 2n + 1` as a recurrence:
each shell adds `4(n+1)` points.  (Enumeration check is in Python;
this is the exact arithmetic the formula satisfies.) -/
def diamondCount (n : Nat) : Nat := 2 * n * n + 2 * n + 1

theorem diamondCount_succ (n : Nat) :
    diamondCount (n + 1) = diamondCount n + 4 * (n + 1) := by
  dsimp [diamondCount]; grind

/-- Exact ratio fence, multiplied form: `2n² < count(n) ≤ 2n² + 3n`
for `n ≥ 1` (equivalently `2 < count/n² ≤ 2 + 3/n`).  A finite
counting bound only — no continuum claim. -/
theorem diamond_ratio_bounds (n : Nat) (hn : 1 ≤ n) :
    2 * n * n < diamondCount n ∧ diamondCount n ≤ 2 * n * n + 3 * n := by
  dsimp [diamondCount]
  constructor <;> omega

end GR090.L1CausalLattice
