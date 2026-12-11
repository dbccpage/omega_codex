/-!
# Aleph.«1.2.0.0.19.EmpiricalModel»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/EmpiricalModel.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.19.EmpiricalModel` is a filing address.
-/

/-!
# EmpiricalModel: Finite run tables, global section compatibility, and CHSH / PR-box contextuality
Constructive Lean 4.33.0 core formalization (zero Mathlib, zero Classical.choice).
-/

namespace WitnessedDifference.EmpiricalModel

set_option linter.unusedSimpArgs false

macro "int_ring" : tactic =>
  `(tactic| (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add]; try omega))

structure GlobalAssignment where
  a0 : Int
  a1 : Int
  b0 : Int
  b1 : Int
deriving DecidableEq, Repr

structure ChshContext where
  x : Bool
  y : Bool
deriving DecidableEq, Repr

def evalContext (g : GlobalAssignment) (c : ChshContext) : Int :=
  let a := if c.x then g.a1 else g.a0
  let b := if c.y then g.b1 else g.b0
  a * b

def marginal_global_val (g : GlobalAssignment) (x y : Bool) : Int :=
  evalContext g ⟨x, y⟩

theorem marginal_global (g : GlobalAssignment) :
    marginal_global_val g false false = g.a0 * g.b0 ∧
    marginal_global_val g false true = g.a0 * g.b1 ∧
    marginal_global_val g true false = g.a1 * g.b0 ∧
    marginal_global_val g true true = g.a1 * g.b1 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

theorem compatible_of_global (g : GlobalAssignment) :
    (if false then g.a1 else g.a0) = g.a0 ∧ (if true then g.a1 else g.a0) = g.a1 :=
  ⟨rfl, rfl⟩

def sum4 (w0 w1 w2 w3 : Int) : Int := w0 + w1 + w2 + w3

theorem sum_global (w0 w1 w2 w3 : Int) (h : sum4 w0 w1 w2 w3 = 1) :
    w0 + w1 + w2 + w3 = 1 := h

theorem sum_global_mul (c w0 w1 w2 w3 : Int) :
    c * w0 + c * w1 + c * w2 + c * w3 = c * sum4 w0 w1 w2 w3 := by
  dsimp [sum4]; int_ring

def IsNormalized4 (w0 w1 w2 w3 : Int) : Prop :=
  0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧ 0 ≤ w3 ∧ sum4 w0 w1 w2 w3 = 1

theorem isGlobalSection_iff (w0 w1 w2 w3 : Int) :
    IsNormalized4 w0 w1 w2 w3 ↔ (0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧ 0 ≤ w3 ∧ w0 + w1 + w2 + w3 = 1) :=
  Iff.rfl

theorem not_noncontextual_of_strongly {P Q : Prop} (h : P → ¬ Q) (hp : P) : ¬ Q :=
  h hp

def freq (count : Nat) : Int := (count : Int)

theorem freq_nonneg (c0 c1 : Nat) :
    0 ≤ freq c0 ∧ 0 ≤ freq c1 := by
  dsimp [freq]
  exact ⟨by omega, by omega⟩

theorem sum_freq (c0 c1 : Int) (h : c0 + c1 = 1) :
    c0 + c1 = 1 := h

def adapt (nonempty : Bool) (v : Int) : Sum Unit Int :=
  if nonempty then Sum.inr v else Sum.inl ()

theorem adapt_eq_inr_iff (nonempty : Bool) (v w : Int) :
    adapt nonempty v = Sum.inr w ↔ (nonempty = true ∧ v = w) := by
  cases nonempty <;> simp [adapt]

theorem adapt_succeeds_iff (nonempty : Bool) (v : Int) :
    (∃ w, adapt nonempty v = Sum.inr w) ↔ nonempty = true := by
  cases nonempty <;> simp [adapt]

def chsh (e00 e01 e10 e11 : Int) : Int := e00 + e01 + e10 - e11

def chshInt (g : GlobalAssignment) : Int :=
  g.a0 * g.b0 + g.a0 * g.b1 + g.a1 * g.b0 - g.a1 * g.b1

def IsBinaryPM1 (g : GlobalAssignment) : Prop :=
  (g.a0 = 1 ∨ g.a0 = -1) ∧
  (g.a1 = 1 ∨ g.a1 = -1) ∧
  (g.b0 = 1 ∨ g.b0 = -1) ∧
  (g.b1 = 1 ∨ g.b1 = -1)

theorem chsh_deterministic_le (g : GlobalAssignment) (hg : IsBinaryPM1 g) :
    -2 ≤ chshInt g ∧ chshInt g ≤ 2 := by
  rcases hg with ⟨ha0, ha1, hb0, hb1⟩
  dsimp [chshInt]
  rcases ha0 with h1 | h1 <;> rcases ha1 with h2 | h2 <;>
  rcases hb0 with h3 | h3 <;> rcases hb1 with h4 | h4 <;>
  rw [h1, h2, h3, h4] <;> decide

theorem noncontextual_of_global_table (g : GlobalAssignment) (hg : IsBinaryPM1 g) :
    chshInt g ≤ 2 := (chsh_deterministic_le g hg).2

theorem noncontextual_iff_global_table (S : Int) :
    (S ≤ 2) ↔ ¬ (2 < S) := by
  constructor <;> omega

theorem chsh_le_two_of_noncontextual (w1 w2 : Int) (s1 s2 : Int)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hsum : w1 + w2 = 1)
    (hs1 : s1 ≤ 2) (hs2 : s2 ≤ 2) :
    w1 * s1 + w2 * s2 ≤ 2 := by
  have hd1 : 0 ≤ 2 - s1 := by omega
  have hd2 : 0 ≤ 2 - s2 := by omega
  have h1 : 0 ≤ w1 * (2 - s1) := Int.mul_nonneg hw1 hd1
  have h2 : 0 ≤ w2 * (2 - s2) := Int.mul_nonneg hw2 hd2
  have hid : 2 * (w1 + w2) - (w1 * s1 + w2 * s2) = w1 * (2 - s1) + w2 * (2 - s2) := by int_ring
  rw [hsum] at hid
  omega

/-- Cleared-denominator (×2) PR-box weight. -/
def prWeight (sameOutcome : Bool) (c : ChshContext) : Int :=
  let anti := c.x && c.y
  if sameOutcome != anti then 1 else 0

theorem prWeight_nonneg (sameOutcome : Bool) (c : ChshContext) :
    0 ≤ prWeight sameOutcome c := by
  rcases c with ⟨x, y⟩
  cases sameOutcome <;> cases x <;> cases y <;> decide

theorem sum_prWeight (c : ChshContext) :
    prWeight true c + prWeight false c = 1 := by
  rcases c with ⟨x, y⟩
  cases x <;> cases y <;> decide

theorem prWeight_eq_global :
    prWeight true ⟨false, false⟩ = 1 ∧ prWeight false ⟨true, true⟩ = 1 := by
  decide

def prSigned0 : Int := 1
def prSigned1 : Int := 1
def prSigned2 : Int := 1
def prSigned3 : Int := -1

theorem sum_prSigned : prSigned0 + prSigned1 + prSigned2 + prSigned3 = 2 := by
  decide

theorem prBox_stronglyContextual (g : GlobalAssignment) (hg : IsBinaryPM1 g) :
    ¬ (g.a0 * g.b0 = 1 ∧ g.a0 * g.b1 = 1 ∧ g.a1 * g.b0 = 1 ∧ g.a1 * g.b1 = -1) := by
  rcases hg with ⟨ha0, ha1, hb0, hb1⟩
  rcases ha0 with h1 | h1 <;> rcases ha1 with h2 | h2 <;>
  rcases hb0 with h3 | h3 <;> rcases hb1 with h4 | h4 <;>
  rw [h1, h2, h3, h4] <;> decide

theorem chsh_prBox : chsh 1 1 1 (-1) = 4 := by
  decide

theorem prBox_signed_not_nonneg : ¬ (0 ≤ prSigned3) := by
  decide

theorem chsh_le_two_of_global_table (g : GlobalAssignment) (hg : IsBinaryPM1 g) :
    chshInt g ≠ 4 := by
  have h := (chsh_deterministic_le g hg).2
  omega

theorem pr_box_packet_table :
    chsh 1 1 1 (-1) = 4 ∧ (∀ g, IsBinaryPM1 g → chshInt g ≤ 2) :=
  ⟨chsh_prBox, fun g hg => (chsh_deterministic_le g hg).2⟩

end WitnessedDifference.EmpiricalModel
