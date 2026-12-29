import WitnessedDifference.InnerSeparability

/-!
# Where the unit of the square readout comes from (DER-12305)

Milestone 3 (L1 to L2). DER-12304 fixed the kept split readout as `q = w (m² + n²)` with
`w = q(1,0)`. This module checks what can and cannot fix `w`.

* `homogeneous_cannot_fix`: a law that survives every positive integer rescaling (`Homogeneous`)
  and holds for one `w₀ E` with `w₀ > 0` holds for every `w E` with `w > 0`.
  `split_homogeneous`, `mix_homogeneous`: inner separability and the mixing law are such laws.
* `unit_reading`: `w = q(1,0)`.
* `coprime_count_iff`: `w E` is a natural-valued count on all of `ℤ²` whose values have no
  common divisor but units iff `w = 1`.
* `atom_agreement_iff`: one-atom agreement with the mark count, `q(1,0) = L(1,0)`, iff `w = 1`.
* `square_minus_mark`: `E − L = |m|(|m| − 1) + |n|(|n| − 1)`, so `E = L` on `{-1,0,1}²`
  (`square_eq_mark_on_unit_box`).
* `exchange_iff`: two parties with fixed readouts `w_j E`, `w_k E` agree on every record iff
  `w_j = w_k`.
* `calibration_unique`: a linear calibration `w D = t` with `D ≠ 0` has at most one solution;
  `normalization_sum`: the total over a finite list is `w` times the total of `E`.
* `ratio_free`: cross ratios `q(x) E(y) = q(y) E(x)` hold for every `w`, while
  `q(1,0) = w · L(1,0)`, so ratio-only observation is a chosen term, not a forced one.

Core only, axioms within `propext` and `Quot.sound`, integer values.
-/

namespace WitnessedDifference.UnitCalibration

open WitnessedDifference.MixingClassification
open WitnessedDifference.InnerSeparability

/-- The square readout of unit weight. -/
def E (z : P) : Int := z.1 * z.1 + z.2 * z.2

/-- Integer absolute value. -/
def absI (x : Int) : Int := (x.natAbs : Int)

/-- The mark count `|m| + |n|`. -/
def L (z : P) : Int := absI z.1 + absI z.2

/-- The readout of weight `w`. -/
def qw (w : Int) (z : P) : Int := w * E z

/-- A law on readouts that survives every positive integer rescaling. -/
def Homogeneous (Law : (P → Int) → Prop) : Prop :=
  ∀ (q : P → Int) (c : Int), 0 < c → (Law q ↔ Law (fun z => c * q z))

theorem homogeneous_cannot_fix (Law : (P → Int) → Prop) (hh : Homogeneous Law) (w₀ : Int)
    (h₀ : 0 < w₀) (hl : Law (qw w₀)) (w : Int) (hw : 0 < w) : Law (qw w) := by
  have e1 : Law (fun z => w * qw w₀ z) := (hh (qw w₀) w hw).mp hl
  have e2 : (fun z => w * qw w₀ z) = (fun z => w₀ * qw w z) := by
    funext z; simp only [qw]; rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm w w₀]
  rw [e2] at e1
  exact (hh (qw w) w₀ h₀).mpr e1

theorem split_homogeneous : Homogeneous Split := by
  intro q c hc
  constructor
  · intro h m n; simp only []; rw [h m n, Int.mul_add]
  · intro h m n
    have e := h m n
    simp only [] at e
    rw [← Int.mul_add] at e
    exact Int.eq_of_mul_eq_mul_left (by omega) e

theorem mix_homogeneous (p k : Int) : Homogeneous (fun q => MixLaw q p k) := by
  intro q c hc
  constructor
  · intro h m n
    show k * (c * q _) = p * (c * q _)
    rw [Int.mul_left_comm, h m n, Int.mul_left_comm]
  · intro h m n
    have e : k * (c * q _) = p * (c * q _) := h m n
    rw [Int.mul_left_comm k, Int.mul_left_comm p] at e
    exact Int.eq_of_mul_eq_mul_left (by omega) e

theorem unit_reading (w : Int) : qw w (1, 0) = w := by
  simp [qw, E]

/-- Natural values on all of `ℤ²`, and every common divisor of the values divides 1. -/
def CoprimeCount (q : P → Int) : Prop :=
  (∀ z, 0 ≤ q z) ∧ ∀ d : Int, (∀ z, d ∣ q z) → d ∣ 1

theorem coprime_count_iff (w : Int) : CoprimeCount (qw w) ↔ w = 1 := by
  constructor
  · intro ⟨hn, hd⟩
    have h0 : 0 ≤ w := by have := hn (1, 0); rw [unit_reading] at this; exact this
    have h1 : w ∣ 1 := hd w (fun z => ⟨E z, rfl⟩)
    have h2 := Int.eq_one_of_dvd_one h0 h1
    exact h2
  · intro h
    subst h
    refine ⟨fun z => ?_, fun d hd => ?_⟩
    · simp only [qw, E, Int.one_mul]
      exact Int.add_nonneg (sq_nonneg_int z.1) (sq_nonneg_int z.2)
    · have := hd (1, 0); rw [unit_reading] at this; exact this

theorem L_unit : L (1, 0) = 1 := by decide

theorem atom_agreement_iff (w : Int) : qw w (1, 0) = L (1, 0) ↔ w = 1 := by
  rw [unit_reading, L_unit]

theorem absI_mul_self (x : Int) : absI x * absI x = x * x := by
  simp only [absI]; exact Int.natAbs_mul_self' x

theorem square_minus_mark (z : P) :
    E z - L z = absI z.1 * (absI z.1 - 1) + absI z.2 * (absI z.2 - 1) := by
  simp only [E, L, Int.mul_sub, Int.mul_one, absI_mul_self]
  omega

theorem square_eq_mark_on_unit_box (m n : Int) (hm : -1 ≤ m ∧ m ≤ 1) (hn : -1 ≤ n ∧ n ≤ 1) :
    E (m, n) = L (m, n) := by
  have hm' : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  have hn' : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  rcases hm' with rfl | rfl | rfl <;> rcases hn' with rfl | rfl | rfl <;> decide

theorem exchange_iff (wj wk : Int) : (∀ z, qw wj z = qw wk z) ↔ wj = wk := by
  constructor
  · intro h; have := h (1, 0); rw [unit_reading, unit_reading] at this; exact this
  · intro h z; rw [h]

theorem calibration_unique (D t w₁ w₂ : Int) (hD : D ≠ 0) (h₁ : w₁ * D = t) (h₂ : w₂ * D = t) :
    w₁ = w₂ := by
  rw [← h₂, Int.mul_comm w₁, Int.mul_comm w₂] at h₁
  exact Int.eq_of_mul_eq_mul_left hD h₁

/-- Total of a readout over a finite list of records. -/
def total (q : P → Int) : List P → Int
  | [] => 0
  | z :: S => q z + total q S

theorem normalization_sum (w : Int) (S : List P) : total (qw w) S = w * total E S := by
  induction S with
  | nil => simp [total]
  | cons z S ih => simp only [total, ih, qw, Int.mul_add]

theorem ratio_free (w : Int) (x y : P) : qw w x * E y = qw w y * E x := by
  simp only [qw, Int.mul_assoc, Int.mul_comm (E x) (E y)]

theorem ratio_to_marks_reads_w (w : Int) : qw w (1, 0) = w * L (1, 0) := by
  rw [unit_reading, L_unit, Int.mul_one]

end WitnessedDifference.UnitCalibration
