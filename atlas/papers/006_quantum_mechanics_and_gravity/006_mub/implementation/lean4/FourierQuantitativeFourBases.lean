import Mathlib.Tactic.Ring

/-!
# Cleared-denominator checks near the Fourier–Diţă family

Stage 0 is collar arithmetic. The rational identity
`(3/2000)^2 - 2·(1/1000)^2 = 1/4_000_000` is recorded here as two integer
equations. That slack is positive and strictly below `ε = 1/1_000_000`.
The declared prefix field `"min_margin"` is `15/2^39`, and that header field is
below `ε`. It is not a walk of every leaf `"margin"`. `1/40_000 > ε`
is the same kind of comparison. None of these is an overlap gap of a quartet.

Stage 1 is the integer identity for multiplication by a complex number.
`phase_flatten_rational_unit` is the cleared form: numerator norm square `d * d`
multiplies the entry norm square. `phase_flatten_unit` is the integer-unit case
`d * d = 1` (Gaussian units). It does not re-check `3/5 + 4/5 i`.
`phase_flatten_both` composes two integer units, matching a two-sided sign.
Conjugation flips the sign of the imaginary part. FOURIER-TRANSPORT
is equality of squared deviations after those identities. It does not produce
a new gap.

A monomial squared modulus is `0` or `1`. The two inequalities below are the
cleared forms of `|0 - 1/6| > ε` and `|1 - 1/6| > ε`.

The squares `(2449/6000)^2` and `(2450/6000)^2` lie on opposite sides of `1/6`,
so that tube contains `1/6` and does not force every point above `ε`. The
midpoint residue is one rational, not the whole tube.

This file does not claim a gap for every quartet in `U(6)^4`.
-/

namespace MUB.FourierQuantitativeFourBases

/-- Cleared form of `(3/2000)^2 - 2·(1/1000)^2 = 1/4_000_000`. -/
theorem stage0_collar_slack :
    (3 : Int) ^ 2 * 1000 ^ 2 - 2 * 2000 ^ 2 = 1000000 ∧
      (2000 : Int) ^ 2 * 1000 ^ 2 = 1000000 * 4000000 := by
  decide

/-- Cleared form of `2·(1/1000)^2 < (3/2000)^2`. -/
theorem stage0_target_inside_cert_collar :
    2 * (2000 : Int) ^ 2 < 9 * 1000 ^ 2 := by
  decide

/-- `1/4_000_000` is positive and strictly below `1/1_000_000`. Not an overlap gap. -/
theorem stage0_collar_slack_below_eps :
    (0 : Int) < 4000000 ∧ (1000000 : Int) < 4000000 := by
  decide

/-- Cleared form of the prefix field `15/549755813888 < 1/1_000_000`.
This is `"min_margin"`, not a leaf `"margin"`. -/
theorem stage0_declared_header_min_margin_below_eps :
    (15 : Int) * 1000000 < 549755813888 := by
  decide

/-- `1/40000 = 25/1_000_000 > 1/1_000_000`. Comparison only, not a Fourier overlap bound. -/
theorem one_over_40000_exceeds_eps :
    (25 : Int) * 40000 = 1000000 ∧ (1 : Int) < 25 := by
  decide

/-- `2 ≤ 2^28`, the cleared form of `1/2 ≥ 1/2^28`. -/
theorem sample_one_half_clears_dyadic_scale :
    (2 : Nat) ≤ 2 ^ 28 := by
  decide

/-- Integer bounds placing `√6` and `√2` between consecutive thousandths.
`2449/1000 < √6 < 2450/1000` and `1414/1000 < √2 < 1415/1000`. -/
theorem sqrt_integer_bounds :
    (2449 : Int) ^ 2 < 6 * 1000 ^ 2 ∧ 6 * 1000 ^ 2 < (2450 : Int) ^ 2 ∧
      (1414 : Int) ^ 2 < 2 * 1000 ^ 2 ∧ 2 * 1000 ^ 2 < (1415 : Int) ^ 2 := by
  decide

/-- Cleared form of `(2449/6000)^2 < 1/6 < (2450/6000)^2`. -/
theorem fourier_square_tube_contains_sixth :
    (2449 : Int) ^ 2 * 6 < 6000 ^ 2 ∧ (6000 : Int) ^ 2 < (2450 : Int) ^ 2 * 6 := by
  decide

/-- The closed tube meets `[1/6 - ε, 1/6 + ε]`, so it does not force a gap above `ε`.
`hi ≥ 1/6 - ε` and `lo ≤ 1/6 + ε` in cleared denominators. -/
theorem fourier_model_tube_does_not_force_eps :
    (1000000 - 6 : Int) * 6000 ^ 2 ≤ (2450 : Int) ^ 2 * 6 * 1000000 ∧
      (2449 : Int) ^ 2 * 6 * 1000000 ≤ (1000000 + 6 : Int) * 6000 ^ 2 := by
  decide

/-- Cleared form of `|(4899/12000)^2 - 1/6| > 1/1_000_000`. One rational. -/
theorem midpoint_square_exceeds_eps :
    (4899 : Int) ^ 2 * 6 - 12000 ^ 2 = 1206 ∧
      (1206 : Int) * 1000000 > 12000 ^ 2 * 6 := by
  decide

/-- Squared norm is multiplicative for one complex factor. -/
theorem phase_flatten (ar ai zr zi : Int) :
    (ar * zr - ai * zi) ^ 2 + (ar * zi + ai * zr) ^ 2 =
      (ar * ar + ai * ai) * (zr * zr + zi * zi) := by
  ring

/-- If the numerator norm square equals `d * d`, the product norm square is
`d * d` times the entry norm square. -/
theorem phase_flatten_rational_unit (ar ai zr zi d : Int)
    (hu : ar * ar + ai * ai = d * d) :
    (ar * zr - ai * zi) ^ 2 + (ar * zi + ai * zr) ^ 2 =
      (d * d) * (zr * zr + zi * zi) := by
  rw [phase_flatten, hu]

/-- `3^2 + 4^2 = 5^2`. Not an integer unit: the common square is `25`, not `1`. -/
theorem three_four_five_norm_square : (3 : Int) * 3 + 4 * 4 = 5 * 5 := by
  decide

/-- An integer factor of norm square `1` preserves the entry norm square.
The integer solutions are the Gaussian units. This does not re-check
`3/5 + 4/5 i`; that cleared identity is `phase_flatten_rational_unit`. -/
theorem phase_flatten_unit (ar ai zr zi : Int) (hu : ar * ar + ai * ai = 1) :
    (ar * zr - ai * zi) ^ 2 + (ar * zi + ai * zr) ^ 2 = zr * zr + zi * zi := by
  rw [phase_flatten, hu, one_mul]

/-- Left and right integer units compose. This is the sign case, not a rational phase. -/
theorem phase_flatten_both (ar ai cr ci zr zi : Int)
    (hu : ar * ar + ai * ai = 1) (hv : cr * cr + ci * ci = 1) :
    (cr * (ar * zr - ai * zi) - ci * (ar * zi + ai * zr)) ^ 2 +
        (cr * (ar * zi + ai * zr) + ci * (ar * zr - ai * zi)) ^ 2 =
      zr * zr + zi * zi := by
  rw [phase_flatten_unit cr ci (ar * zr - ai * zi) (ar * zi + ai * zr) hv]
  have hinner := phase_flatten_unit ar ai zr zi hu
  have hleft :
      (ar * zr - ai * zi) ^ 2 = (ar * zr - ai * zi) * (ar * zr - ai * zi) := by
    ring
  have hright :
      (ar * zi + ai * zr) ^ 2 = (ar * zi + ai * zr) * (ar * zi + ai * zr) := by
    ring
  rw [hleft, hright] at hinner
  exact hinner

/-- Negating the imaginary part does not change its square. -/
theorem conjugate_square (im : Int) : (-im) * (-im) = im * im := by
  rw [neg_mul_neg]

/-- Entrywise conjugation preserves the norm square. -/
theorem conjugate_flatten (re im : Int) :
    re * re + (-im) * (-im) = re * re + im * im := by
  rw [conjugate_square]

/-- Equal integers have equal squared deviations from any target. -/
theorem fourier_transport (a b t : Int) (h : a = b) : (a - t) ^ 2 = (b - t) ^ 2 := by
  rw [h]

theorem fourier_transport_of_phase (ar ai zr zi t : Int) (hu : ar * ar + ai * ai = 1) :
    ((ar * zr - ai * zi) ^ 2 + (ar * zi + ai * zr) ^ 2 - t) ^ 2 =
      (zr * zr + zi * zi - t) ^ 2 :=
  fourier_transport _ _ t (phase_flatten_unit ar ai zr zi hu)

theorem fourier_transport_of_both (ar ai cr ci zr zi t : Int)
    (hu : ar * ar + ai * ai = 1) (hv : cr * cr + ci * ci = 1) :
    ((cr * (ar * zr - ai * zi) - ci * (ar * zi + ai * zr)) ^ 2 +
          (cr * (ar * zi + ai * zr) + ci * (ar * zr - ai * zi)) ^ 2 - t) ^ 2 =
      (zr * zr + zi * zi - t) ^ 2 :=
  fourier_transport _ _ t (phase_flatten_both ar ai cr ci zr zi hu hv)

theorem fourier_transport_of_conjugate (re im t : Int) :
    (re * re + (-im) * (-im) - t) ^ 2 = (re * re + im * im - t) ^ 2 :=
  fourier_transport _ _ t (conjugate_flatten re im)

/-- Cleared forms of `|0 - 1/6| > ε` and `|1 - 1/6| > ε`. -/
theorem monomial_entry_gaps :
    (6 : Int) < 1000000 ∧ (6 : Int) < 5 * 1000000 := by
  decide

#print axioms stage0_collar_slack
#print axioms stage0_target_inside_cert_collar
#print axioms stage0_collar_slack_below_eps
#print axioms stage0_declared_header_min_margin_below_eps
#print axioms one_over_40000_exceeds_eps
#print axioms sample_one_half_clears_dyadic_scale
#print axioms sqrt_integer_bounds
#print axioms fourier_square_tube_contains_sixth
#print axioms fourier_model_tube_does_not_force_eps
#print axioms midpoint_square_exceeds_eps
#print axioms phase_flatten
#print axioms phase_flatten_rational_unit
#print axioms three_four_five_norm_square
#print axioms phase_flatten_unit
#print axioms phase_flatten_both
#print axioms conjugate_square
#print axioms conjugate_flatten
#print axioms fourier_transport
#print axioms fourier_transport_of_phase
#print axioms fourier_transport_of_both
#print axioms fourier_transport_of_conjugate
#print axioms monomial_entry_gaps

end MUB.FourierQuantitativeFourBases
