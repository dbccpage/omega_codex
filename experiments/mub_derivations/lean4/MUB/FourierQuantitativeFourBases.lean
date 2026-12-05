import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum

/-!
# Quantitative 4-basis gap near the Fourier–Diţă family

Stage 0 is the live audit arithmetic: `eps_cert = 3/2000`, `eps_target = 1/1000`,
collar slack `1/4_000_000`, and `η_Fourier = 1/40_000 > ε_Fourier = 1/1_000_000`.
Stage 1 flattens monomial phases. FOURIER-TRANSPORT identifies squared moduli
before and after that flattening, and after entrywise conjugation.

`quantitative_four_bases` transports a deviation the caller already knows is
above `1/40_000`. It does not derive that deviation from the global cover.
The collar slack compares radii and is smaller than `ε_Fourier`. The recorded
leaf margin `15/2^39` is smaller than `ε_Fourier`. The squared tube around
`1/√6` still contains `1/6`.
-/

noncomputable section
namespace MUB.FourierQuantitativeFourBases

/-- Stage 0. Collar slack `(3/2000)^2 - 2(1/1000)^2 = 1/4_000_000`. -/
theorem stage0_collar_slack :
    ((3 : ℚ) / 2000) ^ 2 - 2 * ((1 : ℚ) / 1000) ^ 2 = 1 / 4000000 := by
  norm_num

/-- Stage 0. The target box sits inside the certified collar:
`(√2 / 1000)^2 = 2/10^6 < (3/2000)^2`. -/
theorem stage0_target_inside_cert_collar :
    2 * ((1 : ℚ) / 1000) ^ 2 < ((3 : ℚ) / 2000) ^ 2 := by
  norm_num

/-- Stage 0. `η_Fourier = 1/40_000 = 25/1_000_000 > 14·10^{-6}` and `> ε_Fourier`. -/
theorem stage0_eta_fourier :
    ((1 : ℚ) / 40000) = 25 / 1000000 ∧
      (25 : ℚ) / 1000000 > 14 / 1000000 ∧
      (1 : ℚ) / 40000 > 1 / 1000000 := by
  norm_num

/-- Stage 0. `1/1_000_000 < 1/40_000`, the comparison that turns the audited gap into `ε`. -/
theorem stage0_eps_lt_eta :
    (1 : ℚ) / 1000000 < (1 : ℚ) / 40000 := by
  norm_num

/-- Collar slack is positive and strictly below `ε_Fourier`. It is not an overlap gap. -/
theorem stage0_collar_slack_below_eps :
    0 < (1 : ℚ) / 4000000 ∧ (1 : ℚ) / 4000000 < 1 / 1000000 := by
  norm_num

/-- The global cover's declared leaf margin `15/2^39` does not meet `ε_Fourier`. -/
theorem stage0_global_leaf_margin_below_eps :
    (15 : ℚ) / 549755813888 < 1 / 1000000 := by
  norm_num

/-- The rational tube around `1/√6` still contains the exact Fourier value `1/6`. -/
theorem near_fourier_square_enclosure_contains_sixth :
    ((2449 : ℚ) / 6000) ^ 2 < 1 / 6 ∧ (1 : ℚ) / 6 < ((2450 : ℚ) / 6000) ^ 2 := by
  norm_num

/-- Stage 0. The non-`ortho_edge` sample `1/2` clears zero at scale `2^28`. -/
theorem stage0_scale_clearance :
    (2 : ℚ) ^ 28 = 268435456 ∧ (1 : ℚ) / 2 ≥ 1 / (2 : ℚ) ^ 28 := by
  norm_num

/-- Integer bounds `2449/1000 < √6 < 2450/1000` and `1414/1000 < √2 < 1415/1000`. -/
theorem stage0_sqrt_integer_bounds :
    (2449 : ℚ) ^ 2 < 6 * 1000 ^ 2 ∧ (2450 : ℚ) ^ 2 > 6 * 1000 ^ 2 ∧
      (1414 : ℚ) ^ 2 < 2 * 1000 ^ 2 ∧ (1415 : ℚ) ^ 2 > 2 * 1000 ^ 2 := by
  norm_num

theorem sqrt6_bounds :
    ((2449 : ℚ) / 1000 : ℝ) < Real.sqrt 6 ∧ Real.sqrt 6 < ((2450 : ℚ) / 1000 : ℝ) := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  · exact (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

theorem sqrt2_bounds :
    ((1414 : ℚ) / 1000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < ((1415 : ℚ) / 1000 : ℝ) := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  · exact (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

/-- Midpoint model of `1/√6` lies in an interval of width `1/6000 ≤ 1/1000`. -/
theorem model_real_entry_within_target :
    (2449 : ℚ) / 6000 ≤ 4899 / 12000 ∧
      4899 / 12000 ≤ 2450 / 6000 ∧
      (2450 : ℚ) / 6000 - 2449 / 6000 ≤ 1 / 1000 := by
  norm_num

/-- That same midpoint already misses `1/6` by more than `ε_Fourier`. -/
theorem model_entry_exceeds_eps :
    (1 : ℚ) / 1000000 < |((4899 : ℚ) / 12000) ^ 2 - 1 / 6| := by
  norm_num

/-- Stage 1. A unit-modulus factor does not change `normSq`. -/
theorem normSq_phase_mul (a z : ℂ) (ha : Complex.normSq a = 1) :
    Complex.normSq (a * z) = Complex.normSq z := by
  rw [Complex.normSq_mul, ha, one_mul]

/-- Stage 1 phase-flattening lemma. Left and right monomial phases preserve `normSq`. -/
theorem phase_flatten_normSq (H : Fin 6 → Fin 6 → ℂ) (r c : Fin 6 → ℂ)
    (hr : ∀ i, Complex.normSq (r i) = 1) (hc : ∀ j, Complex.normSq (c j) = 1)
    (i j : Fin 6) :
    Complex.normSq (r i * H i j * c j) = Complex.normSq (H i j) := by
  rw [Complex.normSq_mul, Complex.normSq_mul, hr i, hc j, one_mul, mul_one]

/-- Entrywise conjugation preserves `normSq`. -/
theorem conjugate_flatten_normSq (z : ℂ) :
    Complex.normSq (star z) = Complex.normSq z := by
  simp [Complex.star_def, Complex.normSq_conj]

/-- FOURIER-TRANSPORT. Phase flattening and conjugation preserve the deviation from `1/6`. -/
theorem fourier_transport {z w : ℂ} (h : Complex.normSq z = Complex.normSq w) :
    |Complex.normSq z - (1 / 6 : ℝ)| = |Complex.normSq w - (1 / 6 : ℝ)| := by
  rw [h]

theorem fourier_transport_of_phase (H : Fin 6 → Fin 6 → ℂ) (r c : Fin 6 → ℂ)
    (hr : ∀ i, Complex.normSq (r i) = 1) (hc : ∀ j, Complex.normSq (c j) = 1)
    (i j : Fin 6) :
    |Complex.normSq (r i * H i j * c j) - (1 / 6 : ℝ)| =
      |Complex.normSq (H i j) - (1 / 6 : ℝ)| :=
  fourier_transport (phase_flatten_normSq H r c hr hc i j)

theorem fourier_transport_of_conjugate (z : ℂ) :
    |Complex.normSq (star z) - (1 / 6 : ℝ)| = |Complex.normSq z - (1 / 6 : ℝ)| :=
  fourier_transport (conjugate_flatten_normSq z)

/-- The audited rational gap survives exact transport. -/
theorem quantitative_four_bases {raw flattened : ℚ}
    (h_transport : raw = flattened) (h_audit : (1 : ℚ) / 40000 < flattened) :
    (1 : ℚ) / 1000000 < raw := by
  rw [h_transport]
  exact lt_trans stage0_eps_lt_eta h_audit

/-- Real form: a phase-flattened entry keeps a gap above `1/40_000`, hence above `ε`. -/
theorem quantitative_four_bases_phase (H : Fin 6 → Fin 6 → ℂ) (r c : Fin 6 → ℂ)
    (hr : ∀ i, Complex.normSq (r i) = 1) (hc : ∀ j, Complex.normSq (c j) = 1)
    (i j : Fin 6)
    (h_audit : (1 : ℝ) / 40000 < |Complex.normSq (H i j) - (1 / 6 : ℝ)|) :
    (1 : ℝ) / 1000000 < |Complex.normSq (r i * H i j * c j) - (1 / 6 : ℝ)| := by
  rw [fourier_transport_of_phase H r c hr hc i j]
  exact lt_trans (by norm_num) h_audit

theorem quantitative_four_bases_conjugate (z : ℂ)
    (h_audit : (1 : ℝ) / 40000 < |Complex.normSq z - (1 / 6 : ℝ)|) :
    (1 : ℝ) / 1000000 < |Complex.normSq (star z) - (1 / 6 : ℝ)| := by
  rw [fourier_transport_of_conjugate z]
  exact lt_trans (by norm_num) h_audit

/-- The representative swap overlap `|1 - 1/6|` is the transported gap on a concrete pair. -/
theorem concrete_selector_gap :
    (1 : ℚ) / 1000000 < |(1 : ℚ) - 1 / 6| := by
  have h_audit : (1 : ℚ) / 40000 < |(1 : ℚ) - 1 / 6| := by norm_num
  exact quantitative_four_bases rfl h_audit

#print axioms stage0_collar_slack
#print axioms stage0_target_inside_cert_collar
#print axioms stage0_eta_fourier
#print axioms stage0_eps_lt_eta
#print axioms stage0_collar_slack_below_eps
#print axioms stage0_global_leaf_margin_below_eps
#print axioms near_fourier_square_enclosure_contains_sixth
#print axioms stage0_scale_clearance
#print axioms phase_flatten_normSq
#print axioms conjugate_flatten_normSq
#print axioms fourier_transport
#print axioms fourier_transport_of_phase
#print axioms quantitative_four_bases
#print axioms quantitative_four_bases_phase
#print axioms quantitative_four_bases_conjugate
#print axioms concrete_selector_gap

end MUB.FourierQuantitativeFourBases
