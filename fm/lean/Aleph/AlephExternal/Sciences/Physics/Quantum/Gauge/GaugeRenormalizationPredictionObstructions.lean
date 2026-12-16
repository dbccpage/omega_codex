import AlephExternal.Sciences.Physics.Quantum.Gauge.GaugeNeutrinoModeObstructions
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases

/-!
# AlephExternal.Sciences.Physics.Quantum.Gauge.GaugeRenormalizationPredictionObstructions

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeRenormalizationPredictionObstructions.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-substantive-mathlib.
AuthorityEffect: None. Original sha256: 825ca2960cb3ba9809d283a0d3823522a98ba9c80ea6d65aa6aba50bc97eccf8
-/

/-!
Checks for manuscript pp.206-215. Fourier derivatives reuse the existing
circle implementation. Numerical strings, units and experimental inputs are
supplied, not derived from the proposed physical theory. The quantum-tensor
matrix tests one explicitly stated component interpretation; the printed
norms do not determine that interpretation. No full renormalization,
Navier-Stokes, scattering or experimental-response theorem is claimed.
-/

noncomputable section
open scoped Matrix
open GaugeNeutrinoModeObstructions
namespace GaugeRenormalizationPredictionObstructions

theorem circle_second_derivative (n : ℤ) (t : ℝ) :
    HasDerivAt
      (fun x : ℝ => deriv (fun y : ℝ =>
        fourier n (y : AddCircle (2 * Real.pi))) x)
      (-(n : ℂ)^2 * fourier n (t : AddCircle (2 * Real.pi))) t := by
  have hf : (fun x : ℝ => deriv (fun y : ℝ =>
      fourier n (y : AddCircle (2 * Real.pi))) x) =
      (fun x : ℝ => Complex.I * n * fourier n (x : AddCircle (2 * Real.pi))) := by
    funext x
    exact (circle_fourier_derivative n x).deriv
  rw [hf]
  convert (circle_fourier_derivative n t).const_mul (Complex.I * n) using 1
  ring_nf
  simp

theorem positive_circle_modes_have_gap (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) ≤ (n : ℝ)^2 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem positive_circle_spectrum_unbounded (B : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ B < (n : ℝ)^2 ∧
      (fourier (n : ℤ) : C(AddCircle (2 * Real.pi), ℂ)) ≠ 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max B 1)
  have hB : B < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have h1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by exact_mod_cast (le_of_lt h1)
  exact ⟨n, hn1, by nlinarith, circle_all_modes_nonzero n⟩

theorem square_derivative (t : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
  convert (hasDerivAt_id t).pow 2 using 1
  · funext x
    rfl
  · simp

theorem square_finite_difference (t h : ℝ) (hh : h ≠ 0) :
    ((t+h)^2-t^2)/h = 2*t+h := by field_simp; ring

theorem finite_difference_not_derivative (t h : ℝ) (hh : h ≠ 0) :
    ((t+h)^2-t^2)/h ≠ deriv (fun x : ℝ => x^2) t := by
  rw [square_finite_difference t h hh, (square_derivative t).deriv]
  intro he
  apply hh
  linarith

/-- x is the chosen logarithmic scale coordinate. -/
theorem beta_coordinate_chain_rule (k : ℝ → ℝ) (a b x beta : ℝ)
    (hk : HasDerivAt k beta (a*x+b)) :
    HasDerivAt (fun y : ℝ => k (a*y+b)) (beta*a) x := by
  simpa [Function.comp_def] using
    hk.comp x (((hasDerivAt_id x).const_mul a).add_const b)

theorem unnormalized_scalar_trace (N : ℕ) (beta : ℝ) :
    Matrix.trace (beta • (1 : Matrix (Fin N) (Fin N) ℝ)) = N*beta := by
  simp [Matrix.trace, Matrix.diag]

theorem scalar_trace_can_change_beta :
    Matrix.trace ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≠ 3 := by
  rw [unnormalized_scalar_trace]
  norm_num

def printedHopfForm (z v : Fin 5 → ℂ) : ℂ :=
  Complex.I * ∑ j, (star (z j) * v j - z j * star (v j))

theorem printed_hopf_vertical_normalization :
    let z : Fin 5 → ℂ := ![1,0,0,0,0]
    let v : Fin 5 → ℂ := ![Complex.I,0,0,0,0]
    (∑ j, Complex.normSq (z j)) = 1 ∧
      (∑ j, star (z j)*v j).re = 0 ∧
      v = (fun j => Complex.I*z j) ∧
      printedHopfForm z v = -2 := by
  dsimp only
  constructor
  · norm_num [Fin.sum_univ_succ]
  constructor
  · simp [Fin.sum_univ_succ]
  constructor
  · funext j; fin_cases j <;> simp
  · norm_num [printedHopfForm, Fin.sum_univ_succ, mul_add]

theorem quoted_planck_time_ratio :
    (200000000 : ℚ) <
      (1616/10^38)/(5391247/10^50) ∧
      (1616/10^38)/(5391247/10^50) < 400000000 := by norm_num

/-- F is a covector and D swaps coordinates. Orthogonality after D does not
put the original variation in the kernel of F. -/
theorem orthogonality_after_operator_not_kernel :
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]
    let u : Fin 2 → ℝ := ![0,1]
    let F : Fin 2 → ℝ := ![0,1]
    dotProduct F (D *ᵥ u) = 0 ∧ dotProduct F u = 1 := by
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

def candidateQGT (w : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(w:ℂ)^2, Complex.I*w/2; -Complex.I*w/2, (w:ℂ)^2]

theorem candidate_qgt_hermitian (w : ℝ) :
    (candidateQGT w).conjTranspose = candidateQGT w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [candidateQGT, Matrix.conjTranspose_apply]

theorem candidate_qgt_quadratic (w : ℝ) :
    let v : Fin 2 → ℂ := ![1,Complex.I]
    star v ⬝ᵥ (candidateQGT w *ᵥ v) = ((2*w^2-w : ℝ) : ℂ) := by
  dsimp only
  simp [candidateQGT, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring_nf
  simp
  ring

theorem candidate_qgt_negative_witness (w : ℝ) (hw : 0 < w) (hw2 : w < 1/2) :
    (star (![1,Complex.I] : Fin 2 → ℂ) ⬝ᵥ
      (candidateQGT w *ᵥ ![1,Complex.I])).re < 0 := by
  rw [candidate_qgt_quadratic]
  simp only [Complex.ofReal_re]
  nlinarith [mul_pos hw (show 0 < 1-2*w by linarith)]

def tableAcceleration : Fin 5 → ℚ := ![1,10,981/100,981/100,981/100]
def tableLength : Fin 5 → ℚ := ![1,1,1,10,100]
def tableDuration : Fin 5 → ℚ := ![1,1,47/10,13/10,3]
def phaseValues (i : Fin 5) : ℚ :=
  (4238/10^9)*tableAcceleration i*(tableDuration i)^2/tableLength i
def steeringValues (i : Fin 5) : ℚ :=
  (4238/10^9)*tableAcceleration i*tableDuration i/299792458
def polarizationValues (i : Fin 5) : ℚ :=
  (4922/10^12)*tableAcceleration i*(tableDuration i)^2/tableLength i

/-- Independent half-rounding-unit bounds around every printed two-digit
entry, conditional on the two rounded prefactors supplied in the table note. -/
theorem phase_table_rounding (i : Fin 5) :
    |phaseValues i - (![42/10^7,42/10^6,92/10^5,70/10^7,37/10^7] : Fin 5 → ℚ) i| <
      (![5/10^8,5/10^7,5/10^6,5/10^8,5/10^8] : Fin 5 → ℚ) i := by
  fin_cases i <;> norm_num [phaseValues, tableAcceleration, tableDuration, tableLength]

theorem steering_table_rounding (i : Fin 5) :
    |steeringValues i - (![14/10^15,14/10^14,65/10^14,18/10^14,42/10^14] : Fin 5 → ℚ) i| <
      (![5/10^16,5/10^15,5/10^15,5/10^15,5/10^15] : Fin 5 → ℚ) i := by
  fin_cases i <;> norm_num [steeringValues, tableAcceleration, tableDuration]

theorem polarization_table_rounding (i : Fin 5) :
    |polarizationValues i - (![49/10^10,49/10^9,11/10^7,82/10^10,43/10^10] : Fin 5 → ℚ) i| <
      (![5/10^11,5/10^10,5/10^8,5/10^11,5/10^11] : Fin 5 → ℚ) i := by
  fin_cases i <;> norm_num [polarizationValues, tableAcceleration, tableDuration, tableLength]

theorem corrected_neutrino_comparison :
    |(18722091/250000000000 : ℚ) - 753/10^7| < 18/10^7 ∧
    |(614903979/250000000000 : ℚ) - 2453/10^6| < 33/10^6 ∧
    (970+8708+49604 : ℚ)/10^6 = 59282/10^6 ∧
    (59282 : ℚ)/10^6 < 12/100 := by norm_num

theorem quoted_electron_uncertainty_inflation :
    (13/10^12 : ℚ)/(13/10^14) = 100 := by norm_num

theorem electron_literal_point_offset :
    |(1159652180/10^12 : ℚ) - 115965218059/10^14|/(13/10^14) = 59/13 := by
  norm_num

theorem electron_rounding_lower_offset (p : ℝ)
    (hp : |p-1159652180/10^12| ≤ 1/(2*10^12)) :
    (9/13 : ℝ) ≤ |p-115965218059/10^14|/(13/10^14) := by
  obtain ⟨_, hu⟩ := abs_le.mp hp
  rw [le_div_iff₀ (by norm_num)]
  have h := neg_le_abs (p-115965218059/10^14)
  linarith

theorem supplied_muon_comparisons :
    (1165920747-1165920715 : ℚ)/145 = 32/145 ∧
    (1165920715-1165920330 : ℚ)/(1165920747-1165920715) = 385/32 ∧
    (1165920715-1165918100 : ℚ)/(1165920747-1165920715) = 2615/32 ∧
    (1165920747-1165918100 : ℚ)/10^12 = 2647/10^12 ∧
    (1165920747-1165920330 : ℚ)/10^12 = 417/10^12 := by norm_num

end GaugeRenormalizationPredictionObstructions

#print axioms GaugeRenormalizationPredictionObstructions.circle_second_derivative
#print axioms GaugeRenormalizationPredictionObstructions.positive_circle_modes_have_gap
#print axioms GaugeRenormalizationPredictionObstructions.positive_circle_spectrum_unbounded
#print axioms GaugeRenormalizationPredictionObstructions.square_derivative
#print axioms GaugeRenormalizationPredictionObstructions.square_finite_difference
#print axioms GaugeRenormalizationPredictionObstructions.finite_difference_not_derivative
#print axioms GaugeRenormalizationPredictionObstructions.beta_coordinate_chain_rule
#print axioms GaugeRenormalizationPredictionObstructions.unnormalized_scalar_trace
#print axioms GaugeRenormalizationPredictionObstructions.scalar_trace_can_change_beta
#print axioms GaugeRenormalizationPredictionObstructions.printed_hopf_vertical_normalization
#print axioms GaugeRenormalizationPredictionObstructions.quoted_planck_time_ratio
#print axioms GaugeRenormalizationPredictionObstructions.orthogonality_after_operator_not_kernel
#print axioms GaugeRenormalizationPredictionObstructions.candidate_qgt_hermitian
#print axioms GaugeRenormalizationPredictionObstructions.candidate_qgt_quadratic
#print axioms GaugeRenormalizationPredictionObstructions.candidate_qgt_negative_witness
#print axioms GaugeRenormalizationPredictionObstructions.phase_table_rounding
#print axioms GaugeRenormalizationPredictionObstructions.steering_table_rounding
#print axioms GaugeRenormalizationPredictionObstructions.polarization_table_rounding
#print axioms GaugeRenormalizationPredictionObstructions.corrected_neutrino_comparison
#print axioms GaugeRenormalizationPredictionObstructions.quoted_electron_uncertainty_inflation
#print axioms GaugeRenormalizationPredictionObstructions.electron_literal_point_offset
#print axioms GaugeRenormalizationPredictionObstructions.electron_rounding_lower_offset
#print axioms GaugeRenormalizationPredictionObstructions.supplied_muon_comparisons

