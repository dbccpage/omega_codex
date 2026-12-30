import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndSmoothing.ConvolutionAtInfinity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionSmoothingProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.TwistsAndSmoothing GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def InvertibleBallAtOne (k : Type) [Field k] [NumberField k] (n : ℕ) (r : ℝ) : Set (GL (Fin n) (EE k)) := {y | ‖y.val - 1‖ ≤ r}

theorem kc {r : ℝ} (hr : r < 1) : IsCompact (InvertibleBallAtOne k n r) := by
  have e : InvertibleBallAtOne k n r = Units.val ⁻¹' Metric.closedBall 1 r := by ext y; simp [InvertibleBallAtOne, dist_eq_norm]
  rw [e]
  refine (Units.isOpenEmbedding_val.isInducing.isCompact_preimage_iff fun Y hY => ?_).2 (isCompact_closedBall _ _)
  have : ‖1 - Y‖ < 1 := by rw [norm_sub_rev]; exact lt_of_le_of_lt (by simpa [dist_eq_norm] using hY) hr
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one this
  exact ⟨u, by rw [hu]; abel⟩

section alg
variable {R : Type} [Ring R] {X : R}
theorem m1 (hX : X * X = 0) (j : ℕ) : (1 + j • X) * (1 - j • X) = 1 := by
  have h : (j • X) * (j • X) = 0 := by rw [smul_mul_assoc, mul_smul_comm, hX]; simp
  generalize j • X = Z at h
  have : (1 + Z) * (1 - Z) = 1 - Z * Z := by noncomm_ring
  rw [this, h, sub_zero]
theorem pw0 (hX : X * X = 0) (j : ℕ) : (1 + X) ^ j = 1 + j • X := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih]
    simp only [mul_add, add_mul, smul_mul_assoc, hX, succ_nsmul, one_mul, mul_one, smul_zero]
    abel
theorem pw (c y : Rˣ) (hX : (c.val - 1) * (c.val - 1) = 0) (j : ℕ) :
    (((c ^ j)⁻¹ * y : Rˣ) : R) = (1 - j • (c.val - 1)) * y.val := by
  have : ((c ^ j : Rˣ) : R) = 1 + j • (c.val - 1) := by rw [← pw0 hX]; simp
  rw [Units.val_mul, Units.inv_eq_of_mul_eq_one_right (this ▸ m1 hX j)]
end alg

theorem far {R : Type} [NormedRing R] {X Y : R} (hX : X * X = 0) {N j : ℕ} (hj : j ≤ N) (hN : N * ‖X‖ ≤ 1 / (4 * (‖(1 : R)‖ + 1)))
    (hY : 1 / 2 < ‖Y - 1‖) : 1 / 4 < ‖(1 - j • X) * Y - 1‖ := by
  by_contra hc
  rw [not_lt] at hc
  set Z := (1 - j • X) * Y with hZ
  have e : Y = (1 + j • X) * Z := by rw [hZ, ← mul_assoc, m1 hX, one_mul]
  have e' : Y - 1 = (Z - 1) + (j • X) * Z := by rw [e]; noncomm_ring
  have a1 : ‖j • X‖ ≤ 1 / (4 * (‖(1 : R)‖ + 1)) := (norm_nsmul_le).trans (le_trans (by gcongr) hN)
  have a2 : ‖Z‖ ≤ ‖(1 : R)‖ + 1 := by
    have : Z = 1 + (Z - 1) := by abel
    rw [this]; exact (norm_add_le _ _).trans (by linarith)
  have a3 : ‖(j • X) * Z‖ ≤ 1 / 4 := by
    refine (norm_mul_le _ _).trans ((mul_le_mul a1 a2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_))
    have : ‖(1 : R)‖ + 1 ≠ 0 := by positivity
    field_simp
  have := norm_add_le (Z - 1) ((j • X) * Z)
  rw [← e'] at this
  linarith

def ep (k : Type) [Field k] [NumberField k] (n : ℕ) : ℝ := 1 / (4 * (‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + 1))
theorem neighbourhoodEpsilon_pos : 0 < ep k n := by unfold ep; positivity

end GeneralLinearForms.Proofs₂.ConvolutionSmoothingProof
