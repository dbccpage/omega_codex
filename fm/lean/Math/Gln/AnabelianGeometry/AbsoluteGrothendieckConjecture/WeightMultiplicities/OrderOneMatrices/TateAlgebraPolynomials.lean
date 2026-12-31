import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.InterpolatingSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Interpolation.GaussNormTrace

namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.OrderOneMatrices
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorFreeProP.BB AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces Polynomial Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem gaussNorm_matrix_pow_le {d e : ℕ} {r : ℝ} (hr : 0 < r)
    (T : Matrix (Fin e) (Fin e) (MvPowerSeries (Fin d) ℂ_[p])) {B : ℝ} (hB : 1 ≤ B)
    (hT : ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] d r ∧ polyradiusGaussNorm (fun _ => r) (T i j) ≤ B)
    (m : ℕ) (i j : Fin e) :
    (T ^ m) i j ∈ tateAlgebraEqualRadius ℂ_[p] d r ∧ polyradiusGaussNorm (fun _ => r) ((T ^ m) i j) ≤ B ^ m := by
  cases m with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply]
    split_ifs
    · refine ⟨(tateAlgebraEqualRadius ℂ_[p] d r).one_mem, ?_⟩
      have := gaussNorm_equalRadius_C (p := p) (g := d) (r := r) 1
      rw [map_one, norm_one] at this
      exact this.le
    · refine ⟨(tateAlgebraEqualRadius ℂ_[p] d r).zero_mem, ?_⟩
      have := gaussNorm_equalRadius_C (p := p) (g := d) (r := r) 0
      rw [map_zero, norm_zero] at this
      rw [this]
      exact zero_le_one
  | succ m => exact gauss_pow_entry p hr T (by linarith) hT m i j

theorem gaussNorm_matrix_aeval_le {d e : ℕ} {r : ℝ} (hr : 0 < r)
    (T : Matrix (Fin e) (Fin e) (MvPowerSeries (Fin d) ℂ_[p])) {B : ℝ} (hB : 1 ≤ B)
    (hT : ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] d r ∧ polyradiusGaussNorm (fun _ => r) (T i j) ≤ B)
    (f : ℤ[X]) (i j : Fin e) :
    (aeval T f) i j ∈ tateAlgebraEqualRadius ℂ_[p] d r ∧
      polyradiusGaussNorm (fun _ => r) ((aeval T f) i j) ≤ B ^ f.natDegree := by
  have hB0 : (0 : ℝ) ≤ B := by linarith
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  refine sum_mem_and_polyradiusGaussNorm_sum_le p hr _ _ (pow_nonneg hB0 _) fun k hk => ?_
  rw [Matrix.smul_apply]
  have h := gaussNorm_matrix_pow_le p hr T hB hT k i j
  exact gauss_zsmul p hr _ (pow_nonneg hB0 _)
    ⟨h.1, h.2.trans (pow_le_pow_right₀ hB (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))⟩ _

theorem mapMatrix_aeval_intPolynomial {R S : Type*} [CommRing R] [CommRing S] {e : ℕ}
    [Algebra ℤ (Matrix (Fin e) (Fin e) R)] [Algebra ℤ (Matrix (Fin e) (Fin e) S)] (φ : R →+* S)
    (A : Matrix (Fin e) (Fin e) R) (f : ℤ[X]) :
    φ.mapMatrix (aeval A f) = aeval (φ.mapMatrix A) f := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, eq_intCast, eq_intCast, map_mul, map_intCast, map_pow]

theorem map_evalCpPowerSeries_aeval {d e : ℕ} {r : ℝ} {z : Fin d → ℂ_[p]} (hz : ∀ k, ‖z k‖ ≤ r)
    (T : Matrix (Fin e) (Fin e) (MvPowerSeries (Fin d) ℂ_[p]))
    (hT : ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] d r) (f : ℤ[X]) :
    (aeval T f).map (evalCpPowerSeries p z) = aeval (T.map (evalCpPowerSeries p z)) f := by
  set S := tateAlgebraEqualRadius ℂ_[p] d r
  let T' : Matrix (Fin e) (Fin e) S := fun a b => ⟨T a b, hT a b⟩
  let E := tateAlgebraEvalHom p hz
  have h1 : T = S.subtype.mapMatrix T' := by ext a b; rfl
  have h2 : T.map (evalCpPowerSeries p z) = E.mapMatrix T' := by ext a b; rfl
  have e1 := mapMatrix_aeval_intPolynomial E T' f
  have e2 : aeval T f = S.subtype.mapMatrix (aeval T' f) := by
    rw [mapMatrix_aeval_intPolynomial S.subtype T' f, ← h1]
  rw [e2, h2, ← e1]
  ext a b
  rfl

theorem vecMul_aeval_of_vecMul_eq_zero {K : Type*} [CommRing K] {e : ℕ}
    [Algebra ℤ (Matrix (Fin e) (Fin e) K)] (z : Fin e → K)
    (T : Matrix (Fin e) (Fin e) K) (h : z ᵥ* T = 0) (f : ℤ[X]) :
    z ᵥ* aeval T f = ((f.eval 0 : ℤ) : K) • z := by
  conv_lhs => rw [← Polynomial.divX_mul_X_add f, mul_comm]
  rw [map_add, map_mul, aeval_X, aeval_C, Matrix.vecMul_add, ← Matrix.vecMul_vecMul, h,
    Matrix.zero_vecMul, zero_add, ← Polynomial.coeff_zero_eq_eval_zero, eq_intCast,
    ← Matrix.diagonal_intCast]
  ext j
  simp [Matrix.vecMul_diagonal, mul_comm]

end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups.OrderOneMatrices
