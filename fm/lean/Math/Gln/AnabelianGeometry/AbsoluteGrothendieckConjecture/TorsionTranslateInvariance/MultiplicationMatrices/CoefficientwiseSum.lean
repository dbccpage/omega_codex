import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.MultiplicationMatrices.MatrixInExponentialBasis

namespace AbsoluteGrothendieck.W72.Mult
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

theorem tendsto_zero_of_eventually_le₂ {u : ℕ → ℝ} (h0 : ∀ k, 0 ≤ u k) (H : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, u k ≤ ε) :
    Tendsto u atTop (𝓝 0) :=
  tendsto_order.2 ⟨fun _ ha => Eventually.of_forall fun k => ha.trans_le (h0 k),
    fun a ha => (H (a / 2) (half_pos ha)).mono fun _ hk => hk.trans_lt (half_lt_self ha)⟩

section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] {n : ℕ}
  {ι : Type*} {r : ℝ}

def coeffwiseMatrixSum (c : ι → CC) (X : ι → Matrix (Fin n) (Fin n) (PowerSeries CC)) :
    Matrix (Fin n) (Fin n) (PowerSeries CC) :=
  Matrix.of fun a b => PowerSeries.mk fun k => ∑' I, c I * PowerSeries.coeff k (X I a b)

theorem coeff_coeffwiseMatrixSum (c : ι → CC) (X : ι → Matrix (Fin n) (Fin n) (PowerSeries CC)) (a b : Fin n) (k : ℕ) :
    PowerSeries.coeff k (coeffwiseMatrixSum c X a b) = ∑' I, c I * PowerSeries.coeff k (X I a b) := by
  simp [coeffwiseMatrixSum]

theorem norm_coeff_le_div_pow (hr : 0 < r) {B : ℝ} {g : PowerSeries CC} (h : Bd r B g) (k : ℕ) :
    ‖PowerSeries.coeff k g‖ ≤ B / r ^ k :=
  (le_div_iff₀ (pow_pos hr k)).2 (h k)

variable (c : ι → CC) (X : ι → Matrix (Fin n) (Fin n) (PowerSeries CC)) (B : ι → ℝ)

theorem summable_mul_coeff_of_matrixBound (hr : 0 < r) (hX : ∀ I, MatrixGaussNormLe r (B I) (X I))
    (hT : Tendsto (fun I => ‖c I‖ * B I) cofinite (𝓝 0)) (a b : Fin n) (k : ℕ) :
    Summable fun I => c I * PowerSeries.coeff k (X I a b) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun I => ?_) (by simpa using hT.div_const (r ^ k))
  rw [norm_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (norm_coeff_le_div_pow hr (hX I a b) k) (norm_nonneg _)

theorem matrixConvergesOn_coeffwiseMatrixSum (hr : 0 < r) (hX : ∀ I, MatrixGaussNormLe r (B I) (X I)) (hC : ∀ I, MatrixConvergesOn r (X I))
    (hT : Tendsto (fun I => ‖c I‖ * B I) cofinite (𝓝 0)) : MatrixConvergesOn r (coeffwiseMatrixSum c X) := by
  intro a b
  refine tendsto_zero_of_eventually_le₂ (fun k => by positivity) fun ε hε => ?_
  have hfin : {I | ¬ ‖c I‖ * B I ≤ ε}.Finite := by
    have := hT.eventually (Iic_mem_nhds hε)
    simpa [Filter.eventually_cofinite] using this
  have hev : ∀ᶠ k in atTop, ∀ I ∈ hfin.toFinset,
      ‖c I‖ * (‖PowerSeries.coeff k (X I a b)‖ * r ^ k) ≤ ε := by
    rw [Filter.eventually_all_finset]
    intro I _
    have := (hC I a b).const_mul ‖c I‖
    rw [mul_zero] at this
    exact this.eventually (Iic_mem_nhds hε)
  filter_upwards [hev] with k hk
  rw [coeff_coeffwiseMatrixSum, ← le_div_iff₀ (pow_pos hr k)]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun I => ?_
  rw [norm_mul, le_div_iff₀ (pow_pos hr k), mul_assoc]
  by_cases hI : I ∈ hfin.toFinset
  · exact hk I hI
  · have : ‖c I‖ * B I ≤ ε := by simpa using hI
    exact (mul_le_mul_of_nonneg_left (hX I a b k) (norm_nonneg _)).trans this

theorem matrixBound_coeffwiseMatrixSum_sub (hr : 0 < r) (X0 : ι → Matrix (Fin n) (Fin n) (PowerSeries CC)) (B0 D : ι → ℝ)
    (hX : ∀ I, MatrixGaussNormLe r (B I) (X I)) (hX0 : ∀ I, MatrixGaussNormLe r (B0 I) (X0 I))
    (hT : Tendsto (fun I => ‖c I‖ * B I) cofinite (𝓝 0)) (hT0 : Tendsto (fun I => ‖c I‖ * B0 I) cofinite (𝓝 0))
    (hD : ∀ I, MatrixGaussNormLe r (D I) (X I - X0 I)) {ε : ℝ} (hε : 0 ≤ ε) (hcD : ∀ I, ‖c I‖ * D I ≤ ε) :
    MatrixGaussNormLe r ε (coeffwiseMatrixSum c X - coeffwiseMatrixSum c X0) := fun a b k => by
  rw [Matrix.sub_apply, map_sub, coeff_coeffwiseMatrixSum, coeff_coeffwiseMatrixSum,
    ← (summable_mul_coeff_of_matrixBound c X B hr hX hT a b k).tsum_sub (summable_mul_coeff_of_matrixBound c X0 B0 hr hX0 hT0 a b k),
    ← le_div_iff₀ (pow_pos hr k)]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun I => ?_
  rw [← mul_sub, ← map_sub, ← Matrix.sub_apply, norm_mul, le_div_iff₀ (pow_pos hr k), mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hD I a b k) (norm_nonneg _)).trans (hcD I)

theorem constantCoeff_coeffwiseMatrixSum_eq (X0 : ι → Matrix (Fin n) (Fin n) (PowerSeries CC))
    (h : ∀ I, (X I).map PowerSeries.constantCoeff = (X0 I).map PowerSeries.constantCoeff) (a b : Fin n) :
    PowerSeries.constantCoeff (coeffwiseMatrixSum c X a b) = PowerSeries.constantCoeff (coeffwiseMatrixSum c X0 a b) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_coeffwiseMatrixSum, coeff_coeffwiseMatrixSum]
  refine tsum_congr fun I => ?_
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have := congrFun (congrFun (h I) a) b
  simp only [Matrix.map_apply] at this
  rw [this]
end

end
end AbsoluteGrothendieck.W72.Mult
