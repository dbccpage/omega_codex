import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigenvaluePerturbation.GaussNorm

namespace AbsoluteGrothendieck.W72.Core
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

open Matrix
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {ι : Type} [Fintype ι]
  {r c μ : ℝ} (l0 l1 : ι → CC) (E G : Matrix ι ι (PowerSeries CC)) (y : CC)

def perturbedDiffOperator (v : ι → PowerSeries CC) : ι → PowerSeries CC := fun i =>
  PowerSeries.derivative (R := CC) (v i) + PowerSeries.C (l0 i - y) * v i + (E *ᵥ v) i

def copN (f : ι → PowerSeries CC) : ι → PowerSeries CC := fun j =>
  PowerSeries.derivative (R := CC) (f j) + PowerSeries.C (l1 j - y) * f j

variable {l0 l1 E G y}

theorem cop_inter (hO : ∀ i j, PowerSeries.derivative (R := CC) (G i j) + PowerSeries.C (l0 i) * G i j + (E * G) i j =
      G i j * PowerSeries.C (l1 j)) (f : ι → PowerSeries CC) :
    perturbedDiffOperator l0 E y (G *ᵥ f) = G *ᵥ copN l1 y f := by
  funext i
  simp only [perturbedDiffOperator, copN]
  rw [Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [copN, map_sub]
  linear_combination (f j) * hO i j

theorem cop_iter (hO : ∀ i j, PowerSeries.derivative (R := CC) (G i j) + PowerSeries.C (l0 i) * G i j + (E * G) i j =
      G i j * PowerSeries.C (l1 j)) (f : ι → PowerSeries CC) (m : ℕ) :
    (perturbedDiffOperator l0 E y)^[m] (G *ᵥ f) = G *ᵥ (copN l1 y)^[m] f := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, cop_inter hO]

theorem cop_N_bd (hr : 0 < r) (hrμ : r⁻¹ ≤ μ) (hc : 0 ≤ c) {f : ι → PowerSeries CC}
    (hs : ∀ j, ¬ ‖l1 j - y‖ ≤ μ → f j = 0) (hf : ∀ j, Bd r c (f j)) :
    (∀ j, ¬ ‖l1 j - y‖ ≤ μ → copN l1 y f j = 0) ∧ ∀ j, Bd r (μ * c) (copN l1 y f j) := by
  have hμ : 0 ≤ μ := (inv_pos.mpr hr).le.trans hrμ
  refine ⟨fun j hj => by simp [copN, hs j hj], fun j => ?_⟩
  by_cases hj : ‖l1 j - y‖ ≤ μ
  · refine bd_add hr.le (bd_mono (bd_deriv hr (hf j)) ?_) (bd_mono (bd_mul hr.le (bd_C _) (hf j)) ?_)
    · rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right hrμ hc
    · exact mul_le_mul_of_nonneg_right hj hc
  · simp only [copN, hs j hj, map_zero, mul_zero, add_zero]
    exact bd_zero (mul_nonneg hμ hc)

theorem cop_N_iter (hr : 0 < r) (hrμ : r⁻¹ ≤ μ) (hc : 0 ≤ c) {f : ι → PowerSeries CC}
    (hs : ∀ j, ¬ ‖l1 j - y‖ ≤ μ → f j = 0) (hf : ∀ j, Bd r c (f j)) (m : ℕ) :
    (∀ j, ¬ ‖l1 j - y‖ ≤ μ → (copN l1 y)^[m] f j = 0) ∧ ∀ j, Bd r (μ ^ m * c) ((copN l1 y)^[m] f j) := by
  have hμ : 0 ≤ μ := (inv_pos.mpr hr).le.trans hrμ
  induction m with
  | zero => exact ⟨fun j hj => by simpa using hs j hj, fun j => by simpa using hf j⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := cop_N_bd hr hrμ (by positivity) ih.1 ih.2
    refine ⟨h1, fun j => ?_⟩
    have := h2 j; rwa [← mul_assoc, ← pow_succ'] at this

theorem cop_mulVec_bd (hr : 0 ≤ r) {a : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hG : ∀ i j, Bd r a (G i j))
    {f : ι → PowerSeries CC} (hf : ∀ j, Bd r c (f j)) (i : ι) : Bd r (a * c) ((G *ᵥ f) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact bd_sum hr (mul_nonneg ha hc) _ _ fun j _ => bd_mul hr (hG i j) (hf j)

theorem cop_mulVec_B (hr : 0 ≤ r) (hG : ∀ i j, isBoundedOnClosedDisc r (G i j)) {f : ι → PowerSeries CC}
    (hf : ∀ j, isBoundedOnClosedDisc r (f j)) (i : ι) : isBoundedOnClosedDisc r ((G *ᵥ f) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact isBoundedOnClosedDisc_sum hr _ _ fun j _ => isBoundedOnClosedDisc_mul hr (hG i j) (hf j)

theorem cop_L_B (hr : 0 < r) (hE : ∀ i j, isBoundedOnClosedDisc r (E i j)) {v : ι → PowerSeries CC}
    (hv : ∀ i, isBoundedOnClosedDisc r (v i)) (i : ι) : isBoundedOnClosedDisc r (perturbedDiffOperator l0 E y v i) :=
  isBoundedOnClosedDisc_add hr.le (isBoundedOnClosedDisc_add hr.le (isBoundedOnClosedDisc_deriv hr (hv i)) (isBoundedOnClosedDisc_mul hr.le (isBoundedOnClosedDisc_C _) (hv i)))
    (cop_mulVec_B hr.le hE hv i)

theorem cop_unif (hr : 0 ≤ r) (h : ∀ i j, isBoundedOnClosedDisc r (G i j)) : ∃ a : ℝ, 0 ≤ a ∧ ∀ i j, Bd r a (G i j) :=
  ⟨vecGaussNorm r (fun ij : ι × ι => G ij.1 ij.2), vecGaussNorm_nonneg hr,
    fun i j => vecGaussNorm_bd (v := fun ij : ι × ι => G ij.1 ij.2) (fun ij => h ij.1 ij.2) (i, j)⟩

end
end AbsoluteGrothendieck.W72.Core
