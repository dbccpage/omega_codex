import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.WildCovers.ImplicitFunction.DominantLinearTerm

open Filter Topology

namespace PadicSections
namespace Y

open PadicSections.B

variable {q : ℕ} [Fact q.Prime]

variable {h : ℕ}

theorem tendsto_norm_coord_mul_pow_zero {ρ : ℝ} (hρ : 0 ≤ ρ) {a : ℕ → (Fin h → ℂ_[q])}
    (ha : Tendsto (fun n => ‖a n‖ * ρ ^ n) atTop (𝓝 0)) (j : Fin h) :
    Tendsto (fun n => ‖a n j‖ * ρ ^ n) atTop (𝓝 0) :=
  squeeze_zero (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hρ _))
    (fun n => mul_le_mul_of_nonneg_right (norm_le_pi_norm (a n) j) (pow_nonneg hρ _)) ha

theorem vectorSeries_eval_apply {ρ : ℝ} {a : ℕ → (Fin h → ℂ_[q])}
    (ha : Tendsto (fun n => ‖a n‖ * ρ ^ n) atTop (𝓝 0)) {t : ℂ_[q]} (ht : ‖t‖ ≤ ρ)
    (j : Fin h) : L6_ev a t j = ∑' n, a n j * t ^ n := by
  have hs : Summable (fun n => t ^ n • a n) := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [Nat.cofinite_eq_atTop]
    refine squeeze_zero_norm (fun n => ?_) ha
    rw [norm_smul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht n) (norm_nonneg _)
  unfold L6_ev
  rw [Pi.tsum_apply hs]
  refine tsum_congr fun n => ?_
  simp [smul_eq_mul, mul_comm]

theorem vectorSeries_deriv_apply (a : ℕ → (Fin h → ℂ_[q])) (n : ℕ) (j : Fin h) :
    VectorSeriesDerivative a n j = ((n + 1 : ℕ) : ℂ_[q]) * a (n + 1) j := by
  simp [VectorSeriesDerivative]

theorem der_tend {ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → (Fin h → ℂ_[q])}
    (ha : Tendsto (fun n => ‖a n‖ * ρ ^ n) atTop (𝓝 0)) :
    Tendsto (fun n => ‖VectorSeriesDerivative a n‖ * ρ ^ n) atTop (𝓝 0) := by
  have h2 : Tendsto (fun k => ‖a (k + 1)‖ * ρ ^ (k + 1) / ρ) atTop (𝓝 0) := by
    simpa using (ha.comp (tendsto_add_atTop_nat 1)).div_const ρ
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h2
  rw [le_div_iff₀ hρ, mul_assoc, ← pow_succ]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ.le _)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  rw [vectorSeries_deriv_apply, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one ℂ_[q] (n + 1))).trans (norm_le_pi_norm _ j)

noncomputable def ReexpandedVectorCoeff (a : ℕ → (Fin h → ℂ_[q])) (t0 : ℂ_[q]) (k : ℕ) : Fin h → ℂ_[q] :=
  fun j => ReexpandedCoeff (fun n => a n j) t0 k

theorem hasSum_dotProduct_reexpandedVectorCoeff {ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → (Fin h → ℂ_[q])}
    (ha : Tendsto (fun n => ‖a n‖ * ρ ^ n) atTop (𝓝 0)) {t0 t : ℂ_[q]} (ht0 : ‖t0‖ ≤ ρ)
    (ht : ‖t‖ ≤ ρ) (om : Fin h → ℂ_[q]) :
    HasSum (fun k => om ⬝ᵥ ReexpandedVectorCoeff a t0 k * (t - t0) ^ k) (om ⬝ᵥ L6_ev a t) := by
  have hs : ‖t - t0‖ ≤ ρ := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ht (by rwa [norm_neg]))
  have hj : ∀ j ∈ (Finset.univ : Finset (Fin h)),
      HasSum (fun k => om j * (ReexpandedVectorCoeff a t0 k j * (t - t0) ^ k)) (om j * L6_ev a t j) := by
    intro j _
    have := hasSum_reexpandedCoeff hρ (tendsto_norm_coord_mul_pow_zero hρ.le ha j) ht0 hs
    rw [add_sub_cancel, ← vectorSeries_eval_apply ha ht] at this
    exact this.mul_left (om j)
  have := hasSum_sum hj
  simp only [dotProduct]
  refine this.congr_fun fun k => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring


theorem norm_dotProduct_le_padicComplex (om x : Fin h → ℂ_[q]) : ‖om ⬝ᵥ x‖ ≤ ‖om‖ * ‖x‖ := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [norm_mul]
  exact mul_le_mul (norm_le_pi_norm om j) (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _)

theorem norm_dotProduct_sub_dotProduct_le {ε : ℝ} (hε : 0 ≤ ε) {om e : Fin h → ℂ_[q]}
    (hom : ∀ j, ‖om j - e j‖ ≤ ε) (x : Fin h → ℂ_[q]) : ‖om ⬝ᵥ x - e ⬝ᵥ x‖ ≤ ε * ‖x‖ := by
  rw [← sub_dotProduct]
  refine (norm_dotProduct_le_padicComplex _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (pi_norm_le_iff_of_nonneg hε).2 fun j => by simpa using hom j

theorem hasSum_der {ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → (Fin h → ℂ_[q])}
    (ha : Tendsto (fun n => ‖a n‖ * ρ ^ n) atTop (𝓝 0)) {t0 t : ℂ_[q]} (ht0 : ‖t0‖ ≤ ρ)
    (ht : ‖t‖ ≤ ρ) (om : Fin h → ℂ_[q]) :
    HasSum (fun k => ((k + 1 : ℕ) : ℂ_[q]) * (om ⬝ᵥ ReexpandedVectorCoeff a t0 (k + 1)) * (t - t0) ^ k)
      (om ⬝ᵥ L6_ev (VectorSeriesDerivative a) t) := by
  refine (hasSum_dotProduct_reexpandedVectorCoeff hρ (der_tend hρ ha) ht0 ht om).congr_fun fun k => ?_
  congr 1
  have e : ∀ j, ReexpandedVectorCoeff (VectorSeriesDerivative a) t0 k j =
      ((k + 1 : ℕ) : ℂ_[q]) * ReexpandedVectorCoeff a t0 (k + 1) j := by
    intro j
    simp only [ReexpandedVectorCoeff]
    rw [← reexpandedCoeff_der hρ ht0 (tendsto_norm_coord_mul_pow_zero hρ.le ha j) k,
      show (fun n => VectorSeriesDerivative a n j) = fun n => ((n + 1 : ℕ) : ℂ_[q]) * a (n + 1) j from
        funext fun n => vectorSeries_deriv_apply a n j]
  simp only [dotProduct, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem reexpandedVectorCoeff_le {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C) {a : ℕ → (Fin h → ℂ_[q])}
    (haC : ∀ n, ‖a n‖ * ρ ^ n ≤ C) {t0 : ℂ_[q]} (ht0 : ‖t0‖ ≤ ρ) (k : ℕ) :
    ‖ReexpandedVectorCoeff a t0 k‖ * ρ ^ k ≤ C := by
  have hk : 0 < ρ ^ k := pow_pos hρ k
  rw [← le_div_iff₀ hk]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg hC hk.le)).2 fun j => ?_
  rw [le_div_iff₀ hk]
  exact reexpandedCoeff_le hρ ht0 hC k fun n _ =>
    (mul_le_mul_of_nonneg_right (norm_le_pi_norm (a n) j) (pow_nonneg hρ.le _)).trans (haC n)

theorem reexpandedVectorCoeff_tend {ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → (Fin h → ℂ_[q])}
    (ha : Tendsto (fun n => ‖a n‖ * ρ ^ n) atTop (𝓝 0)) {t0 : ℂ_[q]} (ht0 : ‖t0‖ ≤ ρ) :
    Tendsto (fun k => ‖ReexpandedVectorCoeff a t0 k‖ * ρ ^ k) atTop (𝓝 0) := by
  have hj : ∀ j ∈ (Finset.univ : Finset (Fin h)),
      Tendsto (fun k => ‖ReexpandedVectorCoeff a t0 k j‖ * ρ ^ k) atTop (𝓝 0) :=
    fun j _ => reexpandedCoeff_tend hρ ht0 (tendsto_norm_coord_mul_pow_zero hρ.le ha j)
  have := tendsto_finsetSum _ hj
  rw [Finset.sum_const_zero] at this
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) this
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ.le _)
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _)).2 fun j =>
    Finset.single_le_sum (f := fun j => ‖ReexpandedVectorCoeff a t0 k j‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ j)

theorem tendsto_norm_dotProduct_reexpandedVectorCoeff {ρ : ℝ} (hρ : 0 < ρ) {a : ℕ → (Fin h → ℂ_[q])}
    (ha : Tendsto (fun n => ‖a n‖ * ρ ^ n) atTop (𝓝 0)) {t0 : ℂ_[q]} (ht0 : ‖t0‖ ≤ ρ)
    (om : Fin h → ℂ_[q]) :
    Tendsto (fun k => ‖om ⬝ᵥ ReexpandedVectorCoeff a t0 k‖ * ρ ^ k) atTop (𝓝 0) := by
  have := (reexpandedVectorCoeff_tend hρ ha ht0).const_mul ‖om‖
  rw [mul_zero] at this
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) this
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_dotProduct_le_padicComplex _ _) (pow_nonneg hρ.le _)

end Y
end PadicSections
