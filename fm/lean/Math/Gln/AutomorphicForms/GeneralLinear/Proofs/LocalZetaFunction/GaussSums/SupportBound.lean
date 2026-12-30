import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GaussSums.LeftEquivariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalGaussSumMatrix
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

variable {K : Type} [NormedField K] {n : ℕ}

def gg (u : K) (f : Fin n → K) (j : Fin n) : Matrix (Fin n) (Fin n) K := 1 + replicateCol Unit (fun a => (u - 1) * f a) * replicateRow Unit (Pi.single j (1 : K))

theorem gg_apply_eq_one_add_rank_one (u : K) (f : Fin n → K) (j a b : Fin n) : gg u f j a b = (1 : Matrix (Fin n) (Fin n) K) a b + (u - 1) * f a * (Pi.single j 1 : Fin n → K) b := by
  simp [gg, Matrix.mul_apply]

theorem det_gg_eq_of_apply_eq_one (u : K) (f : Fin n → K) (j : Fin n) (hf : f j = 1) : (gg u f j).det = u := by
  rw [gg, det_one_add_replicateCol_mul_replicateRow]
  simp [hf]

theorem rankOnePerturbation_mul_apply (u : K) (f : Fin n → K) (j : Fin n) (X : Matrix (Fin n) (Fin n) K) (a b : Fin n) : (gg u f j * X) a b = X a b + (u - 1) * f a * X j b := by
  rw [gg, add_mul, one_mul, Matrix.add_apply]
  simp [Matrix.mul_apply, Pi.single_apply]

theorem pr_gg_mul_eq_add_sum (u : K) (f : Fin n → K) (j : Fin n) (x y : Mx n K) :
    pr (of.symm (gg u f j * of x)) y = pr x y + (u - 1) * ∑ b, x j b * ∑ a, f a * y a b := by
  simp only [pr, of_symm_apply, rankOnePerturbation_mul_apply, of_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

theorem inM_gg_of_norm_le_one (hU : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (u : K) (hu : ‖u‖ = 1) (f : Fin n → K) (j : Fin n) (hfj : f j = 1) (hf : ∀ i, ‖f i‖ ≤ 1) : IsIntegralUnimodular (gg u f j) := by
  have hu1 : ‖u - 1‖ ≤ 1 := by
    have := hU u (-1)
    rwa [norm_neg, norm_one, hu, max_self, ← sub_eq_add_neg] at this
  refine ⟨fun a b => ?_, by rw [det_gg_eq_of_apply_eq_one u f j hfj]; exact hu⟩
  rw [gg_apply_eq_one_add_rank_one]
  refine (hU _ _).trans (max_le ?_ ?_)
  · by_cases h : a = b
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  · rw [norm_mul, norm_mul]
    refine mul_le_one₀ (mul_le_one₀ hu1 (norm_nonneg _) (hf a)) (norm_nonneg _) ?_
    by_cases h : b = j
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

theorem isLocallyConstant_and_hasCompactSupport_character [ProperSpace K] (hU : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (Ξ : K →* ℂ) {r : ℝ} (hr0 : 0 < r) (hr : r < 1) (hA : ∀ a : K, ‖a‖ = 1 → ‖a - 1‖ ≤ r → Ξ a = 1) :
    IsLocallyConstant (T Ξ : Mx n K → ℂ) ∧ HasCompactSupport (T Ξ : Mx n K → ℂ) := by
  constructor
  · refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    filter_upwards [Metric.ball_mem_nhds x hr0] with x' hx'
    have e : x' = x + (x' - x) := (add_sub_cancel x x').symm
    rw [e]
    exact T_add hU Ξ hr0.le hr hA x _ fun a b => ((norm_le_pi_norm ((x' - x) a) b).trans (norm_le_pi_norm (x' - x) a)).trans (mem_ball_iff_norm.1 hx').le
  · refine HasCompactSupport.intro (isCompact_closedBall 0 1) fun x hx => ?_
    unfold T
    rw [if_neg]
    intro h
    apply hx
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun b => h.1 a b

variable [MeasurableSpace K] (μ : Measure K)

theorem F_zero (hU : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (Ξ : K →* ℂ) (ψ : K → ℂ) (hadd : ∀ x y, ψ (x + y) = ψ x * ψ y) (ρ : ℝ) (hρ : 0 ≤ ρ) (hone : ∀ x, ‖x‖ ≤ ρ → ψ x = 1)
    (hIL : ∀ g : Matrix (Fin n) (Fin n) K, ‖g.det‖ = 1 → ∀ H : Mx n K → ℂ, ∫ x, H (of.symm (g * of x)) ∂muM μ n n = ∫ x, H x ∂muM μ n n)
    (u : K) (hu : ‖u‖ = 1) (hΞ : Ξ u ≠ 1) (f : Fin n → K) (j : Fin n) (hfj : f j = 1) (hf : ∀ i, ‖f i‖ ≤ 1) (y : Mx n K)
    (hfy : ∀ b, ‖(u - 1) * ∑ a, f a * y a b‖ ≤ ρ) : F μ Ξ ψ y = 0 := by
  have hg := inM_gg_of_norm_le_one hU u hu f j hfj hf
  have e := F_left μ hU Ξ ψ hIL hg y y (fun x hx => by
    rw [pr_gg_mul_eq_add_sum, hadd, hone ((u - 1) * ∑ b, x j b * ∑ a, f a * y a b) ?_, mul_one]
    rw [Finset.mul_sum]
    refine norm_sum_le_of_norm_add_le_max hU _ _ hρ fun b _ => ?_
    have e1 : (u - 1) * (x j b * ∑ a, f a * y a b) = x j b * ((u - 1) * ∑ a, f a * y a b) := by ring
    rw [e1, norm_mul]
    calc _ ≤ 1 * ρ := mul_le_mul (hx.1 j b) (hfy b) (norm_nonneg _) zero_le_one
      _ = ρ := one_mul _)
  rw [det_gg_eq_of_apply_eq_one u f j hfj] at e
  by_contra h
  have : (Ξ u)⁻¹ = 1 := mul_right_cancel₀ h (by rw [one_mul]; exact e.symm)
  exact hΞ (inv_eq_one.1 this)

theorem F_bd (hU : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (Ξ : K →* ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hA : ∀ a : K, ‖a‖ = 1 → ‖a - 1‖ ≤ r → Ξ a = 1)
    (ψ : K → ℂ) (hadd : ∀ x y, ψ (x + y) = ψ x * ψ y) (hIT : ∀ (m : Mx n K) (H : Mx n K → ℂ), ∫ x, H (x + m) ∂muM μ n n = ∫ x, H x ∂muM μ n n)
    (ρ : ℝ) (hnon : ∀ x, ρ < ‖x‖ → ∃ y, ‖y‖ ≤ 1 ∧ ψ (x * y) ≠ 1) (τ : K) (hτ : ‖τ‖ ≤ r) (y : Mx n K) (hF : F μ Ξ ψ y ≠ 0) (a b : Fin n) : ‖τ * y a b‖ ≤ ρ := by
  by_contra h
  push Not at h
  obtain ⟨y', hy', hψ⟩ := hnon _ h
  let m : Mx n K := fun a' b' => if a' = a ∧ b' = b then τ * y' else 0
  have hm : ∀ a' b', ‖m a' b'‖ ≤ r := fun a' b' => by
    simp only [m]
    split_ifs
    · rw [norm_mul]
      calc _ ≤ r * 1 := mul_le_mul hτ hy' (norm_nonneg _) hr0
        _ = r := mul_one _
    · simpa using hr0
  have hp : pr m y = τ * y a b * y' := by
    unfold pr
    rw [Finset.sum_eq_single a (fun a' _ h => Finset.sum_eq_zero fun b' _ => by simp [m, h]) (by simp),
      Finset.sum_eq_single b (fun b' _ h => by simp [m, h]) (by simp)]
    simp only [m, and_self, if_true]
    ring
  have e := F_add μ hU Ξ hr0 hr hA ψ hadd hIT m y hm
  rw [hp] at e
  have e2 : conj (ψ (τ * y a b * y')) = 1 := mul_right_cancel₀ hF (by rw [one_mul]; exact e.symm)
  apply hψ
  have := congrArg conj e2
  simpa using this

end GeneralLinearForms.Proofs₂.LocalGaussSumMatrix
