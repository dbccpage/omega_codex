import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.GlobalIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Heights.Adelic
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Heights.IdeleNorm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DiagonalHeightBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.IdeleLogNorm

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem inf_inv (x x' : EE k) (h : x * x' = 1) : ‖x'‖ ≤ (1 + ‖x‖) ^ Module.finrank ℚ k * mixedEmbedding.norm x' := by
  obtain ⟨w₀, -, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun w => mixedEmbedding.normAtPlace w x')
  have e1 : ‖x'‖ = mixedEmbedding.normAtPlace w₀ x' := by rw [mixedEmbedding.norm_eq_sup'_normAtPlace]; exact hw
  have e2 : mixedEmbedding.normAtPlace w₀ x * mixedEmbedding.normAtPlace w₀ x' = 1 := by rw [← map_mul, h, map_one]
  have e3 : mixedEmbedding.norm x * mixedEmbedding.norm x' = 1 := by rw [← map_mul, h, map_one]
  have n0 : ∀ w, 0 ≤ mixedEmbedding.normAtPlace w x := fun w => mixedEmbedding.normAtPlace_nonneg _ _
  have hX : ∀ w, mixedEmbedding.normAtPlace w x ≤ 1 + ‖x‖ := fun w => by
    rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
    have := Finset.le_sup' (fun w => mixedEmbedding.normAtPlace w x) (Finset.mem_univ w)
    linarith
  have X1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have e4 : mixedEmbedding.norm x ≤ mixedEmbedding.normAtPlace w₀ x * (1 + ‖x‖) ^ Module.finrank ℚ k := by
    rw [mixedEmbedding.norm_apply, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ w₀),
      ← Finset.mul_prod_erase _ (fun w : InfinitePlace k => (1 + ‖x‖) ^ w.mult) (Finset.mem_univ w₀), ← mul_assoc]
    refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (n0 w) _) fun w _ => pow_le_pow_left₀ (n0 w) (hX w) _)
      (Finset.prod_nonneg fun w _ => pow_nonneg (n0 w) _) (mul_nonneg (n0 _) (by positivity))
    obtain ⟨p, hp⟩ : ∃ p, w₀.mult = p + 1 := Nat.exists_eq_succ_of_ne_zero InfinitePlace.mult_pos.ne'
    rw [hp, pow_succ' (mixedEmbedding.normAtPlace w₀ x)]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (n0 _) (hX w₀) p).trans (pow_le_pow_right₀ X1 (Nat.le_succ p))) (n0 _)
  have n1 : 0 ≤ mixedEmbedding.normAtPlace w₀ x' := mixedEmbedding.normAtPlace_nonneg _ _
  have n2 : 0 ≤ mixedEmbedding.norm x' := mixedEmbedding.norm_nonneg _
  calc ‖x'‖ = mixedEmbedding.normAtPlace w₀ x' * (mixedEmbedding.norm x * mixedEmbedding.norm x') := by rw [e3, mul_one, e1]
    _ ≤ mixedEmbedding.normAtPlace w₀ x' * (mixedEmbedding.normAtPlace w₀ x * (1 + ‖x‖) ^ Module.finrank ℚ k * mixedEmbedding.norm x') :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e4 n2) n1
    _ = (1 + ‖x‖) ^ Module.finrank ℚ k * mixedEmbedding.norm x' := by
        linear_combination ((1 + ‖x‖) ^ Module.finrank ℚ k * mixedEmbedding.norm x') * e2

theorem exp_logIdeleNorm_eq_prod (hb : AdeleComponentProperties k) (a : (Ad k)ˣ) : Real.exp (ln a) = mixedEmbedding.norm (pinf a.val) * ∏ᶠ v : Pl k, ‖pv v a.val‖ := by
  unfold ln; exact Real.exp_log (mul_pos (nrm_pos a) (fp_pos hb a))

def sz (v : Pl k) (a : (Ad k)ˣ) : ℝ := max 1 (max ‖pv v a.val‖ ‖pv v (a⁻¹ : (Ad k)ˣ).val‖)

theorem sz_ae (hb : AdeleComponentProperties k) (a : (Ad k)ˣ) : ∀ᶠ v in cofinite, sz v a = 1 := by
  filter_upwards [unit_ae hb a] with v h
  have h2 := norm_mul_inv a v
  rw [h, one_mul] at h2
  simp [sz, h, h2]

theorem one_le_sz (v : Pl k) (a : (Ad k)ˣ) : 1 ≤ sz v a := le_max_left _ _

theorem le_M (M β : (Ad k)ˣ) (hM : IsIntegralAdele₂ (M.val * β.val)) (v : Pl k) : ‖pv v β.val‖ ≤ sz v M := by
  have h1 := norm_mul_inv M v
  have h2 : ‖pv v M.val‖ * ‖pv v β.val‖ ≤ 1 := by rw [← norm_mul, ← map_mul]; exact hM v
  have h3 : ‖pv v (M⁻¹ : (Ad k)ˣ).val‖ ≤ sz v M := (le_max_right _ _).trans (le_max_right _ _)
  refine le_trans ?_ h3
  calc ‖pv v β.val‖ = (‖pv v M.val‖ * ‖pv v β.val‖) * ‖pv v (M⁻¹ : (Ad k)ˣ).val‖ := by linear_combination (-‖pv v β.val‖) * h1
    _ ≤ 1 * ‖pv v (M⁻¹ : (Ad k)ˣ).val‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ = _ := one_mul _

theorem loc (M β : (Ad k)ˣ) (hM : IsIntegralAdele₂ (M.val * β.val)) (v : Pl k) : sz v β ≤ sz v M ^ 2 * ‖pv v (β⁻¹ : (Ad k)ˣ).val‖ := by
  have hb := le_M M β hM v
  have hs := one_le_sz v M
  have h1 := norm_mul_inv β v
  have b0 := norm_nonneg (pv v β.val)
  have b0' := norm_nonneg (pv v (β⁻¹ : (Ad k)ˣ).val)
  refine max_le ?_ (max_le ?_ (le_mul_of_one_le_left b0' (one_le_pow₀ hs)))
  · rw [← h1]
    exact mul_le_mul_of_nonneg_right (hb.trans (le_self_pow₀ hs two_ne_zero)) b0'
  · calc ‖pv v β.val‖ = ‖pv v β.val‖ ^ 2 * ‖pv v (β⁻¹ : (Ad k)ˣ).val‖ := by linear_combination (-‖pv v β.val‖) * h1
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b0 hb 2) b0'

theorem idele_size_le (hb : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (M β : (Ad k)ˣ) (hM : IsIntegralAdele₂ (M.val * β.val)) :
    ‖pinf (β⁻¹ : (Ad k)ˣ).val‖ ≤ (∏ᶠ v, sz v M) * (1 + ‖pinf β.val‖) ^ Module.finrank ℚ k * Real.exp (-ln β) ∧
    1 ≤ (∏ᶠ v, sz v M) * (1 + ‖pinf β.val‖) ^ Module.finrank ℚ k * Real.exp (-ln β) ∧
    ∏ᶠ v, sz v β ≤ (∏ᶠ v, sz v M ^ 2) * (1 + ‖pinf β.val‖) ^ Module.finrank ℚ k * Real.exp (-ln β) := by
  have f1 : (Function.mulSupport fun v => sz v M).Finite := Filter.eventually_cofinite.mp (sz_ae hb M)
  have f2 : (Function.mulSupport fun v => sz v M ^ 2).Finite := Filter.eventually_cofinite.mp ((sz_ae hb M).mono fun v h => by simp [h])
  have f3 : (Function.mulSupport fun v => sz v β).Finite := Filter.eventually_cofinite.mp (sz_ae hb β)
  have hE : Real.exp (-ln β) = mixedEmbedding.norm (pinf (β⁻¹ : (Ad k)ˣ).val) * ∏ᶠ v : Pl k, ‖pv v (β⁻¹ : (Ad k)ˣ).val‖ := by
    rw [← exp_logIdeleNorm_eq_prod hb, GeneralLinearForms.GodementJacquet.HeightBoundsDeterminant.ideleLogNorm_inv₂ hl]
  have hE2 := exp_logIdeleNorm_eq_prod hb β
  have hEE : Real.exp (ln β) * Real.exp (-ln β) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hN := nrm_mul_inv β
  obtain ⟨E, hEd⟩ : ∃ E, E = Real.exp (-ln β) := ⟨_, rfl⟩
  obtain ⟨N, hNd⟩ : ∃ N, N = mixedEmbedding.norm (pinf β.val) := ⟨_, rfl⟩
  obtain ⟨N', hNd'⟩ : ∃ N', N' = mixedEmbedding.norm (pinf (β⁻¹ : (Ad k)ˣ).val) := ⟨_, rfl⟩
  obtain ⟨F, hFd⟩ : ∃ F, F = ∏ᶠ v : Pl k, ‖pv v β.val‖ := ⟨_, rfl⟩
  obtain ⟨F', hFd'⟩ : ∃ F', F' = ∏ᶠ v : Pl k, ‖pv v (β⁻¹ : (Ad k)ˣ).val‖ := ⟨_, rfl⟩
  obtain ⟨X, hXd⟩ : ∃ X, X = (1 + ‖pinf β.val‖) ^ Module.finrank ℚ k := ⟨_, rfl⟩
  have hNX : N ≤ X := by
    rw [hNd, hXd]
    exact (nrm_le _).trans (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _)
  have hFA : F ≤ ∏ᶠ v, sz v M := by
    have := GeneralLinearForms.GodementJacquet.AdelicHeight.fp_le (fin_supp hb β) f1 (h := fun _ => 1) (by simp) (fun v => norm_nonneg _) fun v => by
      rw [mul_one]; exact le_M M β hM v
    rwa [finprod_one, mul_one, ← hFd] at this
  have hS : ∏ᶠ v, sz v β ≤ (∏ᶠ v, sz v M ^ 2) * F' := by
    rw [hFd']
    exact GeneralLinearForms.GodementJacquet.AdelicHeight.fp_le f3 f2 (fin_supp hb β⁻¹) (fun v => zero_le_one.trans (one_le_sz v β)) (loc M β hM)
  have hI := inf_inv (pinf β.val) (pinf (β⁻¹ : (Ad k)ˣ).val) (by rw [← map_mul, Units.mul_inv, map_one])
  have N0 : 0 < N := by rw [hNd]; exact nrm_pos β
  have N0' : 0 < N' := by rw [hNd']; exact nrm_pos β⁻¹
  have F0 : 0 < F := by rw [hFd]; exact fp_pos hb β
  have F0' : 0 < F' := by rw [hFd']; exact fp_pos hb β⁻¹
  have A2 : 0 ≤ ∏ᶠ v, sz v M ^ 2 := finprod_nonneg fun v => by positivity
  have A1 : 0 ≤ ∏ᶠ v, sz v M := F0.le.trans hFA
  rw [← hEd, ← hXd]
  rw [← hEd, ← hNd', ← hFd'] at hE
  rw [← hNd, ← hFd] at hE2
  rw [← hEd, hE2] at hEE
  rw [← hNd, ← hNd'] at hN
  rw [← hXd, ← hNd'] at hI
  have E0 : 0 < E := by rw [hE]; positivity
  have X0 : 0 < X := N0.trans_le hNX
  have hFF : F * F' = 1 := by
    have : (N * N') * (F * F') = 1 := by rw [← hEE, hE]; ring
    rwa [hN, one_mul] at this
  have hN'E : N' = E * F := by rw [hE]; linear_combination (-N') * hFF
  have hF'E : F' = N * E := by rw [hE]; linear_combination (-F') * hN
  refine ⟨?_, ?_, ?_⟩
  · calc _ ≤ X * N' := hI
      _ = F * X * E := by rw [hN'E]; ring
      _ ≤ _ := by gcongr
  · calc (1 : ℝ) = F * N * E := by rw [← hEE]; ring
      _ ≤ _ := by gcongr
  · calc _ ≤ (∏ᶠ v, sz v M ^ 2) * F' := hS
      _ = (∏ᶠ v, sz v M ^ 2) * N * E := by rw [hF'E]; ring
      _ ≤ _ := by gcongr

end GeneralLinearForms.Proofs₂.DiagonalHeightBound
