import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleLogNorm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem norm_mul_inv (a : (Ad k)ˣ) (v : Pl k) : ‖pv v a.val‖ * ‖pv v (a⁻¹ : (Ad k)ˣ).val‖ = 1 := by
  rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]

theorem norm_localPart_idele_pos (a : (Ad k)ˣ) (v : Pl k) : 0 < ‖pv v a.val‖ := by
  have h := norm_mul_inv a v
  rcases (norm_nonneg (pv v a.val)).lt_or_eq with h1 | h1
  · exact h1
  · rw [← h1, zero_mul] at h; exact absurd h zero_ne_one

theorem norm_pv_eq_one_of_le_one_of_inv_le_one (a : (Ad k)ˣ) (v : Pl k) (h1 : ‖pv v a.val‖ ≤ 1) (h2 : ‖pv v (a⁻¹ : (Ad k)ˣ).val‖ ≤ 1) :
    ‖pv v a.val‖ = 1 := by
  have h := norm_mul_inv a v
  have := norm_nonneg (pv v a.val)
  have := norm_nonneg (pv v (a⁻¹ : (Ad k)ˣ).val)
  refine le_antisymm h1 ?_
  nlinarith

theorem unit_ae (hb : AdeleComponentProperties k) (a : (Ad k)ˣ) : ∀ᶠ v in cofinite, ‖pv v a.val‖ = 1 := by
  filter_upwards [hb.ae a.val, hb.ae (a⁻¹ : (Ad k)ˣ).val] with v h1 h2
  exact norm_pv_eq_one_of_le_one_of_inv_le_one a v h1 h2

theorem fin_supp (hb : AdeleComponentProperties k) (a : (Ad k)ˣ) : Function.HasFiniteMulSupport fun v : Pl k => ‖pv v a.val‖ :=
  Filter.eventually_cofinite.mp (unit_ae hb a)

theorem nrm_mul_inv (a : (Ad k)ˣ) :
    mixedEmbedding.norm (pinf a.val) * mixedEmbedding.norm (pinf (a⁻¹ : (Ad k)ˣ).val) = 1 := by
  rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]

theorem nrm_pos (a : (Ad k)ˣ) : 0 < mixedEmbedding.norm (pinf a.val) := by
  have h := nrm_mul_inv a
  rcases (mixedEmbedding.norm_nonneg (pinf a.val)).lt_or_eq with h1 | h1
  · exact h1
  · rw [← h1, zero_mul] at h; exact absurd h zero_ne_one

theorem fp_pos (hb : AdeleComponentProperties k) (a : (Ad k)ˣ) : 0 < ∏ᶠ v : Pl k, ‖pv v a.val‖ := by
  rw [finprod_eq_prod _ (fin_supp hb a)]
  exact Finset.prod_pos fun v _ => norm_localPart_idele_pos a v

theorem fp_le (hb : AdeleComponentProperties k) (a : (Ad k)ˣ) (h : IsIntegralAdele₂ a.val) : ∏ᶠ v : Pl k, ‖pv v a.val‖ ≤ 1 := by
  rw [finprod_eq_prod _ (fin_supp hb a)]
  exact Finset.prod_le_one₀ (fun v _ => norm_nonneg _) fun v _ => h v

theorem ideleLogNorm_mul (hb : AdeleComponentProperties k) (a b : (Ad k)ˣ) : ln (a * b) = ln a + ln b := by
  unfold ln
  have e1 : ∏ᶠ v : Pl k, ‖pv v (a * b).val‖ = (∏ᶠ v : Pl k, ‖pv v a.val‖) * ∏ᶠ v : Pl k, ‖pv v b.val‖ := by
    rw [← finprod_mul_distrib (fin_supp hb a) (fin_supp hb b)]
    exact finprod_congr fun v => by rw [Units.val_mul, map_mul, norm_mul]
  rw [e1, Units.val_mul, map_mul, map_mul, ← Real.log_mul (mul_pos (nrm_pos a) (fp_pos hb a)).ne' (mul_pos (nrm_pos b) (fp_pos hb b)).ne']
  ring_nf

theorem nrm_le (x : EE k) : mixedEmbedding.norm x ≤ ‖x‖ ^ Module.finrank ℚ k := by
  rw [mixedEmbedding.norm_apply, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (mixedEmbedding.normAtPlace_nonneg _ _) _) fun w _ => ?_
  refine pow_le_pow_left₀ (mixedEmbedding.normAtPlace_nonneg _ _) ?_ _
  rw [mixedEmbedding.norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun w => mixedEmbedding.normAtPlace w x) (Finset.mem_univ w)

theorem logNorm_le_finrank_mul_log_of_mem_box (hb : AdeleComponentProperties k) (a : (Ad k)ˣ) (C : ℝ) (h : a.val ∈ box C) :
    ln a ≤ Module.finrank ℚ k * Real.log C := by
  obtain ⟨h1, h2⟩ := h
  have n0 := nrm_pos a
  have p0 := fp_pos hb a
  have p1 := fp_le hb a h2
  have hN := nrm_le (pinf a.val)
  have hx : 0 < ‖pinf a.val‖ := by
    rcases (norm_nonneg (pinf a.val)).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_pow Module.finrank_pos.ne'] at hN; linarith
  unfold ln
  calc Real.log (mixedEmbedding.norm (pinf a.val) * ∏ᶠ v, ‖pv v a.val‖)
      ≤ Real.log (‖pinf a.val‖ ^ Module.finrank ℚ k) := by
        apply Real.log_le_log (by positivity)
        calc _ ≤ mixedEmbedding.norm (pinf a.val) * 1 := by gcongr
          _ ≤ _ := by rw [mul_one]; exact hN
    _ = Module.finrank ℚ k * Real.log ‖pinf a.val‖ := by rw [Real.log_pow]
    _ ≤ Module.finrank ℚ k * Real.log C := by gcongr

theorem ideleLogNorm_eq_sum_log_norm (a : (Ad k)ˣ) (S : Finset (Pl k)) (h1 : pinf a.val = 1) (h2 : ∀ v ∉ S, ‖pv v a.val‖ = 1) :
    ln a = ∑ v ∈ S, Real.log ‖pv v a.val‖ := by
  unfold ln
  rw [h1, map_one, one_mul, finprod_eq_prod_of_mulSupport_subset _ (s := S) ?_]
  · exact Real.log_prod fun v _ => (norm_localPart_idele_pos a v).ne'
  · intro v hv; by_contra hS; exact hv (h2 v hS)

end GeneralLinearForms.Proofs₂.IdeleLogNorm
