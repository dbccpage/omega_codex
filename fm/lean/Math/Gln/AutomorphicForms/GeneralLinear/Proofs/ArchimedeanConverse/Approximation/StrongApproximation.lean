import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Approximation.ChineseRemainder

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.StrongApproximation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.DeepLevelChineseRemainder (deep nat_le)

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_sa → ExistsSmallIntegralOffPlace → StrongApproximationOffPlace := by
  intro hbas hsa hsml k _ _ S u x ε hε hu
  have hb := hbas k
  obtain ⟨N, hN0, hN⟩ := deep hb S ε hε
  obtain ⟨R, hR⟩ := (hsa k).2.2.1
  set δ : ℝ := ε / ((‖pinf (algebraMap k (Ad k) (N : k))‖ + 1) * (|R| + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨a, ha0, ha1, ha2⟩ := hsml k u δ hδ0
  obtain ⟨X, hX0, hX⟩ := hb.ex 0 (fun v => if v ∈ S then x v else 0) (by
    have : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
    exact this.mono fun v hv => by simp [hv])
  have hNk : (N : k) ≠ 0 := by exact_mod_cast hN0
  obtain ⟨c, hc⟩ : ∃ c : k, c = a * N := ⟨_, rfl⟩
  have hck : c ≠ 0 := hc ▸ mul_ne_zero ha0 hNk
  obtain ⟨ξ, hξ, _⟩ := (hsa k).1 (algebraMap k (Ad k) c⁻¹ * X)
  obtain ⟨d, hd⟩ : ∃ d : Ad k, d = algebraMap k (Ad k) ξ + algebraMap k (Ad k) c⁻¹ * X := ⟨_, rfl⟩
  rw [← hd] at hξ
  have hbox := hR hξ
  have hcv : ∀ v : Pl k, ‖cv v c‖ = ‖cv v a‖ * ‖(N : v.adicCompletion k)‖ := fun v => by
    show ‖pv v (algebraMap k (Ad k) c)‖ = _
    rw [hc, map_mul, map_mul, norm_mul, map_natCast, map_natCast]; rfl
  have hinv : ∀ v : Pl k, pv v (algebraMap k (Ad k) c) * pv v (algebraMap k (Ad k) c⁻¹) = 1 := fun v => by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hck, map_one, map_one]
  have key : ∀ v, cv v (-c * ξ) - pv v X = -(cv v c * pv v d) := fun v => by
    show pv v (algebraMap k (Ad k) (-c * ξ)) - _ = -(pv v (algebraMap k (Ad k) c) * _)
    rw [hd, map_mul, map_neg, map_mul, map_neg, map_add, map_mul]
    linear_combination (pv v X) * hinv v
  refine ⟨-c * ξ, ?_, fun v hv => ?_, fun v hv hvu => ?_⟩
  · have e : pinf (algebraMap k (Ad k) (-c * ξ)) = -(pinf (algebraMap k (Ad k) a) * pinf (algebraMap k (Ad k) (N : k)) * pinf d) := by
      rw [hd, map_add, map_mul pinf (algebraMap k (Ad k) c⁻¹) X, hX0, mul_zero, add_zero, hc, map_mul, map_neg, map_mul, map_mul, map_neg, map_mul, neg_mul]
    rw [e, norm_neg]
    have b1 : ‖pinf d‖ ≤ |R| + 1 := by linarith [hbox.1, le_abs_self R]
    calc _ ≤ ‖pinf (algebraMap k (Ad k) a) * pinf (algebraMap k (Ad k) (N : k))‖ * ‖pinf d‖ := norm_mul_le _ _
      _ ≤ (‖pinf (algebraMap k (Ad k) a)‖ * ‖pinf (algebraMap k (Ad k) (N : k))‖) * ‖pinf d‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (δ * (‖pinf (algebraMap k (Ad k) (N : k))‖ + 1)) * (|R| + 1) := by
          refine mul_le_mul (mul_le_mul ha1 (by linarith) (norm_nonneg _) hδ0.le) b1 (norm_nonneg _) (by positivity)
      _ = ε := by rw [hδ]; field_simp
  · have hvu : v ≠ u := fun h => hu (h ▸ hv)
    have := key v
    rw [hX v, if_pos hv] at this
    rw [this, norm_neg, norm_mul, hcv]
    calc _ ≤ (1 * ε) * 1 := mul_le_mul (mul_le_mul (ha2 v hvu) (hN v hv) (norm_nonneg _) zero_le_one) (hbox.2 v) (norm_nonneg _) (by positivity)
      _ = ε := by ring
  · have := key v
    rw [hX v, if_neg hv, sub_zero] at this
    rw [this, norm_neg, norm_mul, hcv]
    calc _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul (ha2 v hvu) (nat_le hb v N) (norm_nonneg _) zero_le_one) (hbox.2 v) (norm_nonneg _) (by positivity)
      _ = 1 := by ring

end GeneralLinearForms.Proofs₂.StrongApproximation
