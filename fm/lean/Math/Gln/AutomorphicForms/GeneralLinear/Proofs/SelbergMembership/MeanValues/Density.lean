import Gln.AutomorphicForms.GeneralLinear.Proofs.SelbergMembership.MeanValues.Linearity

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelbergMembership_pol
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.DirichletMeans GeneralLinearForms.PairGroupings GeneralLinearForms.TraceMeans

variable {k : Type} [Field k] [NumberField k]

theorem sq_mean (q2 : ∀ v : Pl k, 2 ≤ q v) (hm : St_mean) (api : satakeSystemTheory.CuspClosureRules k) {S : Finset (Pl k)} {x : Pl k → ℂ} (hx : x ∈ AA S)
    (h0 : x ≠ 0) : ∃ N : ℝ, 1 ≤ N ∧ Tendsto (mean S fun v => x v * conj (x v)) (𝓝[>] 1) (𝓝 (N : ℂ)) := by
  obtain ⟨t, ht, m, rfl⟩ := (Submodule.mem_span_image_iff_exists_fun ℤ).1 hx
  have hg : ∀ i : t, (i : SatakeSystemBackground.Sys k) ∈ GG S := fun i => ht i.2
  obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (by simp [h])
  refine ⟨∑ i, (m i : ℝ) ^ 2, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ (m j : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ m j ^ 2 := by have := sq_pos_of_ne_zero hj; omega
      exact_mod_cast this
    exact h1.trans (Finset.single_le_sum (f := fun i => (m i : ℝ) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  have T : ∀ p : t × t, Tendsto (mean S fun v => ((p.1 : SatakeSystemBackground.Sys k) v).sum * conj ((p.2 : SatakeSystemBackground.Sys k) v).sum) (𝓝[>] 1)
      (𝓝 (if p.1 = p.2 then 1 else 0)) := by
    intro p
    have h := (hm k S).2 p.1 p.2 (hg p.1).1.1 (hg p.2).1.1 fun v hv z hz =>
      (Multiset.mem_add.1 hz).elim ((hg p.1).1.2 v hv z) ((hg p.2).1.2 v hv z)
    have e : EqOff S (p.1 : SatakeSystemBackground.Sys k) p.2 ↔ p.1 = p.2 := by
      refine ⟨fun h => Subtype.ext (funext fun v => ?_), fun h v _ => by rw [h]⟩
      by_cases hv : v ∈ S
      · rw [(hg p.1).2 v hv, (hg p.2).2 v hv]
      · exact h v hv
    simpa only [e] using h
  have T2 := tendsto_finsetSum (Finset.univ : Finset (t × t)) fun p _ => (T p).const_mul ((m p.1 : ℂ) * m p.2)
  have e : (∑ p : t × t, ((m p.1 : ℂ) * m p.2) * if p.1 = p.2 then 1 else 0) = ((∑ i, (m i : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sq]
  rw [e] at T2
  refine T2.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with σ hσ
  rw [← mean_sum q2 S _ _ (fun p => ?_) ((hm k S).1 σ hσ)]
  · congr 1
    funext v
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply, tr, map_sum, map_mul, map_intCast, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  · obtain ⟨A, hA⟩ := TraceMeansLimitLaw.bd_tr api S _ (hg p.1).1.1 (hg p.1).1.2
    obtain ⟨B, hB⟩ := TraceMeansLimitLaw.bd_tr api S _ (hg p.2).1.1 (hg p.2).1.2
    refine ⟨A * B, fun v hv => ?_⟩
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hA v hv) (hB v hv) (norm_nonneg _) (Nat.cast_nonneg _)

open RefinedMultiplicityOne₂ in
theorem dens (q2 : ∀ v : Pl k, 2 ≤ q v) (hsum : ∀ σ : ℝ, 1 < σ → Summable fun v : Pl k => Real.log (q v) * q v ^ (-σ))
    {S : Finset (Pl k)} {p : Pl k → ℂ} {M N : ℝ} (hM : 0 < M) (hp : ∀ v ∉ S, ‖p v‖ ≤ M) (hN : 1 ≤ N)
    (T : Tendsto (mean S fun v => p v * conj (p v)) (𝓝[>] 1) (𝓝 (N : ℂ))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ in 𝓝[>] (1 : ℝ), 1 / M ^ 2 - ε ≤ (mean S (fun v => if p v = 0 then 0 else 1) σ).re := by
  have hw : ∀ (σ : ℝ) (v : Pl k), 0 ≤ W σ v := fun σ v =>
    mul_nonneg (Real.log_nonneg (by linarith [q2 v])) (Real.rpow_nonneg (by linarith [q2 v]) _)
  have T' := (Complex.continuous_re.tendsto _).comp T
  have hlt : (1 : ℝ) - ε * M ^ 2 < (N : ℂ).re := by
    have : 0 < ε * M ^ 2 := by positivity
    rw [Complex.ofReal_re]; linarith
  filter_upwards [T'.eventually (lt_mem_nhds hlt), self_mem_nhdsWithin] with σ h1 h2
  have hσ : (1 : ℝ) < σ := h2
  have hs : Summable (W (k := k) σ) := hsum σ hσ
  simp only [Function.comp] at h1
  have e1 : (fun v => p v * conj (p v)) = fun v => ((normSq (p v) : ℝ) : ℂ) := by
    funext v; rw [Complex.mul_conj]
  have e2 : (fun v => if p v = 0 then (0 : ℂ) else 1) = fun v => ((if p v = 0 then 0 else 1 : ℝ) : ℂ) := by
    funext v; split_ifs <;> simp
  rw [e1, mean_real] at h1
  rw [e2, mean_real]
  have key : (∑' v, if v ∈ S then 0 else normSq (p v) * W σ v)
      ≤ M ^ 2 * ∑' v, if v ∈ S then 0 else (if p v = 0 then 0 else 1 : ℝ) * W σ v := by
    rw [← tsum_mul_left]
    have sR : Summable fun v => M ^ 2 * (if v ∈ S then 0 else (if p v = 0 then 0 else 1 : ℝ) * W σ v) := by
      refine Summable.mul_left _ (Summable.of_nonneg_of_le (fun v => ?_) (fun v => ?_) hs)
      · split_ifs <;> simp [hw σ v]
      · split_ifs <;> simp [hw σ v]
    have le : ∀ v, (if v ∈ S then 0 else normSq (p v) * W σ v)
        ≤ M ^ 2 * (if v ∈ S then 0 else (if p v = 0 then 0 else 1 : ℝ) * W σ v) := by
      intro v
      by_cases hv : v ∈ S
      · simp [hv]
      · simp only [hv, if_false]
        by_cases hxy : p v = 0
        · simp [hxy]
        · simp only [hxy, if_false, one_mul]
          refine mul_le_mul_of_nonneg_right ?_ (hw σ v)
          rw [Complex.normSq_eq_norm_sq]
          exact pow_le_pow_left₀ (norm_nonneg _) (hp v hv) 2
    refine Summable.tsum_le_tsum le (Summable.of_nonneg_of_le (fun v => ?_) le sR) sR
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (normSq_nonneg _) (hw σ v)
  have h3 := mul_le_mul_of_nonneg_left key (sub_nonneg.2 hσ.le)
  have hN2 : 0 < M ^ 2 := by positivity
  rw [div_sub' hN2.ne', div_le_iff₀ hN2]
  nlinarith [h1, h3]

end GeneralLinearForms.Proofs₂.SelbergMembership_pol
