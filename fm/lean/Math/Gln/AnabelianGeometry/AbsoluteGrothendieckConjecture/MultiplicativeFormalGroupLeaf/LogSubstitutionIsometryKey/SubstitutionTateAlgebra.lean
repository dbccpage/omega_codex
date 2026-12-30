import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LogSubstitutionIsometryKey.Isometry

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key

open MvPowerSeries Filter Topology AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {r : ℝ}

theorem subst_term (hr : 0 ≤ r) {a : MvPowerSeries (Fin 1) K}
    (ha : a ∈ tateAlgebraEqualRadius K 1 r) (ha0 : constantCoeff a = 0)
    (ha1 : polyradiusGaussNorm (fun _ : Fin 1 => r) a ≤ 1)
    (f : MvPowerSeries (Fin 1) K) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ d, ‖coeff d f‖ ≤ M)
    (e : Fin 1 →₀ ℕ) :
    ‖coeff e (subst (fun _ : Fin 1 => a) f)‖ * r ^ e 0 ≤ M := by
  rw [coeff_subst_fin_one_eq_finsum ha0, finsum_eq_sum _ (subst_finite ha0 f e)]
  have hre : 0 ≤ r ^ e 0 := pow_nonneg hr _
  rcases hre.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact hM
  · have hterm : ∀ d ∈ (subst_finite ha0 f e).toFinset,
        ‖coeff d f • coeff e (a ^ d 0)‖ ≤ M * (1 / r ^ e 0) := by
      intro d _
      rw [norm_smul]
      have hc := norm_coeff_mul_pow_le_oneVarGaussNorm (pow_mem ha (d 0)) e
      have hp := gauss_pow_le_one hr ha ha1 (d 0)
      have h2 : ‖coeff e (a ^ d 0)‖ ≤ 1 / r ^ e 0 := by
        rw [le_div_iff₀ hpos]; linarith
      exact mul_le_mul (hf d) h2 (norm_nonneg _) hM
    have hsum := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg hM (div_nonneg zero_le_one hre)) hterm
    calc _ ≤ M * (1 / r ^ e 0) * r ^ e 0 := mul_le_mul_of_nonneg_right hsum hre
      _ = M := by field_simp

theorem subst_mem_tateAlgebra_of_mem_radius_one (hr : 0 ≤ r) {a : MvPowerSeries (Fin 1) K}
    (ha : a ∈ tateAlgebraEqualRadius K 1 r) (ha0 : constantCoeff a = 0)
    (ha1 : polyradiusGaussNorm (fun _ : Fin 1 => r) a ≤ 1)
    {f : MvPowerSeries (Fin 1) K} (hf : f ∈ tateAlgebraEqualRadius K 1 1) :
    subst (fun _ : Fin 1 => a) f ∈ tateAlgebraEqualRadius K 1 r := by
  classical
  have hs := hasSubst_fin_one_of_constantCoeff_zero ha0
  show IsRestricted _ _
  unfold IsRestricted
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  have hf' : Tendsto (fun d : Fin 1 →₀ ℕ => ‖coeff d f‖) cofinite (𝓝 0) := by
    have := hf
    unfold tateAlgebraEqualRadius polyradiusTateAlgebra at this
    change IsRestricted _ _ at this
    unfold IsRestricted at this
    refine this.congr fun d => ?_
    rw [finsupp_fin_one_prod_const_pow, one_pow, mul_one]
  have hev := hf'.eventually (gt_mem_nhds hε2)
  rw [Filter.eventually_cofinite] at hev
  set S := hev.toFinset with hS
  set P : MvPowerSeries (Fin 1) K := ∑ d ∈ S, monomial d (coeff d f) with hP
  have hcoeffP : ∀ d, coeff d P = if d ∈ S then coeff d f else 0 := by
    intro d
    rw [hP, map_sum]
    simp_rw [coeff_monomial]
    rw [Finset.sum_ite_eq]
  have hT : ∀ d, ‖coeff d (f - P)‖ ≤ ε / 2 := by
    intro d
    rw [map_sub, hcoeffP]
    split_ifs with hd
    · rw [sub_self, norm_zero]; exact hε2.le
    · rw [sub_zero]
      have : d ∉ {d | ¬ ‖coeff d f‖ < ε / 2} := by
        intro h'; exact hd (by rw [hS, Set.Finite.mem_toFinset]; exact h')
      simp only [Set.mem_ofPred_eq, not_not] at this
      exact this.le
  have hPa : subst (fun _ : Fin 1 => a) P ∈ tateAlgebraEqualRadius K 1 r := by
    rw [hP, ← substAlgHom_apply hs, map_sum]
    refine Subring.sum_mem _ fun d _ => ?_
    rw [substAlgHom_apply hs, subst_monomial hs]
    refine Subring.mul_mem _ ?_ ?_
    · have : algebraMap K (MvPowerSeries (Fin 1) K) (coeff d f) = C (coeff d f) := rfl
      rw [this]; exact isRestricted_C _ _
    · rw [finsupp_fin_one_prod_series_pow]; exact pow_mem ha _
  have hPa' := hPa
  change IsRestricted _ _ at hPa'
  unfold IsRestricted at hPa'
  have hev2 := (Metric.tendsto_nhds.1 hPa') ε hε
  refine hev2.mono fun e he => ?_
  have hsplit : subst (fun _ : Fin 1 => a) f =
      subst (fun _ : Fin 1 => a) P + subst (fun _ : Fin 1 => a) (f - P) := by
    rw [← subst_add hs, add_sub_cancel]
  rw [hsplit, map_add]
  rw [finsupp_fin_one_prod_const_pow] at he ⊢
  have hre : 0 ≤ r ^ e 0 := pow_nonneg hr _
  have h1 := subst_term hr ha ha0 ha1 (f - P) hε2.le hT e
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) hre)] at he ⊢
  calc ‖coeff e (subst (fun _ : Fin 1 => a) P) + coeff e (subst (fun _ : Fin 1 => a) (f - P))‖ *
        r ^ e 0
      ≤ max ‖coeff e (subst (fun _ : Fin 1 => a) P)‖
          ‖coeff e (subst (fun _ : Fin 1 => a) (f - P))‖ * r ^ e 0 :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hre
    _ = max (‖coeff e (subst (fun _ : Fin 1 => a) P)‖ * r ^ e 0)
          (‖coeff e (subst (fun _ : Fin 1 => a) (f - P))‖ * r ^ e 0) := max_mul_of_nonneg _ _ hre
    _ < ε := max_lt he (by linarith)

theorem scaledMonomialSubstSum_tate {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) (n : ℕ)
    (π : K) (f : Fin (p ^ (n + 1)) → MvPowerSeries (Fin 1) K)
    (hf : ∀ i, f i ∈ tateAlgebraEqualRadius K 1 1) :
    scaledMonomialSubstSum (scaledLogSeries K p n) π (p ^ (n + 1)) f ∈ tateAlgebraEqualRadius K 1 (levelRadius p n) := by
  unfold scaledMonomialSubstSum
  refine Subring.sum_mem _ fun i _ => Subring.mul_mem _ (isRestricted_monomial _ _ _) ?_
  exact subst_mem_tateAlgebra_of_mem_radius_one (levelRadius_nonneg₂ p n) (scaledLogSeries_tate hp hpK n) (scaledLogSeries_const p n)
    (scaledLogSeries_gauss_le_one hp hp3 hpK n) (hf i)

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key
