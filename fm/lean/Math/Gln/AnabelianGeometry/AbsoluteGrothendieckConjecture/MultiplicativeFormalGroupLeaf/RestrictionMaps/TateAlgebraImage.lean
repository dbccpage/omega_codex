import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.BinomialExponential
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LogSubstitutionIsometryKey.Perturbation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.ClosedDiscs.Estimates

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key Filter Topology

noncomputable section

section Subst

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {r : ℝ}

theorem subst_mem_tateAlgebra_of_gaussNorm_le_one (hr : 0 ≤ r) {a : MvPowerSeries (Fin 1) K} (ha : a ∈ tateAlgebraEqualRadius K 1 r)
    (ha0 : MvPowerSeries.constantCoeff a = 0) (ha1 : polyradiusGaussNorm (fun _ : Fin 1 => r) a ≤ 1)
    (f : MvPowerSeries (Fin 1) K)
    (hf : Tendsto (fun d => ‖MvPowerSeries.coeff d f‖) cofinite (𝓝 0)) :
    MvPowerSeries.subst (fun _ : Fin 1 => a) f ∈ tateAlgebraEqualRadius K 1 r := by
  show MvPowerSeries.IsRestricted _ _
  unfold MvPowerSeries.IsRestricted
  simp_rw [finsupp_fin_one_prod_const_pow]
  obtain ⟨M, hM⟩ := hf.bddAbove_range_of_cofinite
  set M' := max M 1 with hM'
  have hM'pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfM : ∀ d, ‖MvPowerSeries.coeff d f‖ ≤ M' :=
    fun d => (hM ⟨d, rfl⟩).trans (le_max_left _ _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hF : {d | ¬ ‖MvPowerSeries.coeff d f‖ < ε / 2}.Finite := by
    have := (Metric.tendsto_nhds.mp hf) (ε / 2) hε2
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using this
  have hev : ∀ d ∈ {d | ¬ ‖MvPowerSeries.coeff d f‖ < ε / 2},
      ∀ᶠ e in cofinite, ‖MvPowerSeries.coeff e (a ^ d 0)‖ * r ^ e 0 < ε / 2 / M' := by
    intro d _
    have ht : Tendsto (fun e => ‖MvPowerSeries.coeff e (a ^ d 0)‖ * r ^ e 0) cofinite (𝓝 0) := by
      have := pow_mem ha (d 0)
      change MvPowerSeries.IsRestricted _ _ at this
      unfold MvPowerSeries.IsRestricted at this
      simpa only [finsupp_fin_one_prod_const_pow] using this
    have := (Metric.tendsto_nhds.mp ht) (ε / 2 / M') (div_pos hε2 hM'pos)
    filter_upwards [this] with e he
    rw [Real.dist_eq, sub_zero] at he
    exact lt_of_abs_lt he
  filter_upwards [(hF.eventually_all).mpr hev] with e he
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  rw [coeff_subst_fin_one_eq_finsum ha0, finsum_eq_sum _ (subst_finite ha0 f e)]
  have hre : 0 ≤ r ^ e 0 := pow_nonneg hr _
  rcases hre.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact hε
  · have hterm : ∀ d ∈ (subst_finite ha0 f e).toFinset,
        ‖MvPowerSeries.coeff d f • MvPowerSeries.coeff e (a ^ d 0)‖ ≤ ε / 2 / r ^ e 0 := by
      intro d _
      rw [norm_smul, le_div_iff₀ hpos, mul_assoc]
      by_cases hd : ‖MvPowerSeries.coeff d f‖ < ε / 2
      · have hc := norm_coeff_mul_pow_le_oneVarGaussNorm (pow_mem ha (d 0)) e
        have hp := gauss_pow_le_one hr ha ha1 (d 0)
        have h1 : ‖MvPowerSeries.coeff e (a ^ d 0)‖ * r ^ e 0 ≤ 1 := hc.trans hp
        calc ‖MvPowerSeries.coeff d f‖ * (‖MvPowerSeries.coeff e (a ^ d 0)‖ * r ^ e 0)
            ≤ ε / 2 * 1 := mul_le_mul hd.le h1 (by positivity) hε2.le
          _ = ε / 2 := mul_one _
      · have h2 := (he d hd).le
        calc ‖MvPowerSeries.coeff d f‖ * (‖MvPowerSeries.coeff e (a ^ d 0)‖ * r ^ e 0)
            ≤ M' * (ε / 2 / M') := mul_le_mul (hfM d) h2 (by positivity) hM'pos.le
          _ = ε / 2 := by field_simp
    have hsum := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (div_nonneg hε2.le hre) hterm
    calc _ ≤ ε / 2 / r ^ e 0 * r ^ e 0 := mul_le_mul_of_nonneg_right hsum hre
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε

end Subst

variable {Cp : Type} [Field Cp] [CharZero Cp] in
theorem C_p_pow_mul_logOneAddSeries_eq_scaledLogSeries (p n : ℕ) :
    MvPowerSeries.C ((p : Cp) ^ n) * logOneAddSeries = scaledLogSeries Cp p n := by
  ext I
  rw [MvPowerSeries.coeff_C_mul]
  show _ * (if I 0 = 0 then 0 else _) = (if I 0 = 0 then 0 else _)
  split_ifs <;> ring

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (P : discreteValuedGaloisData p Cp G)

theorem rankOneBase_subst_scaledLog_one (n : ℕ) :
    MvPowerSeries.subst (fun _ : Fin (rankOneBase P).g => MvPowerSeries.C ((p : Cp) ^ n) * logOneAddSeries)
      (1 : (rankOneBase P).PS) = 1 := by
  show MvPowerSeries.subst (baseScaledLogFamily P n) (1 : (rankOneBase P).PS) = 1
  rw [← MvPowerSeries.coe_substAlgHom (hasSubst_baseScaledLogFamily P n)]
  exact map_one _

theorem levelRestriction_mono_eq_binomial (n : ℕ) (a : padicRationalSpace p (rankOneBase P).h) (ha : a ∈ (rankOneBase P).lat 0) :
    levelRestriction P n ((rankOneBase P).mono (((p : ℚ_[p]) ^ n)⁻¹ • a) 1) =
      AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄.padicBinomialSeries₂ (rankOneBase P).ι ⟨a ⟨0, Nat.zero_lt_one⟩,
        by simpa using (show ∀ i, ‖a i‖ ≤ (p : ℝ) ^ 0 from ha) ⟨0, Nat.zero_lt_one⟩⟩ := by
  rw [levelRestriction_mono₂, rankOneBase_subst_scaledLog_one, mul_one]
  refine Eq.trans ?_ (expMulLog_int (rankOneBase P).ι _)
  congr 1
  have hp0 : (p : Cp) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  show (p : Cp) ^ n * P.ιq (((p : ℚ_[p]) ^ n)⁻¹ * a ⟨0, Nat.zero_lt_one⟩) =
    P.ιq (a ⟨0, Nat.zero_lt_one⟩)
  rw [map_mul, map_inv₀, map_pow, map_natCast, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]

theorem r_bounds (n : ℕ) : 0 ≤ levelRadius p n ∧ levelRadius p n < 1 :=
  ⟨levelRadius_nonneg₂ p n, (levelRadius_bounds (Fact.out : p.Prime) n).2⟩

theorem rankOneBase_norm_iota_le_one₂ (x : ℤ_[p]) : ‖(rankOneBase P).ι x‖ ≤ 1 := by
  show ‖P.ιq (x : ℚ_[p])‖ ≤ 1
  rw [P.ιq_norm]
  exact x.2

theorem expMulLog_lat (n : ℕ) (a : padicRationalSpace p (rankOneBase P).h) (ha : a ∈ (rankOneBase P).lat n) :
    ∃ b : ℤ_[p], expMulLog ((p : Cp) ^ n * P.ιq (a ⟨0, Nat.zero_lt_one⟩)) =
      AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄.padicBinomialSeries₂ (rankOneBase P).ι b := by
  have h0 : ‖a ⟨0, Nat.zero_lt_one⟩‖ ≤ (p : ℝ) ^ n :=
    (show ∀ i, ‖a i‖ ≤ (p : ℝ) ^ n from ha) ⟨0, Nat.zero_lt_one⟩
  have hb : ‖(p : ℚ_[p]) ^ n * a ⟨0, Nat.zero_lt_one⟩‖ ≤ 1 := by
    rw [norm_mul, norm_pow, Padic.norm_p]
    have hP : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
    rw [inv_pow]
    calc ((p : ℝ) ^ n)⁻¹ * ‖a ⟨0, Nat.zero_lt_one⟩‖ ≤ ((p : ℝ) ^ n)⁻¹ * (p : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left h0 (inv_nonneg.2 hP.le)
      _ = 1 := inv_mul_cancel₀ hP.ne'
  refine ⟨⟨_, hb⟩, ?_⟩
  refine Eq.trans ?_ (expMulLog_int (rankOneBase P).ι _)
  congr 1
  show _ = P.ιq ((p : ℚ_[p]) ^ n * a ⟨0, Nat.zero_lt_one⟩)
  rw [map_mul, map_pow, map_natCast]

theorem rankOneBase_rad_eq_one (i : Fin (rankOneBase P).g) : (rankOneBase P).rad i = 1 := by
  rw [Subsingleton.elim i 0]
  show ‖(1 : Cp)‖ = 1
  exact norm_one

theorem prod_rad (d : Fin (rankOneBase P).g →₀ ℕ) :
    (d.prod fun i k => (rankOneBase P).rad i ^ k) = 1 := by
  simp [Finsupp.prod, rankOneBase_rad_eq_one]

theorem OP_tendsto (f : (rankOneBase P).PS) (hf : f ∈ (rankOneBase P).PolydiscTateAlgebra ⊤) :
    Tendsto (fun d => ‖MvPowerSeries.coeff d f‖) cofinite (𝓝 0) := by
  have h := hf.1
  change MvPowerSeries.IsRestricted _ _ at h
  unfold MvPowerSeries.IsRestricted at h
  convert h using 2 with d
  rw [prod_rad, mul_one]

theorem rankOneBase_norm_coeff_le_gauss (f : (rankOneBase P).PS) (hf : f ∈ (rankOneBase P).PolydiscTateAlgebra ⊤) (d) :
    ‖MvPowerSeries.coeff d f‖ ≤ (rankOneBase P).gauss f := by
  have hb : MvPowerSeries.HasGaussNorm (fun a : Cp => ‖a‖) (rankOneBase P).rad f :=
    Filter.Tendsto.bddAbove_range_of_cofinite hf.1
  have := MvPowerSeries.le_gaussNorm (fun a : Cp => ‖a‖) (rankOneBase P).rad f hb d
  rw [prod_rad, mul_one] at this
  exact this

theorem levelRestriction_mono_tate (hp3 : 3 ≤ p) (n : ℕ) (a : padicRationalSpace p (rankOneBase P).h)
    (ha : a ∈ (rankOneBase P).lat n) (f : (rankOneBase P).PS) (hf : f ∈ (rankOneBase P).PolydiscTateAlgebra ⊤) :
    levelRestriction P n ((rankOneBase P).mono a f) ∈ tateAlgebraEqualRadius Cp 1 (levelRadius p n) ∧
      polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (levelRestriction P n ((rankOneBase P).mono a f)) ≤
        (rankOneBase P).gauss f := by
  have hp : p.Prime := Fact.out
  obtain ⟨hr0, hr1⟩ := r_bounds (p := p) n
  have hpK : ‖(p : Cp)‖ = (p : ℝ)⁻¹ := P.norm_p
  obtain ⟨b, hb⟩ := expMulLog_lat P n a ha
  have hS : MvPowerSeries.subst (fun _ : Fin (rankOneBase P).g => MvPowerSeries.C ((p : Cp) ^ n) *
      logOneAddSeries) f = MvPowerSeries.subst (fun _ : Fin 1 => scaledLogSeries Cp p n) f := by
    simp only [C_p_pow_mul_logOneAddSeries_eq_scaledLogSeries]
    rfl
  rw [levelRestriction_mono₂, hb, hS]
  have hB := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two.binomialSeries_mem_tateAlgebra (rankOneBase P).ι (rankOneBase_norm_iota_le_one₂ P) b _ hr0 hr1
  have hsi := scaledLogSeries_tate (K := Cp) hp hpK n
  have hsi0 := scaledLogSeries_const (K := Cp) p n
  have hsi1 := scaledLogSeries_gauss_le_one (K := Cp) hp hp3 hpK n
  have hT := subst_mem_tateAlgebra_of_gaussNorm_le_one hr0 hsi hsi0 hsi1 f (OP_tendsto P f hf)
  refine ⟨mul_mem hB hT, ?_⟩
  refine (oneVarGaussNorm_mul_le hr0 hB hT).trans ?_
  rw [AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two.gauss_bin (rankOneBase P).ι (rankOneBase_norm_iota_le_one₂ P) b _ hr0 hr1, one_mul]
  exact gauss_subst_le hr0 hsi hsi0 hsi1 f (MvPowerSeries.gaussNorm_nonneg _ _ _ fun x => norm_nonneg x)
    (rankOneBase_norm_coeff_le_gauss P f hf)

theorem levelRestriction_mem (hp3 : 3 ≤ p) (n : ℕ) (x : (rankOneBase P).Ainf) (hx : x ∈ (rankOneBase P).A n ⊤) :
    levelRestriction P n x ∈ tateAlgebraEqualRadius Cp 1 (levelRadius p n) := by
  have h : (rankOneBase P).A n ⊤ ≤ (tateAlgebraEqualRadius Cp 1 (levelRadius p n)).comap (levelRestriction P n) := by
    apply Subring.closure_le.mpr
    rintro _ ⟨a, ha, f, hf, rfl⟩
    exact (levelRestriction_mono_tate P hp3 n a ha f hf).1
  exact h hx

theorem levelRestriction_gauss_mono (hp3 : 3 ≤ p) (n : ℕ) (a : padicRationalSpace p (rankOneBase P).h)
    (ha : a ∈ (rankOneBase P).lat n) (f : (rankOneBase P).PS) (hf : f ∈ (rankOneBase P).PolydiscTateAlgebra ⊤) :
    polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (levelRestriction P n ((rankOneBase P).mono a f)) ≤
      (rankOneBase P).gauss f :=
  (levelRestriction_mono_tate P hp3 n a ha f hf).2

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps
