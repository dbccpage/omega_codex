import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Cocycle.ContinuityAtOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Cocycle.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

theorem tendsto_supNorm_cocycleActionMatrix_sub {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [MulSemiringAction (baseGaloisGroup p) K] (ι : ℤ_[p] →+* K) (hι : ∀ x, ‖ι x‖ ≤ ‖x‖)
    {H0 : Subgroup (padicInertiaSubgroup p)} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)}
    (hG : isSenGaloisData p R H0 U) (v : K) (hv0 : 0 < ‖v‖) (hv1 : ‖v‖ < 1)
    (hsv : ∀ σ : baseGaloisGroup p, ‖σ • v‖ = ‖v‖)
    (hcont : Tendsto (fun σ : baseGaloisGroup p => σ • v) (𝓝[(H0 : Set (baseGaloisGroup p))] 1) (𝓝 v)) :
    Tendsto (fun σ => matrixSupNorm (cocycleActionMatrix ι U v σ - infiniteIdentityMatrix))
      (𝓝[(H0 : Set (baseGaloisGroup p))] 1) (𝓝 0) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η := min (ε / 2) (1 / 2) with hηdef
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hηε : η < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hη0 hv1
  set L := n + 1 with hL
  have hvL : ‖v‖ ^ L ≤ η := by
    rw [hL, pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hv1.le).trans hn.le
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hη0 (inv_lt_one_of_one_lt₀ hp1)
  have hUe := eventually_lowCoeffsNearConst hG (L + M) L (by omega)
  have hpM : (p : ℝ) ^ (-((L + M - L : ℕ) : ℤ)) ≤ η := by
    rw [show L + M - L = M by omega, zpow_neg, zpow_natCast, ← inv_pow]
    exact hM.le
  have hpos : 0 < η / ((L : ℝ) + 1) ^ 2 := div_pos hη0 (by positivity)
  have hchi : Tendsto (fun σ : padicInertiaSubgroup p => cyclotomicCharValue p σ) (𝓝 1) (𝓝 1) := by
    have h := (inertiaCyclotomicChar_cont (p := p)).tendsto 1
    simpa using h
  have hχ := Metric.tendsto_nhds.1 hchi _ hpos
  have hct := Metric.tendsto_nhds.1 hcont (η * ‖v‖) (mul_pos hη0 hv0)
  filter_upwards [eventually_nhdsWithin_iff.2 hUe, nhdsWithin_le_nhds hχ, hct,
    self_mem_nhdsWithin] with σ h1 h2 h3 h4
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (matrixSupNorm_nonneg _)]
  refine lt_of_le_of_lt (matrixSupNorm_le_of_forall_le hη0.le fun a b => ?_) hηε
  have hU : ∀ i j, lowCoeffsNearConst L η (if i = j then 1 else 0) (U σ i j) := fun i j =>
    lowCoeffsNormLe_mono (h1 i j) hpM
  have hQ : lowCoeffsNearConst L η 1 (binomialSubOneDivX (cyclotomicCharValue p σ)) := by
    refine lowCoeffsNormLe_mono (binomialSubOneDivX_near _ L) ?_
    rw [dist_eq_norm] at h2
    have hL0 : (0 : ℝ) < ((L : ℝ) + 1) ^ 2 := by positivity
    rw [lt_div_iff₀ hL0] at h2
    exact h2.le
  have ht : ‖σ • v - v‖ ≤ η * ‖v‖ := by rw [← dist_eq_norm]; exact h3.le
  exact norm_cocycleActionMatrix_sub_identity_le ι hι U v hv0 hv1 σ (hsv σ) (by omega) hη0.le hη1 hvL ht hU hQ a b

theorem norm_padicIntReduction_le_norm (Cb : Type) [NontriviallyNormedField Cb] [IsUltrametricDist Cb]
    [CharP Cb p] (x : ℤ_[p]) : ‖padicIntReduction p Cb x‖ ≤ ‖x‖ := by
  by_cases hx : ‖x‖ < 1
  · have hk : PadicInt.toZMod x = 0 := by
      have : x ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
        rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]; exact hx
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at this
      exact this
    have : padicIntReduction p Cb x = 0 := by
      unfold padicIntReduction; rw [RingHom.comp_apply, hk, map_zero]
    rw [this, norm_zero]; exact norm_nonneg _
  · have : ‖x‖ = 1 := le_antisymm (PadicInt.norm_le_one x) (not_lt.1 hx)
    rw [this]; exact norm_padicIntReduction_le_one Cb x

theorem cocycles_tendsto_one_sup_norm : cocyclesTendToOneSupNorm := by
  intro p _ hp3 Cb _ _ _ _ _ _ TD R H0 U vb hR hG hv0 hv1
  refine ⟨?_, fun n => ?_⟩
  · rw [tiltCocycle_eq_cocycleActionMatrix]
    have hc : Tendsto (fun σ : baseGaloisGroup p => σ • vb) (𝓝[(H0 : Set (baseGaloisGroup p))] 1) (𝓝 vb) := by
      have h := (TD.orbit_cont vb).tendsto 1
      rw [one_smul] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact tendsto_supNorm_cocycleActionMatrix_sub (padicIntReduction p Cb) (norm_padicIntReduction_le_norm Cb) hG vb hv0 hv1
      (fun σ => TD.isom σ vb) hc
  · rw [untiltCocycle_eq_cocycleActionMatrix]
    obtain ⟨hc0, hc1⟩ := sharpRadiusElement_norm_pos_and_lt_one TD vb n hv0 hv1
    have hc : Tendsto (fun σ : baseGaloisGroup p => σ • sharpRadiusElement p TD vb n)
        (𝓝[(H0 : Set (baseGaloisGroup p))] 1) (𝓝 (sharpRadiusElement p TD vb n)) := by
      have h := ((sub_orbit_cont (padicInertiaSubgroup p) (sharpRadiusElement p TD vb n)).tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := ((H0 : Set (baseGaloisGroup p)))))
      have h' : Tendsto (fun σ : baseGaloisGroup p => σ • sharpRadiusElement p TD vb n)
          (𝓝[(H0 : Set (baseGaloisGroup p))] 1)
          (𝓝 (((1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • sharpRadiusElement p TD vb n)) := h
      have e : ((1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • sharpRadiusElement p TD vb n = sharpRadiusElement p TD vb n := by
        rw [OneMemClass.coe_one]
        exact one_smul (padicAbsGaloisGroup p) _
      rwa [e] at h'
    exact tendsto_supNorm_cocycleActionMatrix_sub (rankOneBaseCp p).ι (fun x => (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm x).le) hG _ hc0 hc1
      (fun σ => norm_smul_sharpRadiusElement TD vb n σ) hc

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
