import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.LineWeight
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.PadicLogarithm.LogMul
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Derivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.TwistedRankOneModule.SenOperator

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem norm_eq_one_of_norm_sub_one_lt_one₄ {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) : ‖u‖ = 1 := by
  have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := u - 1) (y := (1 : ℂ_[p]))
    (by rw [norm_one]; exact hu.ne)
  rw [sub_add_cancel, norm_one, max_eq_right hu.le] at h
  exact h

theorem ne_zero_of_norm_sub_one_lt_one {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) : u ≠ 0 := by
  intro h
  have := norm_eq_one_of_norm_sub_one_lt_one₄ hu
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem norm_mul_sub_one_lt_one₂ {u v : ℂ_[p]} (hu : ‖u - 1‖ < 1) (hv : ‖v - 1‖ < 1) :
    ‖u * v - 1‖ < 1 := by
  have e : u * v - 1 = u * (v - 1) + (u - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hu)
  rw [norm_mul, norm_eq_one_of_norm_sub_one_lt_one₄ hu, one_mul]
  exact hv

theorem norm_inv_sub_one_lt_one {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) : ‖u⁻¹ - 1‖ < 1 := by
  have hu0 := ne_zero_of_norm_sub_one_lt_one hu
  have e : u⁻¹ - 1 = -(u - 1) * u⁻¹ := by field_simp; ring
  rw [e, norm_mul, norm_neg, norm_inv, norm_eq_one_of_norm_sub_one_lt_one₄ hu, inv_one, mul_one]
  exact hu

theorem padicLogSeries_one : padicLogSeries p 1 = 0 := by
  unfold padicLogSeries
  simp

theorem rankOneLine_log_inv {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) : padicLogSeries p u⁻¹ = -padicLogSeries p u := by
  have h := LogMul_thm (p := p) u u⁻¹ hu (norm_inv_sub_one_lt_one hu)
  rw [mul_inv_cancel₀ (ne_zero_of_norm_sub_one_lt_one hu), padicLogSeries_one] at h
  linear_combination -h

theorem padicLogSeries_zpow {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) (w : ℤ) :
    ‖u ^ w - 1‖ < 1 ∧ padicLogSeries p (u ^ w) = (w : ℂ_[p]) * padicLogSeries p u := by
  have hu0 := ne_zero_of_norm_sub_one_lt_one hu
  induction w using Int.induction_on with
  | zero => simp [padicLogSeries_one]
  | succ i ih =>
    rw [zpow_add_one₀ hu0]
    refine ⟨norm_mul_sub_one_lt_one₂ ih.1 hu, ?_⟩
    rw [LogMul_thm (p := p) _ _ ih.1 hu, ih.2]
    push_cast
    ring
  | pred i ih =>
    rw [zpow_sub_one₀ hu0]
    refine ⟨norm_mul_sub_one_lt_one₂ ih.1 (norm_inv_sub_one_lt_one hu), ?_⟩
    rw [LogMul_thm (p := p) _ _ ih.1 (norm_inv_sub_one_lt_one hu), ih.2, rankOneLine_log_inv hu]
    push_cast
    ring

theorem smul_padicLogSeries (σ : padicAbsGaloisGroup p) {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) :
    σ • padicLogSeries p u = padicLogSeries p (σ • u) := by
  have hu' : ‖σ • u - 1‖ < 1 := by
    rw [← galois_smul_one_padicComplex σ, ← padicAbsGalois_smul_sub, norm_padicAbsGalois_smul]
    exact hu
  rw [padicLogSeries_eq hu, padicLogSeries_eq hu', padicAbsGalois_smul_def,
    (summable_logOneAddCoeff_mul_pow hu).map_tsum (galoisExtendCompletion σ) (galoisExtendCompletion_continuous σ)]
  congr 1
  funext k
  have hc : galoisExtendCompletion σ (logOneAddCoeff p k) = logOneAddCoeff p k := by
    unfold logOneAddCoeff
    split_ifs <;> simp
  rw [map_mul, hc, map_pow, map_sub, map_one, ← padicAbsGalois_smul_def]

theorem cyclotomicCharPow_eq_zpow (σ : padicInertiaSubgroup p) (w : ℤ) :
    cyclotomicCharPow p σ w = (padicIntToPadicComplex p (inertiaCyclotomicCharVal p σ)) ^ w := by
  unfold cyclotomicCharPow
  have e : (rankOneBaseCp p).ι ((inertiaCyclotomicChar p σ ^ w : ℤ_[p]ˣ) : ℤ_[p]) =
      ((Units.map (rankOneBaseCp p).ι.toMonoidHom (inertiaCyclotomicChar p σ ^ w) : ℂ_[p]ˣ) : ℂ_[p]) := rfl
  rw [e, map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

theorem chi_disc {σ : padicInertiaSubgroup p} (hσ : σ ∈ cyclotomicKerModPow p 1) :
    ‖padicIntToPadicComplex p (inertiaCyclotomicCharVal p σ) - 1‖ < 1 := by
  have h := (cyclotomicKerModPow_iff 1 σ).1 hσ
  have e : padicIntToPadicComplex p (inertiaCyclotomicCharVal p σ) - 1 = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1) := by
    rw [map_sub, map_one]
  rw [e, AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe]
  refine lt_of_le_of_lt h ?_
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact zpow_lt_one_of_neg₀ hp (by norm_num)

theorem log_factor_sub_weight_log_eq_coboundary {H G1 : Subgroup (padicInertiaSubgroup p)} {c : padicInertiaSubgroup p → ℂ_[p]} {w : ℤ}
    (hG1 : IsOpen (G1 : Set (padicInertiaSubgroup p))) (mem_inertiaSubgroup_of_mem : G1 ≤ H) {μ : ℂ_[p]} (hμ : μ ≠ 0)
    (hrel : ∀ σ ∈ G1, μ * c σ = cyclotomicCharPow p σ w * (σ • μ)) :
    ∃ G' : Subgroup (padicInertiaSubgroup p), IsOpen (G' : Set (padicInertiaSubgroup p)) ∧ G' ≤ H ∧
      ∃ a : ℂ_[p], ∀ σ ∈ G', padicLogPadicComplex p (c σ) -
        (w : ℂ_[p]) * padicLogPadicComplex p (padicIntToPadicComplex p (inertiaCyclotomicCharVal p σ)) = σ • a - a := by
  have hμn : 0 < ‖μ‖ := norm_pos_iff.2 hμ
  obtain ⟨a0, ha0⟩ : ∃ a0 : PadicAlgCl p, dist μ (a0 : ℂ_[p]) < ‖μ‖ :=
    UniformSpace.Completion.denseRange_coe.exists_dist_lt μ hμn
  rw [dist_eq_norm] at ha0
  have hna0 : ‖(a0 : ℂ_[p])‖ = ‖μ‖ := by
    have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := μ) (y := (a0 : ℂ_[p]) - μ)
      (by rw [norm_sub_rev]; exact ha0.ne')
    rw [add_sub_cancel, max_eq_left (by rw [norm_sub_rev]; exact ha0.le)] at h
    exact h
  have ha00 : (a0 : ℂ_[p]) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hna0
    exact hμn.ne hna0
  set ν : ℂ_[p] := μ / a0 with hν
  have hν1 : ‖ν - 1‖ < 1 := by
    have e : ν - 1 = (μ - a0) / a0 := by rw [hν]; field_simp
    rw [e, norm_div, hna0, div_lt_one hμn]
    exact ha0
  refine ⟨G1 ⊓ AbsoluteGrothendieck.HodgeTateRankTwoLattice.Kx.algebraicElementStabilizer a0 ⊓ cyclotomicKerModPow p 1,
    (hG1.inter (AbsoluteGrothendieck.HodgeTateRankTwoLattice.Kx.algebraicElementStabilizer_open a0)).inter (cyclotomicKerModPow_open 1),
    fun σ hσ => mem_inertiaSubgroup_of_mem hσ.1.1, padicLogSeries p ν, fun σ hσ => ?_⟩
  obtain ⟨⟨hσ1, hσa⟩, hσ0⟩ := hσ
  have hfa := AbsoluteGrothendieck.HodgeTateRankTwoLattice.Kx.algebraicElementStabilizer_smul a0 σ hσa
  have hμe : μ = ν * a0 := by rw [hν]; field_simp
  clear_value ν
  have hσμ : σ • μ = σ • ν * a0 := by
    rw [hμe, padicInertia_smul_eq_coe_smul, padicAbsGalois_smul_mul, ← padicInertia_smul_eq_coe_smul, ← padicInertia_smul_eq_coe_smul, hfa]
  have hν0 := ne_zero_of_norm_sub_one_lt_one hν1
  have hσν : ‖σ • ν - 1‖ < 1 := by
    rw [padicInertia_smul_eq_coe_smul, ← galois_smul_one_padicComplex (σ : padicAbsGaloisGroup p), ← padicAbsGalois_smul_sub, norm_padicAbsGalois_smul]
    exact hν1
  have hχ := chi_disc hσ0
  have hc : c σ = (padicIntToPadicComplex p (inertiaCyclotomicCharVal p σ)) ^ w * (σ • ν * ν⁻¹) := by
    have h := hrel σ hσ1
    rw [hσμ, hμe, cyclotomicCharPow_eq_zpow] at h
    have h2 : c σ * ν = (padicIntToPadicComplex p (inertiaCyclotomicCharVal p σ)) ^ w * σ • ν :=
      mul_right_cancel₀ ha00 (by linear_combination h)
    calc c σ = c σ * ν * ν⁻¹ := by field_simp
      _ = _ := by rw [h2]; ring
  obtain ⟨hχw, hlogw⟩ := padicLogSeries_zpow hχ w
  have hs : padicLogSeries p (σ • ν) = σ • padicLogSeries p ν :=
    (smul_padicLogSeries (σ : padicAbsGaloisGroup p) hν1).symm
  unfold padicLogPadicComplex
  rw [hc, LogMul_thm (p := p) _ _ hχw (norm_mul_sub_one_lt_one₂ hσν (norm_inv_sub_one_lt_one hν1)),
    LogMul_thm (p := p) _ _ hσν (norm_inv_sub_one_lt_one hν1), hlogw, rankOneLine_log_inv hν1, hs]
  ring

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
