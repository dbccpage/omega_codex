import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Powers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.DensePowers

namespace AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

theorem hasOperatorNormLe_op_sub_one (U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)) (b : ℤ_[p]) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) : hasOperatorNormLe p r 1 (cocycleOperator p U b - 1) := by
  have h := hasOperatorNormLe_sub hr0 (hasOperatorNormLe_op U b r hr0 hr1) (hasOperatorNormLe_one r)
  rwa [max_self] at h

theorem gam_of_norm {m : ℕ} {a : ℤ_[p]} (h : ‖a - 1‖ ≤ ((p : ℝ) ^ m)⁻¹) :
    isOneModPow p m a := by
  have h' : ‖a - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by rwa [zpow_neg, zpow_natCast]
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton] at h'
  exact h'

theorem norm_of_gam {m : ℕ} {a : ℤ_[p]} (h : isOneModPow p m a) :
    ‖a - 1‖ ≤ ((p : ℝ) ^ m)⁻¹ := by
  have h' : a - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ m} := Ideal.mem_span_singleton.mpr h
  rw [← PadicInt.norm_le_pow_iff_mem_span_pow, zpow_neg, zpow_natCast] at h'
  exact h'

theorem cocycleDiffQuotOperator_cont (hcont : cocycleOperatorTendstoOne) {m0 : ℕ}
    {U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)} (hG : isGammaModuleCocycle p R m0 U) (r : ℝ)
    (hr0 : (p : ℝ)⁻¹ ≤ r) (hr1 : r < 1) (b : ℤ_[p]) (hb : isOneModPow p m0 b) (hb1 : b ≠ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ c : ℤ_[p], ‖c - b‖ ≤ η →
      hasOperatorNormLe p r ε (cocycleDiffQuotOperator p U b - cocycleDiffQuotOperator p U c) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hr : 0 ≤ r := le_trans (by positivity) hr0
  have hm0 : 1 ≤ m0 := hG.1
  set u := ‖b - 1‖ with hu
  have hu0 : 0 < u := norm_pos_iff.mpr (sub_ne_zero.mpr hb1)
  have hu1 : u < 1 := by
    refine lt_of_le_of_lt (norm_of_gam hb) ?_
    refine inv_lt_one_of_one_lt₀ (one_lt_pow₀ ?_ (by omega))
    exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨δ1, hδ1, hδ1'⟩ := Metric.eventually_nhds_iff.mp
    (hcont p R m0 U hG r hr0 hr1 (ε * u) (mul_pos hε hu0))
  set η := min (min (δ1 / 2) (u / 2)) (min (ε * u ^ 2) ((p : ℝ) ^ m0)⁻¹) with hη
  have hη0 : 0 < η := by positivity
  refine ⟨η, hη0, fun c hc => ?_⟩
  have hcη1 : ‖c - b‖ ≤ δ1 / 2 := hc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcη2 : ‖c - b‖ ≤ u / 2 := hc.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcη3 : ‖c - b‖ ≤ ε * u ^ 2 := hc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcη4 : ‖c - b‖ ≤ ((p : ℝ) ^ m0)⁻¹ := hc.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc1 : u ≤ ‖c - 1‖ := by
    have h := IsUltrametricDist.norm_add_le_max (b - c) (c - 1)
    rw [show b - c + (c - 1) = b - 1 by ring, norm_sub_rev b c] at h
    rcases le_max_iff.mp h with h' | h'
    · linarith
    · exact h'
  have hc1' : 0 < ‖c - 1‖ := lt_of_lt_of_le hu0 hc1
  have hcn : ‖c‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one c) ?_
    have h := IsUltrametricDist.norm_add_le_max c (1 - c)
    rw [show c + (1 - c) = 1 by ring, norm_one] at h
    have h2 : ‖1 - c‖ < 1 := by
      rw [norm_sub_rev]
      have h3 := IsUltrametricDist.norm_add_le_max (c - b) (b - 1)
      rw [show c - b + (b - 1) = c - 1 by ring] at h3
      exact lt_of_le_of_lt h3 (max_lt (by linarith) hu1)
    rcases le_max_iff.mp h with h' | h'
    · exact h'
    · linarith
  obtain ⟨w, hw⟩ : IsUnit c := PadicInt.isUnit_iff.mpr hcn
  set e : ℤ_[p] := ((w⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * b with he
  have hce : c * e = b := by
    rw [he, ← hw, Units.mul_inv_cancel_left]
  have hinvn : ‖((w⁻¹ : ℤ_[p]ˣ) : ℤ_[p])‖ = 1 :=
    PadicInt.isUnit_iff.mp (Units.isUnit _)
  have he1 : ‖e - 1‖ = ‖c - b‖ := by
    have : e - 1 = ((w⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (b - c) := by
      rw [he, mul_sub, ← hw, Units.inv_mul]
    rw [this, norm_mul, hinvn, one_mul, norm_sub_rev]
  have hcG : isOneModPow p m0 c := by
    refine gam_of_norm ?_
    have h := IsUltrametricDist.norm_add_le_max (c - b) (b - 1)
    rw [show c - b + (b - 1) = c - 1 by ring] at h
    exact h.trans (max_le hcη4 (norm_of_gam hb))
  have heG : isOneModPow p m0 e := gam_of_norm (by rw [he1]; exact hcη4)
  have hedist : dist e 1 < δ1 := by
    rw [dist_eq_norm, he1]; linarith
  have hBe := hδ1' hedist heG
  have hop : cocycleOperator p U b = cocycleOperator p U c * cocycleOperator p U e := by
    rw [← hce]; exact cocycleOperator_mul hG c e hcG heG
  set β : ℂ_[p] := (rankOneBaseCp p).ι (b - 1) with hβ
  set γ : ℂ_[p] := (rankOneBaseCp p).ι (c - 1) with hγ
  have hβn : ‖β‖ = u := iota_norm _
  have hγn : ‖γ‖ = ‖c - 1‖ := iota_norm _
  have hβ0 : β ≠ 0 := by rw [← norm_ne_zero_iff, hβn]; exact hu0.ne'
  have hγ0 : γ ≠ 0 := by rw [← norm_ne_zero_iff, hγn]; exact hc1'.ne'
  have hid : cocycleDiffQuotOperator p U b - cocycleDiffQuotOperator p U c =
      β⁻¹ • (cocycleOperator p U c * (cocycleOperator p U e - 1)) + (β⁻¹ - γ⁻¹) • (cocycleOperator p U c - 1) := by
    rw [cocycleDiffQuotOperator, cocycleDiffQuotOperator, ← hβ, ← hγ, hop, mul_sub, mul_one, sub_smul]
    simp only [smul_sub]
    abel
  rw [hid]
  have h1 : hasOperatorNormLe p r (‖β⁻¹‖ * (1 * (ε * u))) (β⁻¹ • (cocycleOperator p U c * (cocycleOperator p U e - 1))) :=
    hasOperatorNormLe_smul _ (hasOperatorNormLe_mul zero_le_one (hasOperatorNormLe_op U c r hr hr1) hBe)
  have h2 : hasOperatorNormLe p r (‖β⁻¹ - γ⁻¹‖ * 1) ((β⁻¹ - γ⁻¹) • (cocycleOperator p U c - 1)) :=
    hasOperatorNormLe_smul _ (hasOperatorNormLe_op_sub_one U c r hr hr1)
  refine hasOperatorNormLe_mono (hasOperatorNormLe_add hr h1 h2) (max_le ?_ ?_)
  · rw [norm_inv, hβn, one_mul, ← mul_assoc, mul_comm u⁻¹ ε, mul_assoc, inv_mul_cancel₀ hu0.ne',
      mul_one]
  · have e3 : β⁻¹ - γ⁻¹ = (γ - β) / (β * γ) := by field_simp
    rw [mul_one, e3, norm_div, norm_mul, hβn, hγn, hγ, hβ, ← map_sub, iota_norm,
      show c - 1 - (b - 1) = c - b by ring]
    rw [div_le_iff₀ (by positivity)]
    calc ‖c - b‖ ≤ ε * u ^ 2 := hcη3
      _ = ε * (u * u) := by ring
      _ ≤ ε * (u * ‖c - 1‖) := by gcongr

end

end AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients
