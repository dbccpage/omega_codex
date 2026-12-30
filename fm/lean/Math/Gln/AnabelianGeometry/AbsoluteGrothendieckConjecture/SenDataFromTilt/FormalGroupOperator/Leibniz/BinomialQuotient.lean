import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Leibniz.DerivationBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.ActionDerivative.FunctionDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem norm_choose_le_norm_sub_one_mul_sq (a : ℤ_[p]) (k : ℕ) (hk : 2 ≤ k) :
    ‖(rankOneBaseCp p).ι (Ring.choose a k)‖ ≤ ‖(rankOneBaseCp p).ι (a - 1)‖ * (k : ℝ) ^ 2 := by
  have h1 := Ring.choose_smul_choose a (k := 2) (n := k) hk
  have h2 := succ_mul_ringChoose_succ a 1
  rw [Ring.choose_one_right] at h2
  have hm : ((2 * Nat.choose k 2 : ℕ) : ℤ_[p]) * Ring.choose a k =
      (a - 1) * a * Ring.choose (a - (2 : ℕ)) (k - 2) := by
    rw [nsmul_eq_mul] at h1
    push_cast at h1 h2 ⊢
    rw [mul_assoc, h1, ← mul_assoc, h2]
  have hm' := congrArg (fun x => ‖(rankOneBaseCp p).ι x‖) hm
  simp only [map_mul, map_natCast, norm_mul] at hm'
  have hne : 2 * Nat.choose k 2 ≠ 0 := by
    have : 0 < Nat.choose k 2 := Nat.choose_pos hk
    omega
  have hinv := inv_norm_natCast_le_self (Cp := ℂ_[p]) padicComplex_norm_prime₄ hne
  have hpos : 0 < ‖((2 * Nat.choose k 2 : ℕ) : ℂ_[p])‖ := by
    rw [norm_pos_iff]; exact_mod_cast hne
  have ha : ‖(rankOneBaseCp p).ι a‖ ≤ 1 := AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.norm_rankOneBaseCp_coe_le_one a
  have hc : ‖(rankOneBaseCp p).ι (Ring.choose (a - (2 : ℕ)) (k - 2))‖ ≤ 1 :=
    AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.norm_rankOneBaseCp_coe_le_one _
  have hkc : ((2 * Nat.choose k 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : 2 * Nat.choose k 2 = k * (k - 1) := by
      rw [Nat.choose_two_right]
      have : 2 ∣ k * (k - 1) := by
        rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
        · exact ⟨j * (k - 1), by rw [hj]; ring⟩
        · refine ⟨k * j, ?_⟩
          rw [hj]; simp; ring
      omega
    rw [this]
    push_cast [Nat.cast_mul]
    have : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hb : ‖(rankOneBaseCp p).ι (Ring.choose a k)‖ ≤
      ‖(rankOneBaseCp p).ι (a - 1)‖ * ‖((2 * Nat.choose k 2 : ℕ) : ℂ_[p])‖⁻¹ := by
    rw [le_mul_inv_iff₀ hpos, mul_comm]
    rw [hm']
    calc ‖(rankOneBaseCp p).ι (a - 1)‖ * ‖(rankOneBaseCp p).ι a‖ *
          ‖(rankOneBaseCp p).ι (Ring.choose (a - (2 : ℕ)) (k - 2))‖
        ≤ ‖(rankOneBaseCp p).ι (a - 1)‖ * 1 * 1 := by gcongr
      _ = _ := by ring
  exact hb.trans (mul_le_mul_of_nonneg_left (hinv.trans hkc) (norm_nonneg _))

theorem coeff_binomial_sub_one_sub_X (a : ℤ_[p]) (k : ℕ) (hk : 2 ≤ k) :
    coeff (Finsupp.single 0 k) (padicBinomialSeries₂ (rankOneBaseCp p).ι a - 1 - X 0 : MvPowerSeries (Fin 1) ℂ_[p]) =
      (rankOneBaseCp p).ι (Ring.choose a k) := by
  rw [map_sub, map_sub, coeff_padicBinomialSeries, coeff_one, coeff_X]
  have h1 : Finsupp.single (0 : Fin 1) k ≠ 0 := by
    rw [Ne, Finsupp.single_eq_zero]; omega
  have h2 : Finsupp.single (0 : Fin 1) k ≠ Finsupp.single 0 1 := by
    intro h
    have := congrArg (fun I : Fin 1 →₀ ℕ => I 0) h
    simp at this
    omega
  simp [h1, h2]

theorem lb_L_coeff (k : ℕ) :
    ‖coeff (Finsupp.single 0 k) ((mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) * mulInvariantDerivation (X 0))‖ ≤
      (k : ℝ) := by
  rw [mulInvariantDerivation_apply, pderiv_X, Pi.single_eq_same, mul_one, mul_add, mul_one, mul_comm _ (X 0),
    map_add]
  have h0 := mulFormalLog_coeff_norm (Cp := ℂ_[p]) padicComplex_norm_prime₄ (Finsupp.single 0 k)
  simp only [Finsupp.single_eq_same] at h0
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h0 ?_)
  rcases k with _ | m
  · rw [coeff_single_zero_X_mul]; simp
  · rw [binomialSeries_coeff_X_mul_succ]
    have h1 := mulFormalLog_coeff_norm (Cp := ℂ_[p]) padicComplex_norm_prime₄ (Finsupp.single 0 m)
    simp only [Finsupp.single_eq_same] at h1
    exact h1.trans (by push_cast; linarith)

theorem lb_coeff_tendsto (I : Fin 1 →₀ ℕ) :
    Tendsto (fun a : ℤ_[p] => coeff I (C ((rankOneBaseCp p).ι (a - 1))⁻¹ *
        (padicBinomialSeries₂ (rankOneBaseCp p).ι a - 1 - X 0 : MvPowerSeries (Fin 1) ℂ_[p])))
      (𝓝[≠] 1) (𝓝 (coeff I ((mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) * mulInvariantDerivation (X 0)))) := by
  refine (AbsoluteGrothendieck.SenOperatorRankOne.BinomialExponentDerivative.tendsto_coeff_binomialSubst_diffQuot p (X 0) I).congr fun a => ?_
  rw [coeff_C_mul, subst_X (AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.hasSubst_complexPadic_binomial_sub_one p a)]

theorem lb_binQ1 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun a : ℤ_[p] => polyradiusGaussNorm (fun _ : Fin 1 => r)
        (C ((rankOneBaseCp p).ι (a - 1))⁻¹ *
          (padicBinomialSeries₂ (rankOneBaseCp p).ι a - 1 - X 0 : MvPowerSeries (Fin 1) ℂ_[p]) -
          (mulFormalLog : MvPowerSeries (Fin 1) ℂ_[p]) * mulInvariantDerivation (X 0)))
      (𝓝[≠] 1) (𝓝 0) := by
  set L : MvPowerSeries (Fin 1) ℂ_[p] := mulFormalLog * mulInvariantDerivation (X 0) with hL
  set D : ℤ_[p] → MvPowerSeries (Fin 1) ℂ_[p] := fun a =>
    C ((rankOneBaseCp p).ι (a - 1))⁻¹ * (padicBinomialSeries₂ (rankOneBaseCp p).ι a - 1 - X 0 : MvPowerSeries (Fin 1) ℂ_[p]) - L
    with hD
  have htail : ∀ a : ℤ_[p], a ≠ 1 → ∀ k, 2 ≤ k →
      ‖coeff (Finsupp.single 0 k) (D a)‖ ≤ 2 * (k : ℝ) ^ 2 := by
    intro a ha k hk
    have hne : (rankOneBaseCp p).ι (a - 1) ≠ 0 := by
      intro h
      apply ha
      have := AbsoluteGrothendieck.SenOperatorRankOne.BinomialExponentDerivative.rankOneBaseCp_iota_injective p (h.trans (map_zero _).symm)
      exact sub_eq_zero.mp this
    show ‖coeff (Finsupp.single 0 k) (C ((rankOneBaseCp p).ι (a - 1))⁻¹ *
      (padicBinomialSeries₂ (rankOneBaseCp p).ι a - 1 - X 0 : MvPowerSeries (Fin 1) ℂ_[p]) - L)‖ ≤ _
    rw [map_sub, coeff_C_mul, coeff_binomial_sub_one_sub_X a k hk]
    refine (norm_sub_le _ _).trans ?_
    have hq : ‖((rankOneBaseCp p).ι (a - 1))⁻¹ * (rankOneBaseCp p).ι (Ring.choose a k)‖ ≤ (k : ℝ) ^ 2 := by
      rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hne)]
      exact norm_choose_le_norm_sub_one_mul_sq a k hk
    have hl := lb_L_coeff (p := p) k
    have hk1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith
    linarith
  have hcoef : ∀ k, Tendsto (fun a => ‖coeff (Finsupp.single 0 k) (D a)‖ * r ^ k) (𝓝[≠] 1)
      (𝓝 0) := by
    intro k
    have h := lb_coeff_tendsto (p := p) (Finsupp.single 0 k)
    have h2 : Tendsto (fun a => coeff (Finsupp.single 0 k) (D a)) (𝓝[≠] 1) (𝓝 0) := by
      have := h.sub_const (coeff (Finsupp.single 0 k) L)
      rw [sub_self] at this
      refine this.congr fun a => ?_
      simp only [hD, map_sub]
    have := (h2.norm).mul_const (r ^ k)
    rw [norm_zero, zero_mul] at this
    exact this
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hT := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hr0.le hr1).const_mul 2
  rw [mul_zero] at hT
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hT.eventually (Iic_mem_nhds (half_pos hε)))
  set K := max N 2 with hK
  have hhead : ∀ᶠ a in 𝓝[≠] (1 : ℤ_[p]), ∀ k ∈ Finset.range K,
      ‖coeff (Finsupp.single 0 k) (D a)‖ * r ^ k ≤ ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro k _
    exact (hcoef k).eventually (Iic_mem_nhds (half_pos hε))
  filter_upwards [hhead, self_mem_nhdsWithin] with a ha hne
  have hbd : polyradiusGaussNorm (fun _ : Fin 1 => r) (D a) ≤ ε / 2 := by
    refine AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_le_of_forall_le (half_pos hε).le fun t => ?_
    rw [lb_prod, finOne_eq_single t]
    simp only [Finsupp.single_eq_same]
    by_cases hk : t 0 < K
    · exact ha (t 0) (Finset.mem_range.2 hk)
    · rw [not_lt] at hk
      have h2k : 2 ≤ t 0 := le_trans (le_max_right _ _) hk
      have hNk : N ≤ t 0 := le_trans (le_max_left _ _) hk
      have := hN (t 0) hNk
      calc ‖coeff (Finsupp.single 0 (t 0)) (D a)‖ * r ^ (t 0)
          ≤ 2 * ((t 0 : ℝ) ^ 2) * r ^ (t 0) :=
            mul_le_mul_of_nonneg_right (htail a hne (t 0) h2k) (pow_nonneg hr0.le _)
        _ = 2 * ((t 0 : ℝ) ^ 2 * r ^ (t 0)) := by ring
        _ ≤ ε / 2 := this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _)]
  linarith

theorem binomialDiffQuotientLimit_holds : binomialDiffQuotientLimit := by
  intro p _ hp3 r hr0 hr1
  exact lb_binQ1 hr0 hr1

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
