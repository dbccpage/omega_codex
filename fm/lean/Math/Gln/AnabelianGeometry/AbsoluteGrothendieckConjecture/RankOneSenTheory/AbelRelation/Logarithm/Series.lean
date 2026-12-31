import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Statement

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology

noncomputable section

def scaledLogCoeff (p : ℕ) [Fact p.Prime] (k : ℕ) : ℚ_[p] :=
  (-1 : ℚ_[p]) ^ k * (p : ℚ_[p]) ^ k / ((k : ℚ_[p]) + 1)

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem inv_le_padic_norm_natCast (n : ℕ) (hn : n ≠ 0) : (n : ℝ)⁻¹ ≤ ‖(n : ℚ_[p])‖ := by
  have hx : (n : ℚ_[p]) ≠ 0 := by exact_mod_cast hn
  rw [Padic.norm_eq_zpow_neg_valuation hx, Padic.valuation_natCast]
  have hd : p ^ padicValNat p n ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) pow_padicValNat_dvd
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [zpow_neg, zpow_natCast]
  apply inv_anti₀ (by positivity)
  exact_mod_cast hd

theorem scaledLogCoeff_norm_le (k : ℕ) : ‖scaledLogCoeff p k‖ ≤ ((k : ℝ) + 1) * ((p : ℝ) ^ k)⁻¹ := by
  have h1 := inv_le_padic_norm_natCast (p := p) (k + 1) (Nat.succ_ne_zero k)
  push_cast at h1
  have hpos : 0 < ‖((k : ℚ_[p]) + 1)‖ := lt_of_lt_of_le (by positivity) h1
  unfold scaledLogCoeff
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Padic.norm_p, div_le_iff₀ hpos, inv_pow]
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  calc ((p : ℝ) ^ k)⁻¹ = ((k : ℝ) + 1) * ((p : ℝ) ^ k)⁻¹ * ((k : ℝ) + 1)⁻¹ := by
        field_simp
    _ ≤ ((k : ℝ) + 1) * ((p : ℝ) ^ k)⁻¹ * ‖((k : ℚ_[p]) + 1)‖ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)

theorem scaledLogCoeff_le_one (k : ℕ) : ‖scaledLogCoeff p k‖ ≤ 1 := by
  refine (scaledLogCoeff_norm_le k).trans ?_
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hlt : k < 2 ^ k := Nat.lt_two_pow_self
  have h2 : k + 1 ≤ p ^ k := le_trans hlt (Nat.pow_le_pow_left hp2 k)
  have h3 : ((k : ℝ) + 1) ≤ (p : ℝ) ^ k := by exact_mod_cast h2
  have hp0 : (0 : ℝ) < (p : ℝ) ^ k := by positivity
  rw [← div_eq_mul_inv, div_le_one hp0]
  exact h3

theorem scaledLogCoeff_tendsto : Tendsto (fun k => ‖scaledLogCoeff p k‖) atTop (𝓝 0) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hr0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hr1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hA := tendsto_self_mul_const_pow_of_lt_one hr0 hr1
  have hB := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hC : Tendsto (fun k : ℕ => ((k : ℝ) + 1) * ((p : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
    have := hA.add hB
    rw [add_zero] at this
    refine this.congr fun k => ?_
    rw [inv_pow]; ring
  exact squeeze_zero (fun k => norm_nonneg _) (fun k => scaledLogCoeff_norm_le k) hC

def scaledLogCoeffInt (p : ℕ) [Fact p.Prime] (k : ℕ) : ℤ_[p] := ⟨scaledLogCoeff p k, scaledLogCoeff_le_one k⟩

theorem scaledLogCoeffInt_coe (k : ℕ) : ((scaledLogCoeffInt p k : ℤ_[p]) : ℚ_[p]) = scaledLogCoeff p k := rfl

theorem norm_coe_padicInt_le_one (x : ℤ_[p]) : ‖(x : ℚ_[p])‖ ≤ 1 := by
  rw [← PadicInt.norm_def]; exact PadicInt.norm_le_one x

def isScaledLog (y ν : padicIntMvPowerSeries p h) : Prop :=
  ∀ I, ((coeff I ν : ℤ_[p]) : ℚ_[p]) =
    ∑' k : ℕ, scaledLogCoeff p k * ((coeff I (y ^ (k + 1)) : ℤ_[p]) : ℚ_[p])

theorem isFrobeniusLog_iff (c ν : padicIntMvPowerSeries p h) :
    isFrobeniusLog p c ν ↔ ∃ y : padicIntMvPowerSeries p h,
      c ^ p = seriesFrobenius p c * (1 + C (p : ℤ_[p]) * y) ∧ isScaledLog y ν := Iff.rfl

theorem summable_scaledLogCoeff_mul_coeff (y : padicIntMvPowerSeries p h) (I : Fin h →₀ ℕ) :
    Summable fun k : ℕ => scaledLogCoeff p k * ((coeff I (y ^ (k + 1)) : ℤ_[p]) : ℚ_[p]) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm (fun k => ?_) (scaledLogCoeff_tendsto (p := p))
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_coe_padicInt_le_one _)

theorem isScaledLog_ex (y : padicIntMvPowerSeries p h) : ∃ ν : padicIntMvPowerSeries p h, isScaledLog y ν := by
  have hle : ∀ I : Fin h →₀ ℕ,
      ‖∑' k : ℕ, scaledLogCoeff p k * ((coeff I (y ^ (k + 1)) : ℤ_[p]) : ℚ_[p])‖ ≤ 1 := fun I =>
    IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun k => by
      rw [norm_mul]
      exact mul_le_one₀ (scaledLogCoeff_le_one k) (norm_nonneg _) (norm_coe_padicInt_le_one _)
  let ν : padicIntMvPowerSeries p h := fun I => ⟨_, hle I⟩
  exact ⟨ν, fun I => rfl⟩

theorem isScaledLog_uniq {y ν ν' : padicIntMvPowerSeries p h} (h1 : isScaledLog y ν) (h2 : isScaledLog y ν') :
    ν = ν' := by
  ext I
  exact Subtype.ext ((h1 I).trans (h2 I).symm)

theorem padicInt_norm_le_zpow_iff_pow_dvd (x : ℤ_[p]) (M : ℕ) :
    ‖x‖ ≤ (p : ℝ) ^ (-(M : ℤ)) ↔ (p : ℤ_[p]) ^ M ∣ x := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]

theorem series_eq_zero_of_forall_pow_dvd {f : padicIntMvPowerSeries p h}
    (hf : ∀ M : ℕ, ∃ w : padicIntMvPowerSeries p h, f = C ((p : ℤ_[p]) ^ M) * w) : f = 0 := by
  ext I
  rw [map_zero]
  have hn : ∀ M : ℕ, ‖coeff I f‖ ≤ (p : ℝ) ^ (-(M : ℤ)) := by
    intro M
    obtain ⟨w, hw⟩ := hf M
    rw [hw, coeff_C_mul, padicInt_norm_le_zpow_iff_pow_dvd]
    exact Dvd.intro _ rfl
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ht : Tendsto (fun M : ℕ => (p : ℝ) ^ (-(M : ℤ))) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
      (inv_lt_one_of_one_lt₀ hp1)
    refine this.congr fun M => ?_
    rw [zpow_neg, zpow_natCast, inv_pow]
  have h0 : ‖coeff I f‖ ≤ 0 := ge_of_tendsto' ht hn
  exact norm_le_zero_iff.1 h0

theorem exists_scaledLogCoeff_tail_le (M : ℕ) : ∃ K0 : ℕ, ∀ k, K0 ≤ k → ‖scaledLogCoeff p k‖ ≤ (p : ℝ) ^ (-(M : ℤ)) := by
  have hp0 : (0 : ℝ) < (p : ℝ) ^ (-(M : ℤ)) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have := (scaledLogCoeff_tendsto (p := p)).eventually (gt_mem_nhds hp0)
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.1 this
  exact ⟨K0, fun k hk => (hK0 k hk).le⟩

def scaledLogPartialSum (p : ℕ) [Fact p.Prime] (K : ℕ) (y : padicIntMvPowerSeries p h) : padicIntMvPowerSeries p h :=
  ∑ k ∈ Finset.range K, C (scaledLogCoeffInt p k) * y ^ (k + 1)

theorem sub_scaledLogPartialSum_dvd_pow {y ν : padicIntMvPowerSeries p h} (hr : isScaledLog y ν) (M K0 : ℕ)
    (hK0 : ∀ k, K0 ≤ k → ‖scaledLogCoeff p k‖ ≤ (p : ℝ) ^ (-(M : ℤ))) (K : ℕ) (hK : K0 ≤ K) :
    ∃ w : padicIntMvPowerSeries p h, ν - scaledLogPartialSum p K y = C ((p : ℤ_[p]) ^ M) * w := by
  have hdiv : ∀ I, ∃ q : ℤ_[p], coeff I (ν - scaledLogPartialSum p K y) = (p : ℤ_[p]) ^ M * q := by
    intro I
    show (p : ℤ_[p]) ^ M ∣ _
    rw [← padicInt_norm_le_zpow_iff_pow_dvd, PadicInt.norm_def]
    have hs := summable_scaledLogCoeff_mul_coeff (p := p) y I
    have e1 : ((coeff I (ν - scaledLogPartialSum p K y) : ℤ_[p]) : ℚ_[p]) =
        ∑' k : ℕ, scaledLogCoeff p (k + K) * ((coeff I (y ^ (k + K + 1)) : ℤ_[p]) : ℚ_[p]) := by
      rw [map_sub, PadicInt.coe_sub, hr I, ← hs.sum_add_tsum_nat_add K, scaledLogPartialSum, map_sum]
      rw [show ((∑ k ∈ Finset.range K, coeff I (C (scaledLogCoeffInt p k) * y ^ (k + 1)) : ℤ_[p]) : ℚ_[p])
          = ∑ k ∈ Finset.range K, scaledLogCoeff p k * ((coeff I (y ^ (k + 1)) : ℤ_[p]) : ℚ_[p]) by
        rw [PadicInt.coe_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [coeff_C_mul, PadicInt.coe_mul, scaledLogCoeffInt_coe]]
      ring
    rw [e1]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k => ?_
    rw [norm_mul]
    have h1 := mul_le_mul (hK0 (k + K) (by omega)) (norm_coe_padicInt_le_one (p := p) (coeff I (y ^ (k + K + 1))))
      (norm_nonneg _) (by positivity)
    rwa [mul_one] at h1
  let w : padicIntMvPowerSeries p h := fun I => (hdiv I).choose
  refine ⟨w, ?_⟩
  ext I
  rw [coeff_C_mul]
  exact (hdiv I).choose_spec

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
