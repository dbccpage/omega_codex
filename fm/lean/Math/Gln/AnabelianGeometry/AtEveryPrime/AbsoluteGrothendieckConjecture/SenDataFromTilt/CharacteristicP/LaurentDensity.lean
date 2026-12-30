import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.LaurentDensity

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP
open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.CyclotomicKernelFixedField₂ AbsoluteGrothendieck.SenDataFromTilt.T1 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
variable (TD : CyclotomicTiltData p Cb)

theorem norm_zpow_sub_zpow_le_of_norm_sub_le {ρ : ℝ} (h0 : 0 < ρ) (hpi : ρ < 1) {a b : Cb} (hb : b ≠ 0) (h : ‖a - b‖ ≤ ρ * ‖b‖) (i : ℤ) :
    ‖a ^ i - b ^ i‖ ≤ ρ * ‖b‖ ^ i := by
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hab : ‖a‖ = ‖b‖ := by
    have h1 : ‖a - b‖ < ‖b‖ := lt_of_le_of_lt h (by nlinarith)
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a - b) (y := b) (ne_of_lt h1)
    rw [sub_add_cancel] at this
    rw [this, max_eq_right h1.le]
  have ha : a ≠ 0 := by rw [← norm_pos_iff, hab]; exact hb0
  have hnat : ∀ n : ℕ, ‖a ^ n - b ^ n‖ ≤ ρ * ‖b‖ ^ n := by
    intro n
    rcases n with _ | n
    · simp [h0.le]
    rw [← geom_sum₂_mul, norm_mul]
    have hs : ‖∑ j ∈ Finset.range (n + 1), a ^ j * b ^ (n + 1 - 1 - j)‖ ≤ ‖b‖ ^ n := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j hj => ?_
      have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [norm_mul, norm_pow, norm_pow, hab, ← pow_add]
      apply le_of_eq; congr 1; omega
    calc ‖∑ j ∈ Finset.range (n + 1), a ^ j * b ^ (n + 1 - 1 - j)‖ * ‖a - b‖
        ≤ ‖b‖ ^ n * (ρ * ‖b‖) := mul_le_mul hs h (norm_nonneg _) (by positivity)
      _ = ρ * ‖b‖ ^ (n + 1) := by ring
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · simpa [zpow_natCast] using hnat n
  · have hbn : b ^ n ≠ 0 := pow_ne_zero _ hb
    have han : a ^ n ≠ 0 := pow_ne_zero _ ha
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_sub_inv han hbn, norm_div, norm_mul,
      norm_pow, norm_pow, hab, norm_sub_rev]
    rw [div_le_iff₀ (by positivity)]
    calc ‖a ^ n - b ^ n‖ ≤ ρ * ‖b‖ ^ n := hnat n
      _ = ρ * ‖b‖ ^ (-(n : ℤ)) * (‖b‖ ^ n * ‖b‖ ^ n) := by
        rw [zpow_neg, zpow_natCast]; field_simp

theorem norm_normFieldUniformizer_zero_le (m : ℕ) (hm : 2 ≤ m) :
    ‖normFieldUniformizer p TD 0‖ ≤ (p : ℝ) ^ (-(1 + 1 / (p : ℝ))) * ‖normFieldUniformizer p TD m‖ := by
  set a := ‖normFieldUniformizer p TD m‖ with ha
  obtain ⟨ha0, ha1⟩ := norm_tiltUniformizer_pos_and_lt_one TD m
  have hp := (Fact.out : p.Prime)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  set q := p ^ m with hq
  have hqp : p ^ 2 ≤ q := Nat.pow_le_pow_right hp.pos hm
  have hq1 : 1 ≤ q := le_trans (pow_pos hp.pos 2) hqp
  have h0 : ‖normFieldUniformizer p TD 0‖ = a ^ q := by rw [ha, ← norm_pow, tiltUniformizer_pow_prime_pow_eq_level_zero]
  rw [h0]
  have hsplit : a ^ q = a ^ (q - 1) * a := by rw [← pow_succ, Nat.sub_add_cancel hq1]
  rw [hsplit]
  refine mul_le_mul_of_nonneg_right ?_ ha0.le
  have hqpos : 0 < q := by omega
  have hkey : (a ^ (q - 1)) ^ q ≤ ((p : ℝ) ^ (-(1 + 1 / (p : ℝ)))) ^ q := by
    rw [← pow_mul, mul_comm, pow_mul]
    have hA : a ^ q = (p : ℝ) ^ (-((p : ℝ) / ((p : ℝ) - 1))) := by
      rw [ha, hq]; exact norm_tiltUniformizer_pow_eq_rpow TD m
    rw [hA, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le hp1.le
    have hq' : (p : ℝ) ^ 2 ≤ (q : ℝ) := by exact_mod_cast hqp
    have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub hq1, Nat.cast_one]
    rw [hcast, neg_mul, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, le_div_iff₀ hpm, show (1 + 1 / (p : ℝ)) * q * (p - 1) = p * q - q / p by field_simp; ring]
    have : (p : ℝ) ≤ q / p := by rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  exact (pow_le_pow_iff_left₀ (pow_nonneg ha0.le _) (by positivity) hqpos.ne').1 hkey

theorem norm_smul_sub_le_of_mem_normFieldLevel (m u : ℕ) (γ : baseGaloisGroup p) (hm : 2 ≤ m) (hχ : cyclotomicCharPadicInt₂ p γ = ((1 + p ^ m * u : ℕ) : ℤ_[p])) : ∀ x ∈ normFieldLevel p TD m, ‖γ • x - x‖ ≤ (p : ℝ) ^ (-(1 + 1 / (p : ℝ))) * ‖x‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hact : ∀ n, γ • TD.eps n = TD.eps n ^ (1 + p ^ m * u) := fun n => TD.eps_act γ n _ hχ
  set f : Cb →+* Cb := MulSemiringAction.toRingHom (baseGaloisGroup p) Cb γ with hf
  have hfx : ∀ x, f x = γ • x := fun x => rfl
  have hfc : Continuous f := em_smul_cont TD γ
  set b := normFieldUniformizer p TD m with hbdef
  set a := f b with hadef
  have hb0 : b ≠ 0 := tiltUniformizer_ne_zero TD m
  have hae : a = TD.eps m ^ (1 + p ^ m * u) - 1 := by
    rw [hadef, hbdef, normFieldUniformizer, map_sub, map_one, hfx, hact]
  have hn0 : ‖TD.eps 0‖ = 1 := preTiltData_norm_eps (toPreTiltData TD) 0
  have hnm : ‖TD.eps m‖ = 1 := preTiltData_norm_eps (toPreTiltData TD) m
  have hab : ‖a - b‖ ≤ (p : ℝ) ^ (-(1 + 1 / (p : ℝ))) * ‖b‖ := by
    have e0 : TD.eps m ^ (p ^ m) = TD.eps 0 := by
      have := em_eps_pow TD 0 m; simpa using this
    have e1 : a - b = TD.eps m * (TD.eps 0 ^ u - 1) := by
      rw [hae, hbdef, normFieldUniformizer, pow_add, pow_one, pow_mul, e0]; ring
    have hg : ‖TD.eps 0 ^ u - 1‖ ≤ ‖normFieldUniformizer p TD 0‖ := by
      rw [← geom_sum_mul, norm_mul, normFieldUniformizer]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
      rw [norm_pow, hn0, one_pow]
    rw [e1, norm_mul, hnm, one_mul]
    exact hg.trans (norm_normFieldUniformizer_zero_le TD m hm)
  have hAbs_norm_pow_four_add_sub_le : ∀ y, isUniformizerLaurentPoly TD m y → ‖f y - y‖ ≤ (p : ℝ) ^ (-(1 + 1 / (p : ℝ))) * ‖y‖ := by
    rintro y ⟨s, c, hc, rfl⟩
    by_cases h0 : ∑ i ∈ s, c i * b ^ i = 0
    · rw [h0, map_zero, sub_zero, norm_zero, mul_zero]
    obtain ⟨i0, -, -, -, -, -, -, -, hnorm, hle⟩ := em_lead (TD := TD) s c hc h0
    obtain ⟨hv0, hv1⟩ := norm_tiltUniformizer_pos_and_lt_one TD m
    rw [map_sum, ← Finset.sum_sub_distrib, hnorm]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [map_mul, map_zpow₀, hfx (c i), em_k_fix TD γ (hc i), ← mul_sub, norm_mul]
    by_cases hci : c i = 0
    · rw [hci, norm_zero, zero_mul]; positivity
    rw [em_k_norm (hc i) hci, one_mul]
    refine (norm_zpow_sub_zpow_le_of_norm_sub_le (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.2 (by positivity))) hb0 hab i).trans ?_
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ hv0 hv1.le (hle i hi hci))
      (by positivity)
  rw [em_Em_eq TD m]
  intro x hx
  have hC : IsClosed {x : Cb | ‖f x - x‖ ≤ (p : ℝ) ^ (-(1 + 1 / (p : ℝ))) * ‖x‖} :=
    isClosed_le ((hfc.sub continuous_id).norm) (continuous_const.mul continuous_norm)
  have hx' : x ∈ closure ((uniformizerLaurentSubring TD m : Subring Cb) : Set Cb) := hx
  exact closure_minimal (fun y hy => hAbs_norm_pow_four_add_sub_le y hy) hC hx'

end

end AbsoluteGrothendieck.SenDataFromTilt.CharP
