import Gln.ArtinConjecture.GaloisFields.LFunctions.ClearingPolynomial.LineBound
set_option autoImplicit false
open Complex Filter Topology
open scoped Classical ComplexConjugate ContDiff
noncomputable section
namespace ArtinGaloisProofs.ClearingSeriesProduct
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.HankelTransformContinuation

def bump (ν : ℝ) : ℂ := ((Real.smoothTransition (ν + 1) - Real.smoothTransition ν : ℝ) : ℂ)

def weightedBump (z : ℂ) (ν : ℝ) : ℂ := bump ν * exp (-z * ν)

theorem bump_smooth : ContDiff ℝ ∞ bump := by
  unfold bump
  exact Complex.ofRealCLM.contDiff.comp ((Real.smoothTransition.contDiff.comp
    (contDiff_id.add contDiff_const)).sub Real.smoothTransition.contDiff)

theorem bump_supp : tsupport bump ⊆ Set.Icc (-1) 1 := by
  refine closure_minimal (fun ν hν => ?_) isClosed_Icc
  by_contra hc
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hc
  apply hν
  rcases hc with h | h
  · simp [bump, Real.smoothTransition.zero_of_nonpos (show ν + 1 ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show ν ≤ 0 by linarith)]
  · simp [bump, Real.smoothTransition.one_of_one_le (show 1 ≤ ν + 1 by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ ν by linarith)]

theorem bump_zero {ν : ℝ} (h : ν < -1 ∨ 1 < ν) : bump ν = 0 := by
  by_contra hc
  have := bump_supp (subset_tsupport _ hc)
  rcases h with h | h <;> linarith [this.1, this.2]

theorem bump_le (ν : ℝ) : ‖bump ν‖ ≤ 1 := by
  rw [bump, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [Real.smoothTransition.nonneg ν, Real.smoothTransition.le_one ν,
    Real.smoothTransition.nonneg (ν + 1), Real.smoothTransition.le_one (ν + 1)]

theorem bump_sum {L : ℝ} (hL : 0 ≤ L) : HasSum (fun j : ℕ => bump (L - j)) 1 ∧
    Summable (fun j : ℕ => ‖bump (L - j)‖) ∧ ∑' j : ℕ, ‖bump (L - j)‖ ≤ 2 := by
  have h1 := Nat.floor_le hL
  have h2 := Nat.lt_floor_add_one L
  have hz : ∀ j : ℕ, j ∉ ({⌊L⌋₊, ⌊L⌋₊ + 1} : Finset ℕ) → bump (L - j) = 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases (by omega : j + 1 ≤ ⌊L⌋₊ ∨ ⌊L⌋₊ + 2 ≤ j) with h | h
    · have h' : (j : ℝ) + 1 ≤ (⌊L⌋₊ : ℝ) := by exact_mod_cast h
      simp [bump, Real.smoothTransition.one_of_one_le (show 1 ≤ L - j by linarith),
        Real.smoothTransition.one_of_one_le (show 1 ≤ L - j + 1 by linarith)]
    · have h' : (⌊L⌋₊ : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast h
      exact bump_zero (Or.inl (by linarith))
  refine ⟨?_, summable_of_ne_finset_zero fun j hj => by rw [hz j hj, norm_zero], ?_⟩
  · have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) hz
    convert h using 1
    rw [Finset.sum_pair (by omega), bump, bump]
    push_cast
    rw [show L - ((⌊L⌋₊ : ℝ) + 1) + 1 = L - (⌊L⌋₊ : ℝ) by ring,
      Real.smoothTransition.one_of_one_le (show 1 ≤ L - (⌊L⌋₊ : ℝ) + 1 by linarith),
      Real.smoothTransition.zero_of_nonpos (show L - ((⌊L⌋₊ : ℝ) + 1) ≤ 0 by linarith)]
    simp
  · rw [tsum_eq_sum (s := {⌊L⌋₊, ⌊L⌋₊ + 1}) fun j hj => by rw [hz j hj, norm_zero],
      Finset.sum_pair (by omega)]
    linarith [bump_le (L - (⌊L⌋₊ : ℕ)), bump_le (L - ((⌊L⌋₊ + 1 : ℕ) : ℕ))]

theorem deriv_bd : ∀ (k : ℕ) (f : ℝ → ℂ), ContDiff ℝ ∞ f → tsupport f ⊆ Set.Icc (-1) 1 →
    ∃ M, 0 ≤ M ∧ ∀ z : ℂ, |z.re| ≤ 2 → ∀ ν : ℝ,
      ‖iteratedDeriv k (fun t : ℝ => f t * exp (-z * t)) ν‖ ≤ M * (1 + ‖z‖) ^ k := by
  intro k
  induction k with
  | zero =>
    intro f hf hs
    have hc : HasCompactSupport f := IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport f) hs
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf.continuous
    refine ⟨C * Real.exp 2, mul_nonneg ((norm_nonneg _).trans (hC 0)) (Real.exp_nonneg _), fun z hz ν => ?_⟩
    rw [iteratedDeriv_zero, pow_zero, mul_one, norm_mul]
    by_cases h : f ν = 0
    · rw [h, norm_zero, zero_mul]; exact mul_nonneg ((norm_nonneg _).trans (hC 0)) (Real.exp_nonneg _)
    have hν := hs (subset_tsupport f h)
    refine mul_le_mul (hC ν) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hC 0))
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have h' : |z.re| * |ν| ≤ 2 * 1 := mul_le_mul hz (abs_le.2 hν) (abs_nonneg _) two_pos.le
    rw [← abs_mul] at h'
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
    linarith [neg_abs_le (z.re * ν)]
  | succ k ih =>
    intro f hf hs
    obtain ⟨M, hM0, hM⟩ := ih f hf hs
    obtain ⟨M', hM'0, hM'⟩ := ih (deriv f) (contDiff_infty_iff_deriv.1 hf).2 ((tsupport_deriv_subset).trans hs)
    refine ⟨M + M', by linarith, fun z hz ν => ?_⟩
    have he : ContDiff ℝ ∞ fun t : ℝ => exp (-z * t) :=
      (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
    have hd : deriv (fun t : ℝ => f t * exp (-z * t)) =
        fun t : ℝ => deriv f t * exp (-z * t) + -z * (f t * exp (-z * t)) := by
      funext t
      have h1 : HasDerivAt f (deriv f t) t := (hf.differentiable (by simp)).differentiableAt.hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => exp (-z * s)) (exp (-z * t) * -z) t := by
        simpa using (((hasDerivAt_id (t : ℂ)).const_mul (-z)).cexp).comp_ofReal
      rw [(h1.fun_mul h2).deriv]
      ring
    have hk : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    rw [iteratedDeriv_succ', hd, iteratedDeriv_fun_add
      ((((contDiff_infty_iff_deriv.1 hf).2.mul he).of_le hk).contDiffAt)
      (((contDiff_const.mul (hf.mul he)).of_le hk).contDiffAt), iteratedDeriv_const_mul_field]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_neg, pow_succ]
    have h0 : 0 ≤ (1 + ‖z‖) ^ k := by positivity
    nlinarith [hM z hz ν, hM' z hz ν, norm_nonneg z, mul_le_mul_of_nonneg_left (hM z hz ν) (norm_nonneg z),
      mul_nonneg hM0 h0, mul_nonneg (mul_nonneg hM'0 h0) (norm_nonneg z)]

theorem weightedBump_test (r : ℕ) : ∃ M, 0 ≤ M ∧ ∀ z : ℂ, |z.re| ≤ 2 → Test 1 r (M * (1 + ‖z‖) ^ r) (weightedBump z) := by
  choose M hM0 hM using fun k => deriv_bd k bump bump_smooth bump_supp
  refine ⟨∑ k ∈ Finset.range (r + 1), M k, Finset.sum_nonneg fun k _ => hM0 k, fun z hz => ⟨?_, ?_, fun k hk ν => ?_⟩⟩
  · exact (bump_smooth.of_le (by exact_mod_cast le_top)).mul (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  · refine le_trans (closure_mono ?_) bump_supp
    intro ν hν e
    exact hν (by simp [weightedBump, e])
  · refine (hM k z hz ν).trans (mul_le_mul ?_ (pow_le_pow_right₀ (by linarith [norm_nonneg z]) hk) (by positivity)
      (Finset.sum_nonneg fun k _ => hM0 k))
    exact Finset.single_le_sum (fun k _ => hM0 k) (Finset.mem_range.2 (by omega))

variable {B : Base}

theorem weightedBump_le (z : ℂ) (ν : ℝ) (h : weightedBump z ν ≠ 0) : ν ≤ 1 := by
  by_contra hc
  exact h (by simp [weightedBump, bump_zero (Or.inr (not_le.1 hc))])

theorem series (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (a a' : B.P → ℂ) (z : ℂ)
    (hs : Summable fun p => ‖sh (cc a a') z p‖) :
    Summable (fun j : ℕ => ‖SmoothedCoefficientSum a a' (weightedBump z) j * exp (-z) ^ j‖) ∧
    HasSum (fun j : ℕ => SmoothedCoefficientSum a a' (weightedBump z) j * exp (-z) ^ j) (D (sh a z) (st a')) := by
  obtain ⟨h1, h2⟩ := expand hM hB a a' z hs
  let c : (B.P →₀ ℕ) → ℂ := fun μ => mono (cc a a') μ / (fact μ : ℂ) * (len μ : ℂ) ^ (-z)
  let T : (B.P →₀ ℕ) × ℕ → ℂ := fun x => c x.1 * bump (Real.log (len x.1) - x.2)
  have hL : ∀ μ : B.P →₀ ℕ, 0 ≤ Real.log (len μ) := fun μ => Real.log_nonneg (len_one hM hB μ)
  have hN : Summable fun x => ‖T x‖ := by
    refine (summable_prod_of_nonneg fun x => norm_nonneg _).2 ⟨fun μ => ?_, ?_⟩
    · simp only [T, norm_mul]
      exact (bump_sum (hL μ)).2.1.mul_left _
    · refine Summable.of_nonneg_of_le (fun μ => tsum_nonneg fun j => norm_nonneg _) (fun μ => ?_)
        (h2.summable.mul_right 2)
      show (∑' j : ℕ, ‖c μ * bump (Real.log (len μ) - j)‖) ≤ ‖c μ‖ * 2
      rw [tsum_congr fun j : ℕ => norm_mul (c μ) _, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (bump_sum (hL μ)).2.2 (norm_nonneg (c μ))
  have hceq : ∀ μ, c μ = mono (cc a a') μ / (fact μ : ℂ) * (len μ : ℂ) ^ (-z) := fun _ => rfl
  have h1c : HasSum c (D (sh a z) (st a')) := h1
  clear_value c
  have hS : Summable T := Summable.of_norm hN
  have hD : HasSum T (D (sh a z) (st a')) := by
    have h := hS.hasSum.prod_fiberwise (g := c) fun μ => by
      simpa [T] using (bump_sum (hL μ)).1.mul_left (c μ)
    rw [h1c.unique h]
    exact hS.hasSum
  have hcd : ∀ μ, c μ = mono (cc a a') μ / (fact μ : ℂ) * (len μ : ℂ) ^ (-z) := hceq
  have hTdef : ∀ μ (j : ℕ), T (μ, j) = c μ * bump (Real.log (len μ) - j) := fun _ _ => rfl
  clear_value T
  have exists_place_above₆ : ∀ j : ℕ, HasSum (fun μ => T (μ, j)) (SmoothedCoefficientSum a a' (weightedBump z) j * exp (-z) ^ j) := by
    intro j
    rw [Fs_eq_sum hM hB a a' _ 1 j (weightedBump_le z), Finset.sum_mul]
    have e : ∀ μ : B.P →₀ ℕ, T (μ, j) =
        mono (cc a a') μ / (fact μ : ℂ) * weightedBump z (Real.log (len μ) - j) * exp (-z) ^ j := by
      intro μ
      have hl : (0 : ℝ) < len μ := lt_of_lt_of_le one_pos (len_one hM hB μ)
      have hl' : (len μ : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
      simp only [hTdef, hcd, weightedBump, Complex.cpow_def_of_ne_zero hl', ← Complex.natCast_log, ← Complex.exp_nat_mul]
      rw [show (exp ((Real.log (len μ) : ℂ) * -z)) =
        exp (-z * ((Real.log (len μ) - j : ℝ) : ℂ)) * exp ((j : ℂ) * -z) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]
      ring
    simp only [e]
    refine hasSum_sum_of_ne_finset_zero fun μ hμ => ?_
    have : weightedBump z (Real.log (len μ) - j) = 0 := by
      by_contra hc
      apply hμ
      rw [Set.Finite.mem_toFinset]
      show (len μ : ℝ) ≤ _
      rw [← Real.exp_log (lt_of_lt_of_le one_pos (len_one hM hB μ))]
      exact Real.exp_le_exp.2 (by linarith [weightedBump_le z _ hc])
    simp [this]
  have hD' : HasSum (fun x : ℕ × (B.P →₀ ℕ) => T (x.2, x.1)) (D (sh a z) (st a')) :=
    ((Equiv.prodComm ℕ (B.P →₀ ℕ)).hasSum_iff (f := T)).2 hD
  refine ⟨?_, hD'.prod_fiberwise exists_place_above₆⟩
  have hN' : Summable fun x : ℕ × (B.P →₀ ℕ) => ‖T (x.2, x.1)‖ :=
    ((Equiv.prodComm ℕ (B.P →₀ ℕ)).summable_iff (f := fun x => ‖T x‖)).2 hN
  refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) hN'.prod
  rw [← (exists_place_above₆ j).tsum_eq]
  exact norm_tsum_le_tsum_norm (hN'.prod_factor j)

theorem pmul_series (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (a a' : B.P → ℂ) (p : Polynomial ℂ) (z : ℂ)
    (hs : Summable fun p => ‖sh (cc a a') z p‖) :
    ∑' j : ℕ, pmul p (fun i => SmoothedCoefficientSum a a' (weightedBump z) i) j * exp (-z) ^ j =
      p.eval (exp (-z)) * D (sh a z) (st a') := by
  obtain ⟨h1, h2⟩ := series hM hB a a' z hs
  have h0 : ∀ k ∉ Finset.range (p.natDegree + 1), p.coeff k * exp (-z) ^ k = 0 := fun k hk => by
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hk), zero_mul]
  rw [Polynomial.eval_eq_sum_range, ← tsum_eq_sum (L := SummationFilter.unconditional ℕ) h0, ← h2.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (summable_of_ne_finset_zero fun k hk => by
      rw [h0 k hk, norm_zero]) h1]
  refine tsum_congr fun j => ?_
  rw [pmul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have : k + (j - k) = j := Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  conv_lhs => rw [← this, pow_add, Nat.add_sub_cancel_left]
  ring

theorem last (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hC : ClearsIndep) : ArtinGalois.HankelTransformContinuation.Last := by
  intro B R r Y S γ K p hB hY hγ hp0 hF
  have hne : p.reverse ≠ 0 := by
    intro h
    rw [Polynomial.reverse_eq_zero] at h
    simp [h] at hp0
  let δ : ℝ := min (γ / 2) 1
  have hδ : 0 < δ := lt_min (by linarith) one_pos
  suffices hcl : ClearsS S p.reverse (δ / 2) ((r + 1 : ℕ) : ℝ) (Yφ B) Y from
    (hC B R (Yφ B) Y hB (Or.inr rfl) hY p.reverse S (δ / 2) _ hne (by linarith) hcl).1
  obtain ⟨M, hM0, hT⟩ := weightedBump_test r
  obtain ⟨hax, hc1, -, hsum⟩ := hB
  let q : ℝ := Real.exp (-(γ / 2))
  have hq : Summable fun j : ℕ => q ^ j :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.2 (by linarith))
  have hq0 : 0 ≤ ∑' j : ℕ, q ^ j := tsum_nonneg fun j => pow_nonneg (Real.exp_nonneg _) _
  let n := p.natDegree
  refine ⟨Real.exp n * (|K| * M * ∑' j : ℕ, q ^ j), ?_⟩
  intro ψ₀ hψ₀ ψ hψ
  obtain rfl : ψ₀ = none := hψ₀
  have hcd : 1 ≤ cd B ψ := by
    cases ψ
    · exact le_rfl
    · exact hc1 _
  let F : ℂ → ℕ → ℂ := fun z i => SmoothedCoefficientSum (off S B.φ) (off S (dt B ψ)) (weightedBump z) i
  let t : ℕ → ℂ → ℂ := fun j z => pmul p (F z) j * exp (-z) ^ j
  let U : Set ℂ := {z | -δ < z.re ∧ z.re < 2}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  have hbd : ∀ z ∈ U, ∀ j, ‖t j z‖ ≤ |K| * M * (cd B ψ * (1 + ‖z‖) ^ r) * q ^ j := by
    intro z hz j
    have hre : |z.re| ≤ 2 := abs_le.2 ⟨by linarith [hz.1, min_le_right (γ / 2) 1], hz.2.le⟩
    have h := hF ψ hψ (weightedBump z) _ j (hT z hre)
    have hb : 0 ≤ cd B ψ * (M * (1 + ‖z‖) ^ r) := mul_nonneg (by linarith) (by positivity)
    simp only [t, norm_mul, norm_pow, Complex.norm_exp, Complex.neg_re]
    calc _ ≤ |K| * Real.exp (-γ * j) * (cd B ψ * (M * (1 + ‖z‖) ^ r)) * Real.exp (γ / 2) ^ j := by
          refine mul_le_mul (h.trans ?_) (pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_le_exp.2 ?_) _)
            (by positivity) (mul_nonneg (by positivity) hb)
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_nonneg _)) hb
          · linarith [hz.1, min_le_left (γ / 2) 1]
      _ = _ := by
          simp only [q, ← Real.exp_nat_mul]
          rw [show (j : ℝ) * -(γ / 2) = -γ * j + j * (γ / 2) by ring, Real.exp_add]
          ring
  have hd : ∀ j, Differentiable ℂ (t j) := by
    intro j
    simp only [t, pmul, F, Fs_eq_sum hM hax _ _ (weightedBump _) 1 _ (weightedBump_le _), weightedBump]
    fun_prop
  have han : AnalyticOnNhd ℂ (fun z => ∑' j, t j z) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    let V := U ∩ Metric.ball 0 (‖z‖ + 1)
    have hV : IsOpen V := hUo.inter Metric.isOpen_ball
    have hzV : z ∈ V := ⟨hz, by simp⟩
    have h := Complex.differentiableOn_tsum_of_summable_norm
      (hq.mul_left (|K| * M * (cd B ψ * (1 + (‖z‖ + 1)) ^ r))) (fun j => (hd j).differentiableOn) hV
      (fun j w hw => (hbd w hw.1 j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by linarith [mem_ball_zero_iff.1 hw.2]) r) (by linarith)) (by positivity))
        (pow_nonneg (Real.exp_nonneg _) _)))
    exact (h.differentiableAt (hV.mem_nhds hzV)).differentiableWithinAt
  refine ⟨fun z => exp (n * z) * ∑' j, t j z, fun z hz => ?_, fun z h1 h2 => ?_, fun z h1 h2 => ?_⟩
  · exact (analyticAt_const.mul analyticAt_id).cexp.mul (han z ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  · have hs : ∀ ψ' ∈ BoundedRankForms B R ∪ Yφ B, Summable fun p => ‖sh (off S (dt B ψ')) ((z.re / 2 : ℝ) : ℂ) p‖ ^ 2 :=
      fun ψ' h' => summable_norm_sq_sh_off _ _ _ (hsum ψ' h' _ (by linarith))
    have hmem : ψ ∈ BoundedRankForms B R ∪ Yφ B := by
      rcases hY with rfl | rfl
      · exact Or.inl hψ
      · exact Or.inr hψ
    show exp (n * z) * ∑' j, t j z = _
    rw [show (∑' j, t j z) = _ from pmul_series hM hax (off S B.φ) (off S (dt B ψ)) p z
      (summable_and_two_mul_tsum_norm_shift_le hax _ _ z (hs none (Or.inr rfl)) (hs ψ hmem)).1, ← mul_assoc]
    congr 1
    let _inv : Invertible (exp (-z)) := invertibleOfNonzero (Complex.exp_ne_zero _)
    have e := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) (exp (-z)) p
    rw [invOf_eq_inv, ← Complex.exp_neg, neg_neg] at e
    simp only [Polynomial.eval₂_id] at e
    rw [← e, ← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add]
    simp [n]
  · show ‖exp (n * z) * ∑' j, t j z‖ ≤ _
    have hzU : z ∈ U := ⟨by linarith, by linarith⟩
    have h3 := tsum_of_norm_bounded (hq.hasSum.mul_left _) (hbd z hzU)
    have h4 : cd B ψ * (1 + ‖z‖) ^ r ≤ (cd B none * cd B ψ * (1 + ‖z‖)) ^ ((r + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, show cd B none = 1 from rfl, one_mul, mul_pow]
      exact mul_le_mul (le_self_pow₀ hcd (Nat.succ_ne_zero r))
        (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (Nat.le_succ r)) (by positivity)
        (pow_nonneg (by linarith) _)
    rw [norm_mul, mul_assoc (Real.exp n)]
    refine mul_le_mul ?_ (h3.trans ?_) (norm_nonneg _) (Real.exp_nonneg _)
    · rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ?_
      simpa using mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    · calc _ = |K| * M * (∑' j : ℕ, q ^ j) * (cd B ψ * (1 + ‖z‖) ^ r) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg (abs_nonneg _) hM0) hq0)

end ArtinGaloisProofs.ClearingSeriesProduct
