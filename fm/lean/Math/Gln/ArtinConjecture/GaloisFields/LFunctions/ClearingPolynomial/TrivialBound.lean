import Gln.ArtinConjecture.GaloisFields.LFunctions.ClearingPolynomial.LineBound
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open Complex Filter Topology
open scoped Classical ComplexConjugate ContDiff
noncomputable section
namespace ArtinGaloisProofs.ClearingSeriesProduct
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.HankelTransformContinuation

variable {B : Base}

theorem test_nonneg {H : ℝ} {r : ℕ} {b : ℝ} {η : ℝ → ℂ} (h : Test H r b η) : 0 ≤ b :=
  (norm_nonneg _).trans (h.2.2 0 (Nat.zero_le _) 0)

theorem test_supp {H : ℝ} {r : ℕ} {b : ℝ} {η : ℝ → ℂ} (h : Test H r b η) (ν : ℝ) (hν : η ν ≠ 0) : ν ≤ H :=
  (h.2.1 (subset_tsupport η hν)).2

theorem test_bd {H : ℝ} {r : ℕ} {b : ℝ} {η : ℝ → ℂ} (h : Test H r b η) (ν : ℝ) : ‖η ν‖ ≤ b := by
  simpa using h.2.2 0 (Nat.zero_le _) ν

theorem test_unit {H : ℝ} {r : ℕ} {b : ℝ} {η : ℝ → ℂ} (h : Test H r b η) :
    Test H r 1 (fun ν => (b : ℂ)⁻¹ * η ν) ∧ (fun ν => (b : ℂ) * ((b : ℂ)⁻¹ * η ν)) = η := by
  refine ⟨⟨contDiff_const.mul h.1, ?_, fun k hk ν => ?_⟩, funext fun ν => ?_⟩
  · refine le_trans (closure_mono ?_) h.2.1
    intro ν hν
    exact fun e => hν (by simp [e])
  · rw [iteratedDeriv_const_mul_field, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (test_nonneg h), inv_mul_eq_div]
    exact div_le_one_of_le₀ (h.2.2 k hk ν) (test_nonneg h)
  · rcases eq_or_ne b 0 with rfl | hb
    · simp [norm_le_zero_iff.1 (test_bd h ν)]
    · have : (b : ℂ) ≠ 0 := by exact_mod_cast hb
      field_simp

theorem ss_mul_eq_prod_mul (S : Finset B.V) (vdm : Bool) (h : ℕ) (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ)
    (s : Fin h → ℂ) (j : ℤ) :
    ss S vdm h ψ (fun a ν => s a * η a ν) j = (∏ a, s a) * ss S vdm h ψ η j := by
  unfold ss
  cases vdm
  · simp [Fs_smul, Finset.prod_mul_distrib]
  · simp only [if_true, Fs_smul]
    exact Matrix.det_mul_column s _

theorem norm_le_factorial_mul_prod (S : Finset B.V) (vdm : Bool) (h : ℕ) (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ)
    (v : Fin h → ℝ) (j : ℕ)
    (hv : ∀ (a : Fin h) (n : ℕ), j ≤ n → n ≤ j + h → ‖SmoothedCoefficientSum (off S B.φ) (off S (dt B (ψ a))) (η a) n‖ ≤ v a) :
    ‖ss S vdm h ψ η j‖ ≤ h.factorial * ∏ a, v a := by
  have h0 : ∀ a, 0 ≤ v a := fun a => (norm_nonneg _).trans (hv a j le_rfl (Nat.le_add_right _ _))
  have h1 : (1 : ℝ) ≤ h.factorial := by exact_mod_cast h.factorial_pos
  unfold ss
  cases vdm
  · simp only [Bool.false_eq_true, if_false, norm_prod, Int.cast_natCast]
    exact (Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => hv a j le_rfl (Nat.le_add_right _ _)).trans
      (le_mul_of_one_le_left (Finset.prod_nonneg fun a _ => h0 a) h1)
  · simp only [if_true, Matrix.det_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (∏ a, v a) fun σ _ => ?_).trans_eq ?_)
    · rw [← Equiv.prod_comp σ v]
      refine le_trans (le_of_eq ?_) (Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ =>
        hv (σ a) (j + a) (Nat.le_add_right _ _) (by omega))
      rw [← norm_prod]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
    · simp [Fintype.card_perm, nsmul_eq_mul]

theorem trivial_bound (c : Consts) (W : TowerWithFamilies B) (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hW : W.Ax c) (Y : Set (Option B.Form))
    (hY : IsFormClass₂ B c.R Y) (H : ℝ) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, 0 ≤ K ∧ ∀ ψ ∈ Y, ∀ η b (j : ℕ), Test H r b η →
      ‖SmoothedCoefficientSum (off W.S B.φ) (off W.S (dt B ψ)) η j‖ ≤ K * (cd B ψ * Real.exp j) ^ ε * b := by
  obtain ⟨-, hc1, -, hsum⟩ := ArtinGaloisProofs.ClearingLinearPolynomial.baseOK_of_ax c W hW
  obtain ⟨T₀, hT₀⟩ := hW.a4.b43 1 ε hε
  have hev : ∀ᶠ T : ℝ in atTop, T₀ ≤ T ∧ 1 ≤ T ∧ Real.log T ^ (-10 : ℝ) ≤ ε / 2 :=
    (eventually_ge_atTop T₀).and ((eventually_ge_atTop 1).and
      (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 10)).comp Real.tendsto_log_atTop).eventually
        (eventually_le_nhds (by linarith : (0 : ℝ) < ε / 2))))
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 hev
  have h11 : 1 ≤ T₁ := (hT₁ T₁ le_rfl).2.1
  refine ⟨Real.exp (ε * H) * T₁ ^ ε, by positivity, fun ψ hψ η b j hη => ?_⟩
  have hmem : ψ ∈ BoundedRankForms B c.R ∪ Yφ B := by
    rcases hY with rfl | rfl
    · exact Or.inl hψ
    · exact Or.inr hψ
  have hcd : 1 ≤ cd B ψ := by
    cases ψ
    · exact le_rfl
    · exact hc1 _
  set T := max (cd B ψ) T₁ with hTdef
  obtain ⟨hT0, hT1, hTε⟩ := hT₁ T (le_max_right _ _)
  obtain ⟨hφ, hπ⟩ := hT₀ T hT0 (ε / 2) hTε
  have hψn : nsq (sh (off W.S (dt B ψ)) ((ε / 2 : ℝ) : ℂ)) ≤ ε * Real.log T := by
    cases ψ with
    | none => exact hφ
    | some π =>
      refine hπ π ?_ ?_
      · rcases hmem with ⟨π', e, hr⟩ | e
        · cases e; exact hr
        · cases e
      · rw [Real.rpow_one]; exact le_max_left _ _
  have hs : ∀ ψ' ∈ BoundedRankForms B c.R ∪ Yφ B, Summable fun p => ‖sh (off W.S (dt B ψ')) ((((ε : ℂ).re / 2 : ℝ)) : ℂ) p‖ ^ 2 :=
    fun ψ' h' => summable_norm_sq_sh_off _ _ _ (hsum ψ' h' _ (by simp [hε]))
  obtain ⟨hS, hS2⟩ := summable_and_two_mul_tsum_norm_shift_le hW.pl (off W.S B.φ) (off W.S (dt B ψ)) (ε : ℂ) (hs none (Or.inr rfl)) (hs ψ hmem)
  simp only [Complex.ofReal_re] at hS2
  refine (Fs_le hM hW.pl _ _ η H j b ε hε (test_supp hη) (test_bd hη) hS).trans ?_
  have hφ' : nsq (sh (off W.S B.φ) ((ε / 2 : ℝ) : ℂ)) ≤ ε * Real.log T := hφ
  have h3 : Real.exp (∑' p, ‖sh (cc (off W.S B.φ) (off W.S (dt B ψ))) (ε : ℂ) p‖) ≤ T ^ ε := by
    rw [Real.rpow_def_of_pos (by linarith)]
    exact Real.exp_le_exp.2 (by linarith)
  have h4 : T ^ ε ≤ (cd B ψ) ^ ε * T₁ ^ ε := by
    rw [← Real.mul_rpow (by linarith) (by linarith)]
    refine Real.rpow_le_rpow (by linarith) (max_le ?_ ?_) hε.le <;> nlinarith
  have h5 : (cd B ψ * Real.exp j) ^ ε = cd B ψ ^ ε * Real.exp (ε * j) := by
    rw [Real.mul_rpow (by linarith) (Real.exp_nonneg _), mul_comm ε, Real.exp_mul]
  rw [h5, mul_add, Real.exp_add]
  calc _ ≤ b * (Real.exp (ε * j) * Real.exp (ε * H)) * ((cd B ψ) ^ ε * T₁ ^ ε) :=
        mul_le_mul_of_nonneg_left (h3.trans h4) (mul_nonneg (test_nonneg hη) (by positivity))
    _ = _ := by ring

attribute [local irreducible] ArtinGalois.HankelTransformContinuation.hh

theorem hankelEstimateOfClears_holds₂ (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : ArtinGalois.HankelTransformContinuation.HankelDeterminantEstimate) : ArtinGalois.HankelTransformContinuation.HankelEstimateOfClears := by
  intro B c Y p hT hY hc
  obtain ⟨r, N₀, hP⟩ := hP B c Y p hT.1 hY hc
  obtain ⟨W, hN, hW, hO⟩ := hT.2 N₀
  obtain ⟨K₁, T₀, hK₁, hK⟩ := hP W hN hW
  generalize hn₀ : p.natDegree = n₀ at hK ⊢
  have he : 0 < ε₁ B := by unfold ε₁ δ₁ A₁ aa; positivity
  obtain ⟨x₀, hx₀⟩ := hO (ε₁ B / 2) (by linarith)
  have hNpos : (0 : ℝ) < W.N := by unfold TowerWithFamilies.N; positivity
  let h : ℕ := hh B n₀
  let c₁ : ℝ := 20 * (n₀ + 1) / W.N
  have hc₁ : 0 < c₁ := by positivity
  let ε : ℝ := c₁ / (2 * (h + c₁))
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)])
  have hεh : ε * h - (1 - ε) * c₁ = -(c₁ / 2) := by
    have : ε * (h + c₁) = c₁ / 2 := by
      have : (h : ℝ) + c₁ ≠ 0 := by positivity
      simp only [ε]; field_simp
    linarith
  obtain ⟨Kt, hKt0, hKt⟩ := trivial_bound c W hM hW Y hY (h : ℝ) r hε
  let γ : ℝ := min (ε₁ B * c₁) (c₁ / 2)
  have hγ : 0 < γ := lt_min (by positivity) (by linarith)
  let J : ℝ := max 0 (max (x₀ / c₁) (T₀ / c₁))
  let M₀ : ℝ := (h.factorial : ℝ) * Kt ^ h * Real.exp (ε * h * h)
  let K : ℝ := max K₁ (M₀ * Real.exp (ε * h * J + γ * J))
  refine ⟨W.S, r, γ, K, hγ, fun ε' hε' => ?_, fun vdm ψ η b j hv hab => ?_⟩
  · obtain ⟨K', -, hK'⟩ := trivial_bound c W hM hW Y hY (h : ℝ) r hε'
    exact ⟨K', hK'⟩
  have hcd : ∀ a, 1 ≤ cd B (ψ a) := fun a => by
    cases ψ a with
    | none => exact le_rfl
    | some π => exact (hW.a4.rank π).2
  have hb : ∀ a, 0 ≤ b a := fun a => test_nonneg (hab a).2
  have hP0 : 0 ≤ ∏ a, cd B (ψ a) * b a :=
    Finset.prod_nonneg fun a _ => mul_nonneg (by linarith [hcd a]) (hb a)
  have htriv : ‖ss W.S vdm _ ψ η j‖ ≤ M₀ * Real.exp (ε * h * j) * ((∏ a, cd B (ψ a) ^ ε) * ∏ a, b a) := by
    refine (norm_le_factorial_mul_prod W.S vdm h ψ η (fun a => Kt * (cd B (ψ a) ^ ε * Real.exp (ε * (j + h))) * b a) j
      fun a n h1 h2 => ?_).trans (le_of_eq ?_)
    · refine (hKt _ (hab a).1 _ (b a) n (hab a).2).trans ?_
      rw [Real.mul_rpow (by linarith [hcd a]) (Real.exp_nonneg _), ← Real.exp_mul, mul_comm (n : ℝ) ε]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by exact_mod_cast h2) hε.le))
        (Real.rpow_nonneg (by linarith [hcd a]) _)) hKt0) (hb a)
    · simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, M₀,
        ← Real.exp_nat_mul]
      rw [show (h : ℝ) * (ε * (j + h)) = ε * h * j + ε * h * h by ring, Real.exp_add]
      ring
  have hM0 : 0 ≤ M₀ := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hKt0 _)) (Real.exp_nonneg _)
  clear_value M₀
  by_cases hj : (j : ℝ) < J
  · refine htriv.trans ?_
    have h1 : (∏ a, cd B (ψ a) ^ ε) * ∏ a, b a ≤ ∏ a, cd B (ψ a) * b a := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun a _ => mul_nonneg (Real.rpow_nonneg (by linarith [hcd a]) _) (hb a))
        fun a _ => mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (hcd a) hε1) (hb a)
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (mul_le_mul_of_nonneg_right ?_ hP0)
    calc M₀ * Real.exp (ε * h * j) ≤ M₀ * Real.exp (ε * h * J + γ * J) * Real.exp (-γ * j) := by
          rw [mul_assoc M₀, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM0
          have : 0 ≤ ε * h := by positivity
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  rw [not_lt] at hj
  have hj1 : x₀ ≤ c₁ * j := by
    rw [mul_comm, ← div_le_iff₀ hc₁]; exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj
  have hj2 : T₀ ≤ c₁ * j := by
    rw [mul_comm, ← div_le_iff₀ hc₁]; exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hj
  obtain ⟨i, hi1, hi2, hi3⟩ := hx₀ _ hj1
  have hT2 : (0 : ℝ) < W.T i := by linarith [hW.T1 i]
  have hTe : Real.exp (c₁ * j) ≤ W.T i := by
    rw [← Real.exp_log hT2]; exact Real.exp_le_exp.2 hi1
  by_cases hall : ∀ a, cd B (ψ a) ≤ W.T i
  · have hT0i : T₀ ≤ W.T i := by linarith [Real.add_one_le_exp (c₁ * j)]
    let η' : Fin (hh B n₀) → ℝ → ℂ := fun a ν => (b a : ℂ)⁻¹ * η a ν
    have heq : η = fun a ν => (b a : ℂ) * η' a ν := funext fun a => (test_unit (hab a).2).2.symm
    have hX : Real.log (W.X i) = W.N * W.𝓛 i := Real.log_pow _ _
    have hcN : c₁ * W.N = 20 * ((n₀ : ℝ) + 1) := div_mul_cancel₀ _ hNpos.ne'
    have hA : Adm W i Y n₀ r vdm ψ η' j := by
      refine ⟨hv, ?_, ?_, fun a => ⟨(hab a).1, hall a, (test_unit (hab a).2).1⟩⟩
      · rw [hX, Int.cast_natCast]
        nlinarith [mul_le_mul_of_nonneg_left hi2 hNpos.le]
      · rw [hX, Int.cast_natCast]
        nlinarith [mul_le_mul_of_nonneg_left hi1 hNpos.le]
    have := hK i hT0i (by rw [neg_div]; exact hi3) vdm ψ η' j hA
    rw [heq, ss_mul_eq_prod_mul, norm_mul, norm_prod, mul_comm (K * _)]
    refine mul_le_mul (Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => ?_) (this.trans ?_)
      (norm_nonneg _) hP0
    · rw [Complex.norm_real, Real.norm_of_nonneg (hb a)]
      exact le_mul_of_one_le_left (hb a) (hcd a)
    · refine mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_trans hK₁.le (le_max_left _ _))
      rw [Real.rpow_def_of_pos hT2]
      refine Real.exp_le_exp.2 ?_
      have h1 : γ * j ≤ ε₁ B * c₁ * j := mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left hi1 he.le
      simp only [TowerWithFamilies.𝓛] at h2
      linarith
  · push Not at hall
    obtain ⟨a₀, ha₀⟩ := hall
    refine htriv.trans ?_
    have hpos : ∀ a, 0 < cd B (ψ a) := fun a => by linarith [hcd a]
    have e1 : ∏ a, cd B (ψ a) ^ ε = (∏ a, cd B (ψ a)) * ∏ a, cd B (ψ a) ^ (-(1 - ε)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      conv_rhs => rw [← Real.rpow_one_add' (hpos a).le (by linarith), show 1 + -(1 - ε) = ε by ring]
    have e2 : ∏ a, cd B (ψ a) ^ (-(1 - ε)) ≤ Real.exp (-((1 - ε) * c₁ * j)) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀)]
      refine (mul_le_of_le_one_right (Real.rpow_nonneg (hpos a₀).le _) (Finset.prod_le_one₀
        (fun a _ => Real.rpow_nonneg (hpos a).le _) fun a _ =>
          Real.rpow_le_one_of_one_le_of_nonpos (hcd a) (by linarith))).trans ?_
      rw [Real.rpow_def_of_pos (hpos a₀)]
      refine Real.exp_le_exp.2 ?_
      have : c₁ * j ≤ Real.log (cd B (ψ a₀)) := by
        rw [Real.le_log_iff_exp_le (hpos a₀)]; linarith
      nlinarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1 - ε)]
    have hP1 : 0 ≤ ∏ a, cd B (ψ a) := Finset.prod_nonneg fun a _ => (hpos a).le
    have hP2 : 0 ≤ ∏ a, b a := Finset.prod_nonneg fun a _ => hb a
    rw [Finset.prod_mul_distrib, e1]
    calc _ ≤ M₀ * Real.exp (ε * h * j) * (((∏ a, cd B (ψ a)) * Real.exp (-((1 - ε) * c₁ * j))) * ∏ a, b a) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM0 (Real.exp_nonneg _))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hP1) hP2
      _ = M₀ * Real.exp (-(c₁ / 2) * j) * ((∏ a, cd B (ψ a)) * ∏ a, b a) := by
          rw [← hεh, show (ε * h - (1 - ε) * c₁) * (j : ℝ) = ε * h * j + -((1 - ε) * c₁ * j) by ring, Real.exp_add]
          ring
      _ ≤ K * Real.exp (-γ * j) * ((∏ a, cd B (ψ a)) * ∏ a, b a) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _)
            (le_trans hK₁.le (le_max_left _ _))) (mul_nonneg hP1 hP2)
          · refine le_trans (le_mul_of_one_le_right hM0 (Real.one_le_exp ?_)) (le_max_right _ _)
            have : 0 ≤ J := le_max_left _ _
            positivity
          · exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _)

end ArtinGaloisProofs.ClearingSeriesProduct
