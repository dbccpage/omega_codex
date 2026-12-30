import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelberg.EqualRankContinuation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergEisensteinIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.L_c69

theorem main : FinitePartSetEulerContinuation → LocalIntegralConvergenceFarRight → St_wGa → CutOffWhittakerFormula → St_wOm → SmoothVectors₃.St_kf → RankinSelbergIntegrals.RankinSelbergAuxiliaryStatement → RankinSelbergIntegrals.TranslateMeanProperties → MirabolicExpansion.St_half → MirabolicExpansion.ProductOfCoefficientTowers → RankinSelbergIntegrals.St_con1 → RankinSelbergIntegrals.PairIntegrandLocalFactors → RankinSelbergIntegrals.ExtensionEmbeddingPropertiesHold → RankinSelbergIntegrals.DatumConstantsNeZero →
  NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_up → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_dif → AdelicAnalysis.St_char → AdelicAnalysis.TrivialExtensionDatumExists → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → MirabolicExpansion.CoefficientColumnMeanZero → MirabolicExpansion.CoefficientSatakeParameters → SmoothVectors₃.AllRightTranslationProperties → SmoothVectors₃.LevelEigenspaceClosed → RankinSelbergEqualRanks := by
  intro hend hcv hwGa hwWhi hwOm hkf hfit hfmT hhalf htowP hcon1 hLocP _ _ _ _ hbas hcmp hpsi hdif hchar hdat1 _ hm hco1 _ hco3 _ hrt hsp
    k _ _ _ 𝕜 _ _ _ ι _ A μ hμ n ν S sa sb η η' M₁ v v' κ κ' W W' Φ pos hν hUn hη hη' hM₁ hv hv' hlev hlev' hSm _ hF hF' hκ hκ' hprod hWT hΦ
  by_cases hx : ∃ x₀, ∏ i, W i (A.gI i x₀) * W' i (A.gI i x₀) * Φ i (ArchimedeanWhittaker.lastRow₃ (A.gI i x₀)) ≠ 0
  swap
  · refine ⟨0, 0, 0, differentiableOn_const _, fun s _ hne => absurd ?_ hne⟩
    have : ∃ i, ∀ y, W i y * W' i y * Φ i (ArchimedeanWhittaker.lastRow₃ y) = 0 := by
      by_contra h
      push Not at h
      choose y hy using h
      obtain ⟨x, hx'⟩ := surj A y
      exact hx ⟨x, Finset.prod_ne_zero_iff.2 fun i _ => by rw [hx' i]; exact hy i⟩
    obtain ⟨i, hi⟩ := this
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [zeP_eq hm]
    exact IN_zero μ ν _ fun x => by rw [hi x, zero_mul]
  obtain ⟨x₀, hx₀⟩ := hx
  have hc := hcmp k n
  have hb := hbas k
  obtain ⟨X, hXι, hXc, -⟩ := hdat1 k
  obtain ⟨D, hD⟩ := hdif k
  obtain ⟨_, hfit'⟩ := hfit k k X D M₁ 1 S one_pos hM₁
  obtain ⟨M, hFit, -⟩ := hfit' S (Finset.Subset.refl S)
  obtain ⟨e, he, hkf'⟩ := hkf (n - 1)
  have hlt : ∀ u ∈ S, ‖pv u M.val‖ < 1 := fun u hu => by simpa using hFit.lt u hu
  obtain ⟨T, hT⟩ := hkf' k k n n X le_rfl S M D (Nat.sub_le _ _) (by omega) hD hFit.md hlt hFit.th
  have st : RamifiedCutoffData X le_rfl S M₁ M e (n - 1) T (cut (M ^ e)) :=
    ⟨pos, hXι, hXc, hM₁, hFit.md, hFit.le, hlt, he, hT, Or.inl ⟨rfl, by omega, rfl, fun _ _ => rfl⟩⟩
  have hrd := contDiff_rr A Φ fun i => (hΦ i).1
  have hrc := hasCompactSupport_rr A Φ fun i => (hΦ i).2.1
  have hr0 := rr_zero_of_apply_zero A Φ fun i => (hΦ i).2.2
  obtain ⟨hTin, hTsm, hTlev⟩ := operator_apply_smooth_and_level_pow hfmT hc (hrt k n) X S M₁ M e (n - 1) T _ st η sa v hv hSm hlev
  obtain ⟨Cr, hCr⟩ := hrd.continuous.bounded_above_of_compact_support hrc
  obtain ⟨R₀, hR₀⟩ := hrc.isCompact.isBounded.subset_closedBall 0
  have hMd := isModulus_pow₂ hFit.md e
  obtain ⟨hHasAllGauges, M₀, K, hGa⟩ := hwGa k n n le_rfl (T v) (M ^ e) (M ^ e) (rr A Φ) (cut (M ^ e)) Cr R₀ pos hTin.1.1 hTsm hMd.2.1 hTlev hCr
    (fun _ => ⟨hMd.2.1, fun x h => h, fun x hx => mem_closedBall_zero_iff.1 (hR₀ (subset_tsupport _ hx))⟩)
  have hWhi := hwWhi k n n le_rfl X S M₁ M e (n - 1) T _ η sa v (rr A Φ) st hv hlev
  obtain ⟨o1, o2, o3⟩ := hwOm k n n le_rfl X S M₁ M e (n - 1) T _ v v' st hv.1.1 hv'.1.1 hlev hlev'
  have tw := tower hm hb hpsi hco1 hco3 hhalf htowP pos T v v' (rr A Φ) hrd.continuous (M ^ e) hTin.1.1 hv'.1
  have tw1 := tower hm hb hpsi hco1 hco3 hhalf htowP pos T v v' (fun _ => 1) continuous_const (M ^ e) hTin.1.1 hv'.1
  obtain ⟨q1, q2, q3, q4, q5⟩ := omega hb hc hm _ _ (M ^ e) S tw1.2.1 o1 (fun g σ hσ => (o2 g σ hσ).2) o3
  have hval := fun x z hz => value hm hc A Φ (T v) v v' (cut (M ^ e)) κ κ' W W' hF hF' x z hz
  have h10 := hval x₀ 1 q4
  rw [mul_one] at h10
  have hC₀ : κ 1 * κ' 1 ≠ 0 := mul_ne_zero hκ hκ'
  have hne0 : cutoffCoefficient le_rfl (T v) (rr A Φ) (cut (M ^ e)) 0 (jE x₀) * co (-1) 0 v' (jE x₀) ≠ 0 := by rw [h10]; exact mul_ne_zero hC₀ hx₀
  have hLoc := local_euler_factor_tensor hLocP hsp (hrt k n) hco1 hc hm pos X hXι hXc η η' S sa sb D hD hUn _ v' hWhi hv' (fun u hu => (hv.2.2 u hu).1) hprod x₀
    (left_ne_zero_of_mul hne0) (right_ne_zero_of_mul hne0)
  obtain ⟨u, P, K', hCont⟩ := exists_continuation_equal_rank hcon1 hco1 hm hchar pos T v v' (rr A Φ) hrd hrc hr0 η η' hη hη' (M ^ e) (isModulus_univ hMd) hTin.1.1 hTin.2.1
    hv'.1.1 hv'.2.1 tw.1 hHasAllGauges
  obtain ⟨H, hHd, hH⟩ := hend k 𝕜 ι A μ hμ.1 n ν 0 S (M ^ e) M₀ _ K _ (co (-1) 0 v') _ (1 + u * I) P (κ 1 * κ' 1) K' ‖v'‖
    (fun i x => W i x * W' i x * Φ i (ArchimedeanWhittaker.lastRow₃ x)) pos le_rfl (by
      have : (1 : ℝ) ≤ n := by exact_mod_cast pos
      simpa using this) hν (isModulus_univ hMd) q1 q2 q3 q4 hGa (fun g => PairIntegralEqualRank.co_bd hco1 _ _ _ _) (tw.1.meas 0 pos) tw.2.1 tw.2.2
    (fun g hg hnk => q5 g (by rw [aW_eq_mul_aW_one, mul_assoc] at hg; exact right_ne_zero_of_mul hg) hnk) hLoc hCont hC₀ hval
    (fun i => (((hWT i).1.1.mul (hWT i).2.1).mul ((hΦ i).1.continuous.comp last_row_continuous)).measurable)
  choose σf hσf using fun i => hcv 𝕜 μ hμ.1 n n le_rfl ν hν (W i) (W' i) (Φ i) (hWT i).1 (hWT i).2 (hΦ i).1.continuous (Or.inr (hΦ i).2.1)
  refine ⟨H, u, n + ∑ i, |σf i|, hHd, fun s hs hne => ?_⟩
  have hsum0 : 0 ≤ ∑ i, |σf i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  simp only [zeP_eq hm] at hne ⊢
  have := hH s (by rw [zero_add]; linarith) (fun i => by
    have h1 := hσf i s (lt_of_le_of_lt ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |σf i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)))
      (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith))
    rwa [zeI_fun hm] at h1) hne
  rwa [show s - (1 + u * I) = s - 1 - u * I by ring] at this

end GeneralLinearForms.Proofs₂.RankinSelbergEisensteinIntegral
