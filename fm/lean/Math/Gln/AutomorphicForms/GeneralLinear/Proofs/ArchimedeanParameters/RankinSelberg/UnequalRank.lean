import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelberg.UnequalRankIntegrand

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergUnfoldingValue
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.PairIntegralUnequalRank (AA RestrictedProductIntegrand half_coefficients_cusp_upperBlock rel th_meas th_inv th_bd hasAllGauges_mul_of_norm_le co_le co_cont)
open GeneralLinearForms.Proofs₂.WhittakerTestVectorFinitePart (gv_up_comm ginf_up_comm mul_comm_of_components_eq_one)

open GeneralLinearForms.Proofs₂.LocalParameterUniqueness₂ (exists_forall_placeComponent_eq)

theorem main : FinitePartSetEulerContinuation → LocalIntegralConvergenceFarRight → St_wGa → CutOffWhittakerFormula → St_wOm → SmoothVectors₃.St_kf → RankinSelbergIntegrals.RankinSelbergAuxiliaryStatement → RankinSelbergIntegrals.TranslateMeanProperties → MirabolicExpansion.St_half → MirabolicExpansion.ProductOfCoefficientTowers → RankinSelbergIntegrals.St_fDec → RankinSelbergIntegrals.St_con3 → RankinSelbergIntegrals.PairIntegrandLocalFactors → RankinSelbergIntegrals.ExtensionEmbeddingPropertiesHold → RankinSelbergIntegrals.DatumConstantsNeZero →
    NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_up → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_dif → AdelicAnalysis.St_char → AdelicAnalysis.TrivialExtensionDatumExists → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → MirabolicExpansion.CoefficientColumnMeanZero → MirabolicExpansion.CoefficientFourierRelation → MirabolicExpansion.CoefficientSatakeParameters → SmoothVectors₃.AllRightTranslationProperties → SmoothVectors₃.LevelEigenspaceClosed → RankinSelbergUnequalRanks := by
  intro hend hcv hwGa hwWhi hwOm hkf hfit hfmT hhalf htowP hfDec hcon3 hLocP _ _ _ _ _ hcmp hpsi hdif _ hdat _ hmat h1 h2 h3 h4 _ hrt hsp
    k _ _ _ 𝕜 _ _ _ ι _ A μ hμ m n h ν S a b η η' M v v' κ κ' W W' h0 hν hU hη hη' hM hv hv' hL hL' hs hs' hF hF' hκ hκ' hab hWT
  by_cases hex : ∃ x : GL (Fin m) (EE k), (∏ i, W i (up h.le (A.gI i x))) * ∏ i, W' i (A.gI i x) ≠ 0
  swap
  · refine ⟨0, 0, differentiableOn_const _, fun s _ hne => ?_⟩
    exfalso
    have : ∀ i, ∃ x, W i (up h.le x) * W' i x ≠ 0 := by
      intro i
      by_contra hc
      push Not at hc
      exact Finset.prod_ne_zero_iff.1 hne i (Finset.mem_univ i) (IN_zero μ ν _ fun x => by unfold archZetaIntegrand; rw [hc x, zero_mul])
    choose y hy using this
    obtain ⟨x, hx⟩ := exists_forall_placeComponent_eq A y
    exact hex ⟨x, by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [hx i]; exact hy i⟩
  obtain ⟨x₀, hx₀⟩ := hex
  obtain ⟨X, D, M', e, T, hD, st⟩ := setup hkf hfit hdat hdif h h0 S M hM
  have C := hcmp k m
  have hw := inT (h := h) hfmT st hv
  obtain ⟨-, -, -, f4, -, -⟩ := hfmT k k n X.toExt S (M' ^ e) T st.kf.1
  have hbase := GeneralLinearForms.Proofs₂.WhittakerTestVectorFinitePart.base hfmT h2 (hcmp k n) hmat (hrt k n) st v hv.1.1 hL
  have hMe : IsModulus₂ (S : Set (Pl k)) (M' ^ e) := GeneralLinearForms.Proofs₂.PairIntegralUnequalRank.pow_modulus st.md e
  obtain ⟨hHasAllGauges, M₀, K, hGa⟩ := hwGa k m n h.le (T v) (M' ^ e) 1 (fun _ => 1) (fun _ => True) 1 0 h0 hw.1.1 (f4 v hs).1 hMe.2.1 hbase.2.1
    (fun _ => by simp) (fun e => absurd e h.ne)
  obtain ⟨o1, o2, o3⟩ := hwOm k m n h.le X S M M' e m T _ v v' st hv.1.1 hv'.1.1 hL hL'
  obtain ⟨K', hCont⟩ := exists_continuation_unequal_rank (h := h) hfmT hfDec hcon3 hmat h1 h2 h3 h4 htowP hhalf hrt st hη hv hv' hs hL hHasAllGauges
  have hval := val hmat hcmp A h.le v v' κ κ' W W' hF hF'
  have hLoc := local_euler_factor_tensor_unequal_rank (h := h) hfmT hLocP hwWhi hsp hmat hcmp h1 h2 hrt st hD hU hv hv' hL hab x₀
    (by rw [(hval x₀).1]; exact mul_ne_zero hκ (left_ne_zero_of_mul hx₀)) (by rw [(hval x₀).2]; exact mul_ne_zero hκ' (right_ne_zero_of_mul hx₀))
  obtain ⟨i1, i2, i3⟩ := invariant_unequal_rank_integrand hpsi hmat h3 htowP hhalf h.le h0 (T v) v' hw.1 hv'.1
  have hmn : (m : ℝ) < n := by exact_mod_cast h
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h0
  have hκ0 : (0 : ℝ) ≤ ((n : ℝ) - m) / 2 := by linarith
  obtain ⟨H, hH1, hH2⟩ := hend k 𝕜 ι A μ hμ.1 m ν (((n : ℝ) - m) / 2) S (M' ^ e) M₀
    (FinitePartStabiliserSet fun g => cutoffCoefficient h.le (T v) (fun _ => 1) (fun _ => True) 0 g * co (-1) 0 v' g) K (cutoffCoefficient h.le (T v) (fun _ => 1) (fun _ => True) 0) (co (-1) 0 v')
    (fun w Y => eulerFactorPolynomial (ten (a w) (b w)) Y) 1 0 (κ 1 * κ' 1) K' ‖v'‖ (fun i x => W i (up h.le x) * W' i x)
    h0 hκ0 (by rw [one_re]; linarith) hν ⟨hMe.1, hMe.2.1, fun v hv => absurd (Set.mem_univ v) hv⟩
    (om1 _) (fun y z hy hy1 => om2 hmat C _ i2 y z hy hy1) (fun z σ hσ => om3 _ (M' ^ e) (fun g σ hσ => (o2 g σ hσ).2) z σ hσ) (om4 _)
    hGa (fun g => co_le h1 _ _ _ _) i1 i2 i3
    (fun g hg hN => supp C S _ (fun g => co 1 0 v (up h.le g) * co (-1) 0 v' g) o1 o3 g hg hN)
    hLoc hCont (mul_ne_zero hκ hκ')
    (fun x z hz => by
      refine (hz.2.2 x).trans ((o1 x).trans ?_)
      rw [ (hval x).1, (hval x).2, Finset.prod_mul_distrib]; ring)
    (fun i => (((hWT i).1.1.comp (GeneralLinearForms.Proofs₂.MatrixMapContinuity.cont_up h.le)).mul (hWT i).2.1).measurable)
  choose σi hσi using fun i => hcv 𝕜 μ hμ.1 m n h.le ν hν (W i) (W' i) (fun _ => 1) (hWT i).1 (hWT i).2 continuous_const (Or.inl ⟨h, 1, fun _ => by simp⟩)
  have ez : ∀ (s : ℂ) i, archZetaIntegrand h.le (W i) (W' i) s = fun x : GL (Fin m) 𝕜 => W i (up h.le x) * W' i x * mp x.val.det (s - ((((n : ℝ) - m) / 2 : ℝ) : ℂ)) := by
    intro s i; funext x; unfold archZetaIntegrand; push_cast; rfl
  refine ⟨H, ((n : ℝ) - m) / 2 + m + ∑ i, |σi i|, hH1, fun s hs hne => ?_⟩
  have hsum : 0 ≤ ∑ i, |σi i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  unfold ze at hne ⊢
  simp only [ez] at hne ⊢
  refine hH2 s (by linarith) (fun i => ?_) hne
  have hi : σi i < s.re := by
    have : |σi i| ≤ ∑ i, |σi i| := Finset.single_le_sum (f := fun i => |σi i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [le_abs_self (σi i)]
  have := hσi i s hi
  simp only [mul_one, ez] at this
  exact this

end GeneralLinearForms.Proofs₂.RankinSelbergUnfoldingValue
