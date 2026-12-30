import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.ConjugateCharacter
import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.AnalyticContinuation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanVectorUnfolding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.L_c69

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem fin (hI : RankinSelbergIntegrals.GaugeBoundedProductIntegral) (hE : EulerProductFromLocalFactors) (hl : AllIdeleLogNormProperties) (S : Finset (Pl k)) (M₀ : (Ad k)ˣ) (K : ℕ → ℝ) (a b : G k m → ℂ) (E : Pl k → ℂ → ℂ) (s₀ P : ℂ) (K' Kb : ℝ)
    (hm0 : 0 < m) (hs₀ : s₀.re ≤ m) (hGa : ∀ N, Ga 0 N M₀ (K N) a) (hbb : ∀ g, ‖b g‖ ≤ Kb) (hmeas : Measurable fun g => a g * b g) (hZ0 : IsInvariantUnipotentTrivialColumns 0 fun g => a g * b g)
    (hZa : IsInvariantUnipotentTrivialColumns 0 fun g => ‖a g‖) (hLoc : Loc S 1 0 (fun g => a g * b g) E) (hCont : Cont (fun g => a g * b g) 0 s₀ P K') :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s | 0 < s.re} ∧ ∀ s : ℂ, m < s.re → Integrable (fun g => a g * b g * exp (s * lnd g)) (qm k m 0) ∧
      (∫ g in {g | ∀ v ∉ S, NK v g}, a g * b g * exp (s * lnd g) ∂qm k m 0 ≠ 0 → HasProd (fun v : {v // v ∉ S} => (E v (qs v.1 s))⁻¹)
        (H s / ((s - s₀) * ∫ g in {g | ∀ v ∉ S, NK v g}, a g * b g * exp (s * lnd g) ∂qm k m 0))) := by
  obtain ⟨J, hJd, -, -, hJeq⟩ := hCont
  have hlm : Measurable (lnd : G k m → ℝ) := (GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.continuous_logDet₃ hl).measurable
  set Ip : ℂ → ℂ := fun s => ∫ g in {g | 0 ≤ lnd g}, a g * b g * exp ((s - (0 : ℝ)) * lnd g) ∂qm k m 0 with hIp
  have hIpd : Differentiable ℂ Ip := fun s => by
    obtain ⟨C, hC⟩ := hI k m 0 (‖s‖ + 1) M₀ K Kb hm0 le_rfl
    exact (hC a b hGa hbb hmeas hZa).2.1.differentiableAt
      ((isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖s‖ < ‖s‖ + 1 by linarith))
  refine ⟨fun s => (s - s₀) * (J s + Ip s) + P, ?_, fun s hs => ?_⟩
  · exact ((differentiable_id.sub_const s₀).differentiableOn.mul (hJd.add hIpd.differentiableOn)).add_const P
  have hss : s - s₀ ≠ 0 := fun h => by
    have : s.re = s₀.re := by rw [sub_eq_zero.1 h]
    linarith
  have hint : Integrable (fun g => a g * b g * exp ((s - (0 : ℝ)) * lnd g)) (qm k m 0) := by
    obtain ⟨C, hC⟩ := hI k m 0 1 M₀ K Kb hm0 le_rfl
    exact (hC a b hGa hbb hmeas hZa).1 s (by linarith)
  have hfull : ∫ g, a g * b g * exp ((s - (0 : ℝ)) * lnd g) ∂qm k m 0 = J s + P / (s - s₀) + Ip s := by
    have hs1 : MeasurableSet {g : G k m | lnd g < 0} := hlm measurableSet_Iio
    have hcp : {g : G k m | lnd g < 0}ᶜ = {g | 0 ≤ lnd g} := by
      ext g; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    rw [← integral_add_compl hs1 hint, hJeq s (by linarith), hcp]
  have hE' := hE k m S 1 0 (fun g => a g * b g) E s hmeas hZ0 hLoc (by simpa only [LogDeterminantNearIdentity.dg1, one_mul] using hint)
  simp only [LogDeterminantNearIdentity.dg1, one_mul] at hE'
  rw [hfull] at hE'
  simp only [Complex.ofReal_zero, sub_zero] at hE' hint
  refine ⟨hint, fun hne => ?_⟩
  convert hE' hne using 1
  field_simp
  ring

theorem main : ArchimedeanParameters.St_wGa → ArchimedeanParameters.LandauLemmaForIntegrals → RankinSelbergIntegrals.GaugeBoundedProductIntegral → RankinSelbergIntegrals.EulerProductFromLocalFactors → RankinSelbergIntegrals.St_self → RankinSelbergIntegrals.St_log → RankinSelbergIntegrals.UnipotentCompactSetClopen → RankinSelbergIntegrals.St_con1 → RankinSelbergIntegrals.PairLocalPieriSeries → MirabolicExpansion.St_half → MirabolicExpansion.ProductOfCoefficientTowers → MirabolicExpansion.St_fac → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → MirabolicExpansion.CoefficientColumnMeanZero → NumberFieldPlaces.St_q1 → TwistsAndConjugates.UniformiserAndDetCompatibility → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_dif → AdelicAnalysis.St_char → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → GlobalArchimedeanVectors.UniformBoundSmoothCuspidalVectors := by
  intro hwGa hlan hI hE hself hlog hnk hcon1 hloc hhalf htowP hfac hco1 hco2 hco3 hq hpl hbas hcmp hpsi hdif hchar hl hm k _ _ _ n S a pos hUn hCusp
  obtain ⟨hsum, H₀, hH₀, hH₀1, hprod⟩ := hself k S a hCusp
  have hH₀x : ∀ x : ℝ, 1 < x → H₀ x ≠ 0 := by
    intro x hx h0
    have hs := hsum ((1 + x) / 2) (by linarith)
    have hp := ((hlog k S (fun w => ten (a w) (SatakeSystemBackground.cj a w))).2 ((1 + x) / 2) hs).2.2 (x : ℂ) (by simp; linarith)
    have hq := hprod (x : ℂ) (by simpa using hx)
    have := hq.unique hp
    rw [h0, zero_div] at this
    exact Complex.exp_ne_zero _ this.symm
  have hpr : ∀ v ∉ S, (a v).prod ≠ 0 := fun v hv h0 => by
    obtain ⟨f, hf⟩ := hCusp
    obtain ⟨η, -, -, c3⟩ := (hchar k).1 f
    have := (c3 v _ (hf v hv)).2
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨ε, hε, hAN⟩ := exists_analytic_continuation_near_one H₀ hH₀ hH₀1 hH₀x
  refine ⟨1 - ε / 2, by linarith, fun η M w Φ hη hM hIn hlev hSm Φd Φs Φz Φ0 => ?_⟩
  obtain ⟨D, hD⟩ := hdif k
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast pos
  set r : (Fin n → EE k) → ℂ := fun y => (Φ y : ℂ) with hr
  have hrd : ContDiff ℝ ∞ r := Complex.ofRealCLM.contDiff.comp Φd
  have hrc : HasCompactSupport r := Φs.comp_left Complex.ofReal_zero
  have hr0 : r 0 = 0 := by simp [hr, Φz]
  obtain ⟨Cr, hCr⟩ := hrd.continuous.bounded_above_of_compact_support hrc
  obtain ⟨R₀, hR₀⟩ := hrc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨hHasAllGauges, M₀, K, hGa⟩ := hwGa k n n le_rfl w M M r (cut M) Cr R₀ pos hIn.1.1 hSm hM.2.1 hlev hCr
    (fun _ => ⟨hM.2.1, fun x h => h, fun x hx => mem_closedBall_zero_iff.1 (hR₀ (subset_tsupport _ hx))⟩)
  have hIn' := in_star hIn
  have tw := RankinSelbergEisensteinIntegral.tower hm (hbas k) hpsi hco1 hco3 hhalf htowP pos 1 w (star w) r hrd.continuous M hIn.1.1 hIn'.1
  obtain ⟨u, P, K', hCont⟩ := RankinSelbergEisensteinIntegral.exists_continuation_equal_rank hcon1 hco1 hm hchar pos 1 w (star w) r hrd hrc hr0 η _ hη (cc_char hη) M (isModulus_univ hM) hIn.1.1 hIn.2.1
    hIn'.1.1 hIn'.2.1 tw.1 hHasAllGauges
  have hmeas := tw.1.meas 0 pos
  simp only [one_apply_eq_self] at tw hCont hmeas
  set F : G k n → ℝ := fun g => if cut M (lastRow₄ g) then Φ (pinf ∘ lastRow₄ g) * ‖co 1 0 w g‖ ^ 2 else 0 with hF
  have hst : ∀ g, co (-1) 0 (star w : AdelicBoundedContinuous k n) g = conj (co 1 0 w g) := fun g => FourierCoefficientConjugate.coC hpsi 1 0 w g
  have hFe : ∀ g, cutoffCoefficient le_rfl w r (cut M) 0 g * co (-1) 0 (star w : AdelicBoundedContinuous k n) g = (F g : ℂ) := fun g => by
    unfold cutoffCoefficient
    rw [hst, (hm _ n).reductionTheoryField1.1, hF]
    dsimp only
    split_ifs
    · rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    · simp
  have hF0 : ∀ g, 0 ≤ F g := fun g => by
    rw [hF]; dsimp only
    split_ifs
    · exact mul_nonneg (Φ0 _) (sq_nonneg _)
    · exact le_rfl
  have hFm : Measurable F := by
    have := Complex.measurable_re.comp hmeas
    simp only [hFe] at this
    exact this
  have hset : MeasurableSet {g : G k n | ∀ v ∉ S, NK v g} := (hnk k n S).2.measurableSet
  have hlm : Measurable (lnd : G k n → ℝ) := (GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.continuous_logDet₃ hl).measurable
  have key : Integrable (fun g => F g * Real.exp ((1 - ε / 2) * lnd g)) ((qm k n 0).restrict {g : G k n | ∀ v ∉ S, NK v g}) := by
    by_cases hz : ∀ᵐ g ∂(qm k n 0).restrict {g : G k n | ∀ v ∉ S, NK v g}, F g = 0
    · exact (integrable_zero _ _ _).congr (hz.mono fun g h => by simp [h])
    obtain ⟨g₀, hg₀, hg₁⟩ : ∃ g, (∀ v ∉ S, NK v g) ∧ F g ≠ 0 := by
      by_contra h
      push Not at h
      exact hz ((ae_restrict_iff' hset).2 (ae_of_all _ h))
    have h00 : cutoffCoefficient le_rfl w r (cut M) 0 g₀ * co (-1) 0 (star w : AdelicBoundedContinuous k n) g₀ ≠ 0 := by rw [hFe]; exact_mod_cast hg₁
    have h01 := right_ne_zero_of_mul h00
    have hLoc := loc hq hpl (hbas k) (hcmp k n) hm hpsi hco2 hfac hloc pos S a (SatakeSystemBackground.cj a) D M hD hUn hM w (star w) r hIn.1.1 hIn'.1.1
      (fun v hv => ⟨hIn.2.2 v hv, hIn'.2.2 v hv, hpr v hv, by
        show ((a v).map conj).prod ≠ 0
        rw [← map_multiset_prod]; exact (map_ne_zero _).2 (hpr v hv)⟩) g₀ hg₀ (by rw [hst] at h01; exact (map_ne_zero _).1 h01) h01
    obtain ⟨H, hH, hHs⟩ := fin hI hE hl S M₀ K _ (co (-1) 0 (star w : AdelicBoundedContinuous k n)) _ _ P K' ‖star w‖ pos (by simpa using hn1) hGa
      (fun g => PairIntegralEqualRank.co_bd hco1 _ _ _ _) hmeas tw.2.1 tw.2.2 hLoc hCont
    simp only [hFe] at hHs
    have e : ∀ (x : ℝ) g, (F g : ℂ) * exp (x * lnd g) = ((F g * Real.exp (x * lnd g) : ℝ) : ℂ) := fun x g => by push_cast; rfl
    have hint : ∀ x : ℝ, n < x → Integrable (fun g => F g * Real.exp (x * lnd g)) ((qm k n 0).restrict {g : G k n | ∀ v ∉ S, NK v g}) := fun x hx => by
      have := (hHs x (by simpa using hx)).1.re
      simp only [e] at this
      exact this.restrict
    obtain ⟨g, hg, hgZ⟩ := hAN H u n (fun x => ((∫ g in {g : G k n | ∀ v ∉ S, NK v g}, F g * Real.exp (x * lnd g) ∂qm k n 0 : ℝ) : ℂ)) hH fun x hx => by
      have h1 := (hHs x (by simpa using hx)).2
      simp only [e] at h1
      rw [integral_complex_ofReal] at h1
      have h2 : ((∫ g in {g : G k n | ∀ v ∉ S, NK v g}, F g * Real.exp (x * lnd g) ∂qm k n 0 : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]
        intro h0
        rw [integral_eq_zero_iff_of_nonneg (fun g => mul_nonneg (hF0 g) (Real.exp_pos _).le) (hint x hx)] at h0
        exact hz (h0.mono fun g h => (mul_eq_zero.1 h).resolve_right (Real.exp_pos _).ne')
      have h3 := (hprod x (by simp; linarith)).unique (h1 h2)
      have h4 : (x : ℂ) - (1 + u * I) ≠ 0 := fun h => by
        have := congrArg Complex.re h
        simp at this
        linarith
      rw [h3, sub_sub]
      exact (by intro A Z t h h'; field_simp : ∀ (A Z t : ℂ), Z ≠ 0 → t ≠ 0 → A = Z * (t * (A / (t * Z)))) _ _ _ h2 h4
    exact hlan _ _ F lnd g (1 - ε) (max n 1) hFm hlm hF0 hg (fun x hx => ⟨hint x (lt_of_le_of_lt (le_max_left _ _) hx), hgZ x hx⟩) _ (by linarith)
  have hcut : MeasurableSet {g : G k n | cut M (lastRow₄ g)} := by
    refine ((EqualRankTestFamily.cut_clopen (n := n) (hbas k) M).2.preimage ?_).measurableSet
    have : (lastRow₄ : G k n → Fin n → Ad k) = fun g => g.val ⟨n - 1, by omega⟩ := funext fun g => RankinSelbergWhittakerCutoff.lastRow_eq_of_pos₂ pos g
    rw [this]
    exact continuous_pi fun j => Continuous.matrix_elem Units.continuous_val _ j
  have h2 := (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun g => mul_nonneg (hF0 g) (Real.exp_pos _).le)).1 key.2
  refine lt_of_le_of_lt ?_ h2
  refine le_trans (le_of_eq (setLIntegral_congr_fun (hset.inter hcut) fun g hg => ?_)) (lintegral_mono_set fun g hg => hg.1)
  rw [hF]
  dsimp only
  rw [if_pos hg.2]

end GeneralLinearForms.Proofs₂.ArchimedeanVectorUnfolding
