import Gln.Functoriality.SmallRank.Adeles.ThetaSums.SchwartzBruhatPoisson
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK finiteAdeleAddChar trI)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem holo_int {X : Type*} [MeasurableSpace X] {μ : Measure X} {G : ℂ → X → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hd : ∀ x, DifferentiableOn ℂ (fun s => G s x) U) (hm : ∀ s ∈ U, AEStronglyMeasurable (G s) μ)
    (hb : ∀ s₀ ∈ U, ∃ B : X → ℝ, Integrable B μ ∧ ∃ V ∈ 𝓝 s₀, ∀ᵐ x ∂μ, ∀ s ∈ V, ‖G s x‖ ≤ B x) :
    DifferentiableOn ℂ (fun s => ∫ x, G s x ∂μ) U := by
  intro s₀ hs
  obtain ⟨B, Bi, V, hV, hB⟩ := hb s₀ hs
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 (inter_mem hV (hU.mem_nhds hs))
  have hm' : AEStronglyMeasurable (fun x => deriv (fun s => G s x) s₀) μ := by
    let t : ℕ → ℂ := fun k => (r / 2 : ℝ) * (1 / ((k : ℂ) + 1))
    have ht : Tendsto t atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by
        have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((r / 2 : ℝ) : ℂ); rwa [mul_zero] at this,
        .of_forall fun k => ?_⟩
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) (one_div_ne_zero (by exact_mod_cast k.succ_ne_zero))
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun k x => (t k)⁻¹ • (G (s₀ + t k) x - G s₀ x))
      (fun k => ((hm (s₀ + t k) (h ?_).2).sub (hm s₀ hs)).const_smul (t k)⁻¹) (.of_forall fun x => ?_)
    · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_div,
        norm_one, show (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) by simp, Complex.norm_natCast]
      have : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
      nlinarith
    · exact ((hd x).differentiableAt (hU.mem_nhds hs)).hasDerivAt.tendsto_slope_zero.comp ht
  have sub : ∀ s ∈ Metric.ball s₀ (r / 2), Metric.closedBall s (r / 4) ⊆ Metric.ball s₀ r := fun s hs z hz => by
    have := dist_triangle z s s₀
    have := Metric.mem_closedBall.1 hz
    have := Metric.mem_ball.1 hs
    rw [Metric.mem_ball]; linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball s₀ (r / 2))
    (Metric.ball_mem_nhds _ (by positivity)) (mem_of_superset (hU.mem_nhds hs) hm)
    (Bi.mono' (hm _ hs) (hB.mono fun x hx => hx _ (mem_of_mem_nhds hV))) (F' := fun s x => deriv (fun s => G s x) s) hm'
    (bound := fun x => B x / (r / 4)) (hB.mono fun x hx s hs => ?_) (Bi.div_const _)
    (.of_forall fun x s hs => ((hd x).differentiableAt (hU.mem_nhds (h (sub s hs (Metric.mem_closedBall_self
      (by positivity)))).2)).hasDerivAt)).2.differentiableAt.differentiableWithinAt
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
    ((hd x).diffContOnCl_ball fun z hz => (h (sub s hs hz)).2) fun z hz => hx _ (h (sub s hs (Metric.sphere_subset_closedBall hz))).1
variable [Nonempty ι] {N N' : ℕ} {k C C' : ℝ} {Φ : AdelicRowVector K ι → ℂ} {w : ℂ}
variable (K ι) in
def cT (k : ℝ) : ℝ := if h : nd K ι < k then (th_bd h).choose else 0
theorem zero_le_cT (k : ℝ) : 0 ≤ cT K ι k := by
  unfold cT; split_ifs with h; exacts [(th_bd h).choose_spec.1, le_rfl]
theorem Bd.th (h : Bd N k C Φ) (hN : 0 < N) (hk : nd K ι < k) (g : GA K ι) :
    Summable (fun ξ : {ξ : ι → K // ξ ≠ 0} => ‖Φ (RankinSelbergTheory.act (rv ξ.1) g)‖) ∧
      ∑' ξ : {ξ : ι → K // ξ ≠ 0}, ‖Φ (RankinSelbergTheory.act (rv ξ.1) g)‖ ≤ cT K ι k * C * N ^ k * mv g ^ (-k) ∧
      ‖th Φ g‖ ≤ cT K ι k * C * N ^ k * mv g ^ (-k) := by
  rw [cT, dif_pos hk]; exact (th_bd hk).choose_spec.2 N C Φ g hN h
theorem mv_a_pow (k τ : ℝ) (g : GA K ι) : mv (scA (aI τ) * g) ^ (-k) = mv g ^ (-k) * Real.exp (-k * τ) := by
  rw [mv_a, Real.mul_rpow (Real.exp_pos _).le (mv_nonneg g), ← Real.exp_mul, mul_comm, mul_comm τ]
theorem Bd.th_a (h : Bd N k C Φ) (hN : 0 < N) (hk : nd K ι < k) (g : GA K ι) (w : ℂ) (τ : ℝ) :
    ‖RankinSelbergTheory.th Φ (scA (aI τ) * g) * Complex.exp (w * τ)‖ ≤ cT K ι k * C * N ^ k * mv g ^ (-k) * Real.exp ((w.re - k) * τ) := by
  rw [norm_mul, Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_right (h.th hN hk _).2.2 (Real.exp_pos _).le).trans_eq ?_
  rw [mv_a_pow, mul_assoc, mul_assoc (mv g ^ _), ← Real.exp_add, ← mul_assoc]
  congr 2; simp; ring
theorem Bd.cst (h : Bd N k C Φ) (g : GA K ι) : 0 ≤ cT K ι k * C * N ^ k * mv g ^ (-k) := by
  have := zero_le_cT (K := K) (ι := ι) k; have := h.nonneg; have := mv_nonneg g; positivity
theorem Bd.th_a' (h : Bd N k C Φ) (hN : 0 < N) (hk : nd K ι < k) (g : GA K ι) {σ : ℝ} (hw : w.re ≤ σ) {τ : ℝ} (hτ : 0 < τ) :
    ‖RankinSelbergTheory.th Φ (scA (aI τ) * g) * Complex.exp (w * τ)‖ ≤ cT K ι k * C * N ^ k * mv g ^ (-k) * Real.exp ((σ - k) * τ) :=
  (h.th_a hN hk g w τ).trans (mul_le_mul_of_nonneg_left (by gcongr) (h.cst g))
theorem a_cont : Continuous fun τ : ℝ => (scA (aI τ) : GA K ι) := continuous_adelicScalar.comp continuous_archimedeanScalarIdele
theorem continuous_theta_mul_exp_family {X : Type*} [TopologicalSpace X] {F : X → AdelicRowVector K ι → ℂ} (h : Fam k F) (hk : nd K ι < k) {γ : X → GA K ι}
    (hγ : Continuous γ) {w : X → ℂ} (hw : Continuous w) :
    Continuous fun p : X × ℝ => th (F p.1) (scA (aI p.2) * γ p.1) * Complex.exp (w p.1 * p.2) :=
  (th_cont (h.comp continuous_fst) hk ((a_cont.comp continuous_snd).mul (hγ.comp continuous_fst))).mul (by fun_prop)
theorem continuous_theta_mul_exp (hc : Continuous Φ) (h : Bd N k C Φ) (hN : 0 < N) (hk : nd K ι < k) (g : GA K ι) (w : ℂ) :
    Continuous fun τ : ℝ => th Φ (scA (aI τ) * g) * Complex.exp (w * τ) :=
  (th_cont (.const hc h hN) hk (a_cont.mul continuous_const)).mul (by fun_prop)
theorem integrableOn_theta_mul_exp_Ioi (hc : Continuous Φ) (h : Bd N k C Φ) (hN : 0 < N) (hk : nd K ι < k) (g : GA K ι) (hw : w.re < k) :
    IntegrableOn (fun τ : ℝ => th Φ (scA (aI τ) * g) * Complex.exp (w * τ)) (Ioi 0) :=
  ((integrableOn_exp_mul_Ioi (sub_neg.2 hw) 0).const_mul _).mono' (continuous_theta_mul_exp hc h hN hk g w).aestronglyMeasurable
    (.of_forall (h.th_a hN hk g w))
theorem norm_Ep_le (h : Bd N k C Φ) (hN : 0 < N) (hk : nd K ι < k) (g : GA K ι) {σ : ℝ} (hw : w.re ≤ σ) (hσ : σ < k) :
    ‖Ep Φ w g‖ ≤ cT K ι k * C * N ^ k * mv g ^ (-k) / (k - σ) := by
  refine (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi (sub_neg.2 hσ) 0).const_mul _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun τ hτ => h.th_a' hN hk g hw hτ)).trans_eq ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (sub_neg.2 hσ), mul_zero, Real.exp_zero, ← neg_sub k, neg_div_neg_eq]; ring
theorem continuous_thetaMellinPositivePart {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {F : X → AdelicRowVector K ι → ℂ} (h : Fam k F) (hk : nd K ι < k)
    {γ : X → GA K ι} (hγ : Continuous γ) {w : X → ℂ} (hw : Continuous w) (hw' : ∀ p, (w p).re < k) :
    Continuous fun p => Ep (F p) (w p) (γ p) := continuous_iff_continuousAt.2 fun p => by
  obtain ⟨N, C, hN, e⟩ := h.2 p
  obtain ⟨S, hS, e'⟩ := exists_compact_mem_nhds (γ p)
  obtain ⟨δ, δ0, hδ⟩ := mv_low hS
  obtain ⟨σ, h1, h2⟩ := exists_between (hw' p)
  have c := continuous_theta_mul_exp_family h hk hγ hw
  refine continuousAt_of_dominated (F := fun q (τ : ℝ) => th (F q) (scA (aI τ) * γ q) * Complex.exp (w q * τ))
    (bound := fun τ => cT K ι k * C * N ^ k * δ ^ (-k) * Real.exp ((σ - k) * τ))
    (.of_forall fun q => (c.comp (Continuous.prodMk_right q)).aestronglyMeasurable) ?_
    ((integrableOn_exp_mul_Ioi (sub_neg.2 h2) 0).const_mul _) (.of_forall fun τ => (c.comp (Continuous.prodMk_left τ)).continuousAt)
  filter_upwards [e, hγ.continuousAt.eventually e', (Complex.continuous_re.comp hw).continuousAt.eventually (eventually_le_nhds h1)]
    with q a b d
  refine (ae_restrict_mem measurableSet_Ioi).mono fun τ hτ => (a.th_a' hN hk _ d hτ).trans ?_
  have := zero_le_cT (K := K) (ι := ι) k; have := a.nonneg
  gcongr _ * ?_ * _
  exact Real.rpow_le_rpow_of_nonpos δ0 (hδ _ b) (neg_nonpos.2 (zero_le_nd.trans hk.le))
theorem differentiableOn_thetaMellinPositivePart (hc : Continuous Φ) (h : Bd N k C Φ) (hN : 0 < N) (hk : nd K ι < k) (g : GA K ι) :
    DifferentiableOn ℂ (fun w => Ep Φ w g) {w | w.re < k} :=
  holo_int (isOpen_lt Complex.continuous_re continuous_const) (fun τ => Differentiable.differentiableOn (by fun_prop))
    (fun w _ => (continuous_theta_mul_exp hc h hN hk g w).aestronglyMeasurable) fun w hw => by
      obtain ⟨σ, h1, h2⟩ := exists_between (show w.re < k from hw)
      exact ⟨_, (integrableOn_exp_mul_Ioi (sub_neg.2 h2) 0).const_mul _, _,
        Complex.continuous_re.continuousAt.eventually (eventually_le_nhds h1),
        (ae_restrict_mem measurableSet_Ioi).mono fun τ hτ s hs => h.th_a' hN hk g hs hτ⟩
theorem Rap.differentiable_thetaMellinPositivePart (h : Rap Φ) (g : GA K ι) : Differentiable ℂ fun w => Ep Φ w g := fun w => by
  obtain ⟨hc, N, hN, h⟩ := h
  obtain ⟨C, hC⟩ := h (max (nd K ι) w.re + 1)
  exact (RankinSelbergTheory.differentiableOn_thetaMellinPositivePart hc hC hN ((le_max_left _ _).trans_lt (lt_add_one _)) g).differentiableAt
    ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds
      (show w.re < _ from (le_max_right _ _).trans_lt (lt_add_one _)))
theorem integrable_theta_mul_exp (hc : Continuous Φ) (h : Bd N k C Φ) (hN : 0 < N) (g : GA K ι) (hw : nd K ι < w.re) (hw' : w.re < k) :
    Integrable fun τ : ℝ => th Φ (scA (aI τ) * g) * Complex.exp (w * τ) := by
  obtain ⟨r, h1, h2⟩ := exists_between hw
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact .union (((integrableOn_exp_mul_Iic (sub_pos.2 h2) 0).const_mul _).mono'
    (continuous_theta_mul_exp hc h hN (hw.trans hw') g w).aestronglyMeasurable (.of_forall ((h.mono' (h2.trans hw').le).th_a hN h1 g w)))
    (integrableOn_theta_mul_exp_Ioi hc h hN (hw.trans hw') g hw')
theorem a_mul (σ τ : ℝ) (g : GA K ι) : scA (aI τ) * (scA (aI σ) * g) = scA (aI (τ + σ)) * g := by
  rw [archimedeanScalarIdele_add, adelicScalar_mul, mul_assoc]
theorem thetaMellin_splitCentre_mul (Φ : AdelicRowVector K ι → ℂ) (w : ℂ) (σ : ℝ) (g : GA K ι) : E0 Φ w (scA (aI σ) * g) = Complex.exp (-w * σ) * E0 Φ w g := by
  rw [E0, E0, ← integral_const_mul, ← integral_add_right_eq_self
    (fun τ : ℝ => Complex.exp (-w * σ) * (th Φ (scA (aI τ) * g) * Complex.exp (w * τ))) σ]
  refine integral_congr_ae (.of_forall fun τ => ?_)
  simp only [a_mul]
  rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
theorem thetaMellin_eq_positivePart_add (hc : Continuous Φ) (h : Bd N k C Φ) (h' : Bd N' k C' (FT Φ)) (hN : 0 < N) (hN' : 0 < N') {g : GA K ι}
    (hg : ad g = 1) (hw : nd K ι < w.re) (hw' : w.re < k) :
    E0 Φ w g = Ep Φ w g + Ep (FT Φ) (nd K ι - w) (iT g) + FT Φ 0 / (w - nd K ι) - Φ 0 / w := by
  have hk := hw.trans hw'
  have n0 := zero_le_nd (K := K) (ι := ι)
  have i := integrable_theta_mul_exp hc h hN g hw hw'
  have r1 : ((nd K ι : ℂ) - w).re < 0 := by simpa using hw
  have r2 : (-w).re < 0 := by simpa using n0.trans_lt hw
  have i1 := integrableOn_theta_mul_exp_Ioi (continuous_adelicFourierTransform (h.int hN hk hc.aestronglyMeasurable)) h' hN' hk (iT g) (r1.trans (n0.trans_lt hk))
  have i2 := (integrableOn_exp_mul_complex_Ioi r1 0).const_mul (FT Φ 0)
  have i3 := (integrableOn_exp_mul_complex_Ioi r2 0).const_mul (Φ 0)
  rw [E0, ← intervalIntegral.integral_Iic_add_Ioi i.integrableOn i.integrableOn (b := 0)]
  have := integral_comp_neg_Ioi 0 fun τ : ℝ => th Φ (scA (aI τ) * g) * Complex.exp (w * τ)
  rw [neg_zero] at this
  rw [← this, integral_congr_ae (g := fun τ : ℝ => th (FT Φ) (scA (aI τ) * iT g) * Complex.exp ((nd K ι - w) * τ) +
      FT Φ 0 * Complex.exp ((nd K ι - w) * τ) - Φ 0 * Complex.exp (-w * τ)) (.of_forall fun τ => ?_),
    integral_sub (by exact i1.add i2) i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_exp_mul_complex_Ioi r1, integral_exp_mul_complex_Ioi r2, Ep, Ep, ← neg_sub w, neg_div_neg_eq, neg_div_neg_eq]
  · simp; ring
  · beta_reduce
    rw [th_poisson hc h h' hN hN' hk, adelicInvTranspose_mul, iT_scA_eq_scA_inv, ← aI_neg_eq_inv, neg_neg, ad_mul, hg, mul_one, ad_a, Complex.ofReal_exp,
      ← Complex.exp_neg, sub_mul ((nd K ι : ℂ)), Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]
    push_cast; simp only [mul_neg, neg_neg, neg_mul]; ring
theorem thetaMellin_eq_continuation_of_bound (hc : Continuous Φ) (h : Bd N k C Φ) (h' : Bd N' k C' (FT Φ)) (hN : 0 < N) (hN' : 0 < N') (g : GA K ι)
    (hw : nd K ι < w.re) (hw' : w.re < k) : E0 Φ w g = E0c Φ w g := by
  rw [E0c, ← thetaMellin_eq_positivePart_add hc h h' hN hN' (absDet_normOneProjection g) hw hw', ← thetaMellin_splitCentre_mul, adelicScalar_mul_normOneProj]
theorem RapidDecayWithFourier.thetaMellin_eq_continuation (h : RapidDecayWithFourier Φ) (g : GA K ι) (hw : nd K ι < w.re) : E0 Φ w g = E0c Φ w g :=
  let ⟨_, hN, e⟩ := h.bd; let ⟨_, a, b⟩ := e (w.re + 1); RankinSelbergTheory.thetaMellin_eq_continuation_of_bound h.1.1 a b hN hN g hw (lt_add_one _)
theorem sc_rat (t : IdeleGroup₃ K) (γ : GL ι K) (g : GA K ι) : scA t * (rationalToAdelicGL₄ K ι γ * g) = rationalToAdelicGL₄ K ι γ * (scA t * g) := by
  rw [← mul_assoc, adelicScalar_comm, mul_assoc]
theorem Ep_ratG_mul (Φ : AdelicRowVector K ι → ℂ) (w : ℂ) (γ : GL ι K) (g : GA K ι) : Ep Φ w (rationalToAdelicGL₄ K ι γ * g) = Ep Φ w g := by
  simp only [Ep, sc_rat, th_rat]
theorem thetaMellin_rationalGL_mul (Φ : AdelicRowVector K ι → ℂ) (w : ℂ) (γ : GL ι K) (g : GA K ι) : E0 Φ w (rationalToAdelicGL₄ K ι γ * g) = E0 Φ w g := by
  simp only [E0, sc_rat, th_rat]
theorem Ep_comp_neg (Φ : AdelicRowVector K ι → ℂ) (w : ℂ) (g : GA K ι) : Ep (fun x => Φ (-x)) w g = Ep Φ w g := by simp only [Ep, th_neg]
theorem Ep_mul_eq_comp_act (Φ : AdelicRowVector K ι → ℂ) (w : ℂ) (g h : GA K ι) : Ep Φ w (g * h) = Ep (fun x => Φ (act x h)) w g := by
  simp only [Ep, ← mul_assoc, th_act Φ _ h]
theorem centralCoord_rationalGL_mul (γ : GL ι K) (g : GA K ι) : tG (rationalToAdelicGL₄ K ι γ * g) = tG g := by rw [logNormDet_mul, tG_eq_zero_of_ad_eq_one (ad_rat γ), zero_add]
theorem pj_ratG_mul (γ : GL ι K) (g : GA K ι) : (pj (rationalToAdelicGL₄ K ι γ * g)).1 = rationalToAdelicGL₄ K ι γ * (pj g).1 := by
  rw [normOneProj_mul, Subgroup.coe_mul, pj_eq_self_of_ad_eq_one (ad_rat γ)]
theorem thetaMellinContinuation_rationalGL_mul (Φ : AdelicRowVector K ι → ℂ) (w : ℂ) (γ : GL ι K) (g : GA K ι) : E0c Φ w (rationalToAdelicGL₄ K ι γ * g) = E0c Φ w g := by
  simp only [E0c, centralCoord_rationalGL_mul, pj_ratG_mul, adelicInvTranspose_mul, iT_ratG, Ep_ratG_mul]
theorem thetaMellinContinuation_functional_equation (h : FT (FT Φ) = fun x => Φ (-x)) (w : ℂ) (g : GA K ι) :
    E0c Φ w g = (ad g : ℂ)⁻¹ * E0c (FT Φ) (nd K ι - w) (iT g) := by
  rw [E0c, E0c, h, Ep_comp_neg, pj_iT_fst, adelicInvTranspose_adelicInvTranspose, tG_iT_eq_neg, ad_eq, Complex.ofReal_exp, ← Complex.exp_neg, ← mul_assoc, ← Complex.exp_add,
    sub_sub_cancel, sub_sub_cancel_left, ← neg_sub w, div_neg, div_neg]
  beta_reduce
  rw [neg_zero]
  congr 1
  · congr 1; push_cast; ring
  · ring
end RankinSelbergTheory
