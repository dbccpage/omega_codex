import Gln.AnabelianGeometry.RiemannExistence.Analysis.CauchyRiemannSolution.Traces

noncomputable section

namespace NonPolarizableAndCovers

open MeasureTheory Complex Metric Set Filter Topology
open scoped Classical ENNReal InnerProductSpace ComplexConjugate

theorem L2_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  have : ∀ᵐ x ∂μ, ⟪(hf.toLp f : α → ℂ) x, (hf.toLp f : α → ℂ) x⟫_ℂ = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K]; norm_cast
  rw [integral_congr_ae this, integral_complex_ofReal]; simp

theorem L2_inner_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} (v w : Lp ℂ 2 μ) :
    ⟪v, w⟫_ℂ = ∫ x, conj ((v : α → ℂ) x) * (w : α → ℂ) x ∂μ := by
  rw [L2.inner_def]
  congr 1; funext x; simp only [RCLike.inner_apply]; try ring

variable {S : Set ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Base S}

theorem trY_of_isEmpty [IsEmpty Y] (b : Y → ℝ) (z : ℂ) : trY p b z = 0 := by
  unfold trY; split_ifs
  · rfl
  · rw [Set.eq_empty_of_isEmpty (p ⁻¹' _), finsum_mem_empty]

theorem complexTrace_of_isEmpty [IsEmpty Y] (b : Y → ℂ) (z : ℂ) : fibreTrace₂ p b z = 0 := by
  unfold fibreTrace₂; split_ifs
  · rfl
  · rw [Set.eq_empty_of_isEmpty (p ⁻¹' _), finsum_mem_empty]

def testSub (p : Y → Base S) : Submodule ℂ (Y → ℂ) where
  carrier := {a | SmoothY p a ∧ HasCompactSupport a}
  add_mem' := fun {a b} ha hb => ⟨fun V s h => (ha.1 V s h).add (hb.1 V s h), ha.2.add hb.2⟩
  zero_mem' := ⟨fun V s h => contDiffOn_const, HasCompactSupport.zero⟩
  smul_mem' := fun c a ha => ⟨fun V s h => (ha.1 V s h).const_smul c, ha.2.smul_left⟩

theorem exists_extend {D H : Type*} [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : D →ₗ[ℂ] H) (Λ : D →ₗ[ℂ] ℂ) (C : ℝ)
    (hb : ∀ a, ‖Λ a‖ ≤ C * ‖T a‖) : ∃ v : H, ∀ a, ⟪v, T a⟫_ℂ = Λ a := by
  have hker : LinearMap.ker T ≤ LinearMap.ker Λ := fun a ha => by
    rw [LinearMap.mem_ker] at ha ⊢
    have := hb a; rw [ha, norm_zero, mul_zero] at this; exact norm_le_zero_iff.1 this
  let f₀ : LinearMap.range T →ₗ[ℂ] ℂ :=
    ((LinearMap.ker T).liftQ Λ hker).comp (T.quotKerEquivRange.symm : LinearMap.range T →ₗ[ℂ] _)
  have hf₀ : ∀ a, f₀ ⟨T a, LinearMap.mem_range_self T a⟩ = Λ a := fun a => by
    have : T.quotKerEquivRange.symm ⟨T a, LinearMap.mem_range_self T a⟩ =
        Submodule.Quotient.mk a := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [f₀, LinearMap.comp_apply, LinearEquiv.coe_coe, this, Submodule.liftQ_apply]
  have hf₀b : ∀ w, ‖f₀ w‖ ≤ C * ‖w‖ := by
    rintro ⟨_, a, rfl⟩; rw [hf₀]; exact hb a
  obtain ⟨φ, hφ, -⟩ := exists_extension_norm_eq (LinearMap.range T) (f₀.mkContinuous C hf₀b)
  refine ⟨(InnerProductSpace.toDual ℂ H).symm φ, fun a => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  have := hφ ⟨T a, LinearMap.mem_range_self T a⟩
  simp only at this
  rw [this, LinearMap.mkContinuous_apply, hf₀]

theorem solve_dbar_of_ineq (hc : Cov S Y p)
    (hineq : ∀ a : Y → ℂ, SmoothY p a → HasCompactSupport a → ∀ R : ℝ, 0 ≤ R →
      Integrable (fun z : ℂ => (1 + ‖(z : ℂ)‖ ^ 2) * trY p (fun y => ‖dbarOnCover p a y‖ ^ 2) z) ∧
      ∫ z in closedBall (0 : ℂ) R, trY p (fun y => ‖a y‖ ^ 2) z ≤
        (1 + R) ^ 2 * ∫ z, (1 + ‖(z : ℂ)‖ ^ 2) * trY p (fun y => ‖dbarOnCover p a y‖ ^ 2) z)
    (g : Y → ℂ) (hg : SmoothY p g) (hs : HasCompactSupport g) :
    ∃ u : Y → ℂ, LocIntY p Set.univ u ∧
      Integrable (fun z : ℂ => trY p (fun y => ‖u y‖ ^ 2) z / (1 + ‖(z : ℂ)‖ ^ 2)) ∧
      ∀ a : Y → ℂ, SmoothY p a → HasCompactSupport a →
        ∫ z, fibreTrace₂ p (fun y => u y * dbarOnCover p a y) z = - ∫ z, fibreTrace₂ p (fun y => g y * a y) z := by
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y0⟩⟩
  · refine ⟨fun _ => 0, fun V s _ _ => (IsEmpty.false (s 0)).elim, ?_, fun a _ _ => ?_⟩
    · simp only [trY_of_isEmpty, zero_div]; exact integrable_zero _ _ _
    · simp only [complexTrace_of_isEmpty, integral_zero, neg_zero]
  obtain ⟨sh⟩ := exists_sheets hc y0
  have hpc : Continuous fun y => ((p y : Base S) : ℂ) :=
    continuous_subtype_val.comp hc.cov.continuous
  obtain ⟨R, hR0, hRK⟩ : ∃ R : ℝ, 0 ≤ R ∧
      ∀ y ∈ tsupport g, ((p y : Base S) : ℂ) ∈ closedBall (0 : ℂ) R := by
    have hK : IsCompact ((fun y => ((p y : Base S) : ℂ)) '' tsupport g) :=
      hs.isCompact.image hpc
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    exact ⟨max r 0, le_max_right _ _, fun y hy =>
      closedBall_subset_closedBall (le_max_left _ _) (hr ⟨y, hy, rfl⟩)⟩
  let ρh : ℂ → ℝ := fun z => Real.sqrt (1 + ‖z‖ ^ 2)
  have hρsq : ∀ z, ρh z ^ 2 = 1 + ‖z‖ ^ 2 := fun z => Real.sq_sqrt (by positivity)
  have hρpos : ∀ z, 0 < ρh z := fun z => Real.sqrt_pos.2 (by positivity)
  have hρc : Continuous ρh := (continuous_const.add (continuous_norm.pow 2)).sqrt
  have hcs : ∀ {a : Y → ℂ}, SmoothY p a → ∀ n j, j < sh.d n →
      ContinuousOn (a ∘ sh.s n j) (sh.O n) :=
    fun ha n j hj => (ha _ _ (sh.sec n j hj)).continuousOn
  let TY : (Y → ℂ) → Y → ℂ := fun a y => (ρh (p y : ℂ) : ℂ) * dbarOnCover p a y
  let AR : (Y → ℂ) → Y → ℂ := fun a y =>
    (closedBall (0 : ℂ) R).indicator (fun _ => (1 : ℂ)) (p y : ℂ) * a y
  have hTY : ∀ a, SmoothY p a → HasCompactSupport a →
      MemLp (sh.lift (TY a)) 2 sh.ν ∧ ∫ x, ‖sh.lift (TY a) x‖ ^ 2 ∂sh.ν =
        ∫ z, (1 + ‖(z : ℂ)‖ ^ 2) * trY p (fun y => ‖dbarOnCover p a y‖ ^ 2) z := by
    intro a ha has
    have htr : (trY p fun y => ‖TY a y‖ ^ 2) =
        fun z => (1 + ‖z‖ ^ 2) * trY p (fun y => ‖dbarOnCover p a y‖ ^ 2) z := by
      funext z
      rw [← sh.trY_comp_proj_mul (fun z => 1 + ‖z‖ ^ 2)]
      congr 1; funext y
      simp only [TY, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρpos _), mul_pow,
        hρsq]
    have hm : AEStronglyMeasurable (sh.lift (TY a)) sh.ν := by
      refine sh.aestronglyMeasurable_lift _ fun n j hj => ?_
      exact ((Complex.continuous_ofReal.comp (hρc.comp hpc)).comp_continuousOn
        (sh.sec n j hj).2.2.1).mul (sh.dbar_lift_cont hc ha n j hj)
    have := sh.memLp_two_lift_and_integral_norm_sq_eq (TY a) hm (by rw [htr]; exact (hineq a ha has 0 le_rfl).1)
    rw [htr] at this; exact this
  have hAR : ∀ a, SmoothY p a → HasCompactSupport a →
      MemLp (sh.lift (AR a)) 2 sh.ν ∧ ∫ x, ‖sh.lift (AR a) x‖ ^ 2 ∂sh.ν =
        ∫ z in closedBall (0 : ℂ) R, trY p (fun y => ‖a y‖ ^ 2) z := by
    intro a ha has
    have hind : ∀ w : ℂ, ‖(closedBall (0 : ℂ) R).indicator (fun _ => (1 : ℂ)) w‖ ^ 2 =
        (closedBall (0 : ℂ) R).indicator (fun _ => (1 : ℝ)) w := by
      intro w; by_cases hw : w ∈ closedBall (0 : ℂ) R <;> simp [hw]
    have htr : (trY p fun y => ‖AR a y‖ ^ 2) = fun z =>
        (closedBall (0 : ℂ) R).indicator (fun _ => (1 : ℝ)) z * trY p (fun y => ‖a y‖ ^ 2) z := by
      funext z
      rw [← sh.trY_comp_proj_mul]
      congr 1; funext y
      simp only [AR, norm_mul, mul_pow, hind]
    have htr' : (fun z => (closedBall (0 : ℂ) R).indicator (fun _ => (1 : ℝ)) z *
        trY p (fun y => ‖a y‖ ^ 2) z) = (closedBall (0 : ℂ) R).indicator
          (trY p fun y => ‖a y‖ ^ 2) := by
      funext z; by_cases hz : z ∈ closedBall (0 : ℂ) R <;> simp [hz]
    have hm : AEStronglyMeasurable (sh.lift (AR a)) sh.ν := by
      rw [sh.aestronglyMeasurable_sheets_iff]; intro k
      have h1 := sh.aestronglyMeasurable_sheets_iff.1 (sh.aestronglyMeasurable_lift a (hcs ha)) k
      have h0 : Measurable ((closedBall (0 : ℂ) R).indicator (fun _ => (1 : ℂ))) :=
        measurable_const.indicator measurableSet_closedBall
      refine (h0.aestronglyMeasurable.mul h1).congr ?_
      refine ae_restrict_of_forall_mem (sh.Q_meas k) fun z hz => ?_
      simp only [Sheets.lift, AR, sh.ps hz, Pi.mul_apply]
    have := sh.memLp_two_lift_and_integral_norm_sq_eq (AR a) hm (by
      rw [htr, htr']
      exact (sh.integrable_trY_norm_sq hc a has (hcs ha)).indicator measurableSet_closedBall)
    rw [htr, htr', integral_indicator measurableSet_closedBall] at this
    exact this
  have hgm : AEStronglyMeasurable (sh.lift g) sh.ν := sh.aestronglyMeasurable_lift g (hcs hg)
  have hg2 := (sh.memLp_two_lift_and_integral_norm_sq_eq g hgm (sh.integrable_trY_norm_sq hc g hs (hcs hg))).1
  have hgc : MemLp (fun x => conj (sh.lift g x)) 2 sh.ν :=
    hg2.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hgm)
      (ae_of_all _ fun x => (Complex.norm_conj _).symm)
  let D := testSub p
  have hD : ∀ a : D, SmoothY p (a : Y → ℂ) ∧ HasCompactSupport (a : Y → ℂ) := fun a => a.2
  let T : D →ₗ[ℂ] Lp ℂ 2 sh.ν :=
    { toFun := fun a => (hTY a (hD a).1 (hD a).2).1.toLp _
      map_add' := fun a b => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
        simp only [Sheets.lift, TY, Submodule.coe_add, Pi.add_apply, dbarOnCover_add (hD a).1 (hD b).1,
          mul_add]
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
        simp only [Sheets.lift, TY, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
          dbarOnCover_smul (hD a).1]
        ring }
  let A : D →ₗ[ℂ] Lp ℂ 2 sh.ν :=
    { toFun := fun a => (hAR a (hD a).1 (hD a).2).1.toLp _
      map_add' := fun a b => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
        simp only [Sheets.lift, AR, Submodule.coe_add, Pi.add_apply, mul_add]
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
        simp only [Sheets.lift, AR, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring }
  let G : Lp ℂ 2 sh.ν := hgc.toLp _
  let Λ : D →ₗ[ℂ] ℂ := (innerₛₗ ℂ G).comp A
  have hTn : ∀ a : D, ‖T a‖ ^ 2 =
      ∫ z, (1 + ‖(z : ℂ)‖ ^ 2) * trY p (fun y => ‖dbarOnCover p a y‖ ^ 2) z := fun a => by
    show ‖(hTY a (hD a).1 (hD a).2).1.toLp _‖ ^ 2 = _
    rw [L2_norm_sq]; exact (hTY a (hD a).1 (hD a).2).2
  have hAn : ∀ a : D, ‖A a‖ ^ 2 =
      ∫ z in closedBall (0 : ℂ) R, trY p (fun y => ‖(a : Y → ℂ) y‖ ^ 2) z := fun a => by
    show ‖(hAR a (hD a).1 (hD a).2).1.toLp _‖ ^ 2 = _
    rw [L2_norm_sq]; exact (hAR a (hD a).1 (hD a).2).2
  have hAT : ∀ a : D, ‖A a‖ ≤ (1 + R) * ‖T a‖ := fun a => by
    have h := (hineq a (hD a).1 (hD a).2 R hR0).2
    rw [← hAn, ← hTn] at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1
      (by rw [mul_pow]; exact h)
  have hb : ∀ a, ‖Λ a‖ ≤ (‖G‖ * (1 + R)) * ‖T a‖ := fun a => by
    calc ‖Λ a‖ = ‖⟪G, A a⟫_ℂ‖ := rfl
      _ ≤ ‖G‖ * ‖A a‖ := norm_inner_le_norm _ _
      _ ≤ ‖G‖ * ((1 + R) * ‖T a‖) := mul_le_mul_of_nonneg_left (hAT a) (norm_nonneg _)
      _ = _ := by ring
  obtain ⟨v, hv⟩ := exists_extend T Λ _ hb
  have hΛ : ∀ a : D, Λ a = ∫ z, fibreTrace₂ p (fun y => g y * (a : Y → ℂ) y) z := fun a => by
    have hAe := (hAR a (hD a).1 (hD a).2).1.coeFn_toLp
    have hGe := hgc.coeFn_toLp
    have hprod : (fun x => conj ((G : (ℕ × ℕ) × ℂ → ℂ) x) * (A a : (ℕ × ℕ) × ℂ → ℂ) x)
        =ᵐ[sh.ν] sh.lift (fun y => g y * (a : Y → ℂ) y) := by
      filter_upwards [hAe, hGe, sh.ae_ν] with x h1 h2 h3
      show conj ((G : (ℕ × ℕ) × ℂ → ℂ) x) *
        ((hAR a (hD a).1 (hD a).2).1.toLp _ : (ℕ × ℕ) × ℂ → ℂ) x = _
      rw [h1, h2]
      simp only [Sheets.lift, AR, Complex.conj_conj, sh.ps h3]
      by_cases hx : x.2 ∈ closedBall (0 : ℂ) R
      · simp [hx]
      · have : g (sh.s x.1.1 x.1.2 x.2) = 0 := image_eq_zero_of_notMem_tsupport fun hy =>
          hx (by have := hRK _ hy; rwa [sh.ps h3] at this)
        simp [hx, this]
    have hint0 : Integrable
        (fun x => conj ((G : (ℕ × ℕ) × ℂ → ℂ) x) * (A a : (ℕ × ℕ) × ℂ → ℂ) x) sh.ν := by
      refine (L2.integrable_inner (𝕜 := ℂ) G (A a)).congr (ae_of_all _ fun x => ?_)
      simp only [RCLike.inner_apply]; try ring
    show ⟪G, A a⟫_ℂ = _
    rw [sh.core_int _ (hint0.congr hprod), ← integral_congr_ae hprod, ← L2_inner_eq]
  have hVm : AEStronglyMeasurable (v : (ℕ × ℕ) × ℂ → ℂ) sh.ν := Lp.aestronglyMeasurable v
  have hVk := sh.aestronglyMeasurable_sheets_iff.1 hVm
  let idx : Y → ℕ × ℕ := fun y => if h : ∃ k, ((p y : Base S) : ℂ) ∈ sh.Q k ∧
      sh.s k.1 k.2 (p y) = y then Classical.choose h else (0, 0)
  have hidx : ∀ k z, z ∈ sh.Q k → idx (sh.s k.1 k.2 z) = k := by
    intro k z hz
    have hp := sh.ps hz
    have hex : ∃ k', ((p (sh.s k.1 k.2 z) : Base S) : ℂ) ∈ sh.Q k' ∧
        sh.s k'.1 k'.2 (p (sh.s k.1 k.2 z)) = sh.s k.1 k.2 z :=
      ⟨k, by rw [hp]; exact hz, by rw [hp]⟩
    simp only [idx, dif_pos hex]
    have hspec := Classical.choose_spec hex
    generalize Classical.choose hex = k' at hspec ⊢
    obtain ⟨h1, h2⟩ := hspec
    rw [hp] at h1 h2
    obtain ⟨hk1, hP1⟩ := sh.mem_Q h1
    obtain ⟨hk2, hP2⟩ := sh.mem_Q hz
    have hn := sh.P_unique hP1 hP2
    have hj := sh.inj k.1 z (sh.Q_O hz) k'.2 k.2 (by have := hk1; rw [hn] at this; exact this) hk2
      (by have := h2; rw [hn] at this; exact this)
    exact Prod.ext hn hj
  let u : Y → ℂ := fun y =>
    -((ρh (p y : ℂ) : ℂ)) * conj ((v : (ℕ × ℕ) × ℂ → ℂ) (idx y, (p y : ℂ)))
  have hu : ∀ k z, z ∈ sh.Q k →
      u (sh.s k.1 k.2 z) = -((ρh z : ℂ)) * conj ((v : (ℕ × ℕ) × ℂ → ℂ) (k, z)) := by
    intro k z hz; simp only [u, hidx k z hz, sh.ps hz]
  have hint_u : Integrable (fun z : ℂ => trY p (fun y => ‖u y‖ ^ 2) z / (1 + ‖(z : ℂ)‖ ^ 2)) := by
    let Gu : Y → ℝ := fun y => ‖u y‖ ^ 2 / (1 + ‖((p y : Base S) : ℂ)‖ ^ 2)
    have hGe : sh.lift Gu =ᵐ[sh.ν] fun x => ‖(v : (ℕ × ℕ) × ℂ → ℂ) x‖ ^ 2 := by
      filter_upwards [sh.ae_ν] with x hx
      obtain ⟨k, z⟩ := x
      simp only [Sheets.lift, Gu, hu k z hx, sh.ps hx, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (hρpos _), Complex.norm_conj, mul_pow, hρsq]
      field_simp
    have hGm : AEStronglyMeasurable (sh.lift Gu) sh.ν := (hVm.norm.pow 2).congr hGe.symm
    obtain ⟨hl, hmeas⟩ := sh.core_lint Gu (fun y => by positivity) hGm
    have hVi : Integrable (fun x => ‖(v : (ℕ × ℕ) × ℂ → ℂ) x‖ ^ 2) sh.ν :=
      (memLp_two_iff_integrable_sq_norm hVm).1 (Lp.memLp v)
    have hfin : ∫⁻ z, ENNReal.ofReal (trY p Gu z) < ∞ := by
      rw [hl, lintegral_congr_ae (hGe.mono fun x hx => by rw [hx])]
      exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => by positivity)).1 hVi.2
    have hI : Integrable (trY p Gu) := ⟨hmeas, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ (sh.trY_nonneg fun y => by positivity))).2 hfin⟩
    refine hI.congr (ae_of_all _ fun z => ?_)
    show trY p Gu z = trY p (fun y => ‖u y‖ ^ 2) z / (1 + ‖z‖ ^ 2)
    have := sh.trY_comp_proj_mul (fun z : ℂ => (1 + ‖z‖ ^ 2)⁻¹) (fun y => ‖u y‖ ^ 2) z
    have hGu : Gu = fun y => (1 + ‖((p y : Base S) : ℂ)‖ ^ 2)⁻¹ * ‖u y‖ ^ 2 :=
      funext fun y => by simp only [Gu]; ring
    rw [hGu]; beta_reduce at this; rw [this]; ring
  have hloc : LocIntY p Set.univ u := by
    intro V' s' hs' _
    have hzS : ∀ z ∈ V', z ∉ S := fun z hz h =>
      (Set.eq_empty_iff_forall_notMem.1 hs'.2.1) z ⟨hz, h⟩
    rw [locallyIntegrableOn_iff hs'.1.isLocallyClosed]
    intro K hKV hK
    let W : ℕ × ℕ → Set ℂ := fun k => {z | z ∈ V' ∧ z ∈ sh.Q k ∧ s' z = sh.s k.1 k.2 z}
    have hWm : ∀ k, MeasurableSet (W k) := by
      intro k
      by_cases hk : k.2 < sh.d k.1
      · have ho : IsOpen {z | z ∈ V' ∧ z ∈ sh.O k.1 ∧ s' z = sh.s k.1 k.2 z} := by
          rw [isOpen_iff_mem_nhds]
          rintro z ⟨h1, h2, h3⟩
          filter_upwards [hs'.1.mem_nhds h1, (sh.isOpen _).mem_nhds h2,
            locSec_eventuallyEq hc hs' (sh.sec _ _ hk) h1 h2 h3] with w hw1 hw2 hw3
          exact ⟨hw1, hw2, hw3⟩
        have : W k = sh.Q k ∩ {z | z ∈ V' ∧ z ∈ sh.O k.1 ∧ s' z = sh.s k.1 k.2 z} := by
          ext z; simp only [W, mem_setOf_eq, mem_inter_iff]
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, sh.Q_O h2, h3⟩
          · rintro ⟨h2, h1, -, h3⟩; exact ⟨h1, h2, h3⟩
        rw [this]; exact (sh.Q_meas k).inter ho.measurableSet
      · have : W k = ∅ := by
          ext z; simp only [W, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
          intro _ hq; exact absurd (sh.mem_Q hq).1 hk
        rw [this]; exact MeasurableSet.empty
    have hWc : V' ⊆ ⋃ k, W k := by
      intro z hz
      obtain ⟨n, hn⟩ := sh.P_cover (hzS z hz)
      obtain ⟨j, hj, he⟩ := sh.surj n z (sh.P_sub n hn) (s' z) (hs'.2.2.2 z hz)
      have hq : z ∈ sh.Q (n, j) := by simp only [Sheets.Q, hj, if_true]; exact hn
      exact mem_iUnion.2 ⟨(n, j), hz, hq, he.symm⟩
    have hmW : AEStronglyMeasurable (u ∘ s') (volume.restrict (⋃ k, W k)) := by
      rw [aestronglyMeasurable_iUnion_iff]
      intro k
      have h1 : AEStronglyMeasurable (fun z => -((ρh z : ℂ)) * conj ((v : (ℕ × ℕ) × ℂ → ℂ) (k, z)))
          (volume.restrict (W k)) :=
        (((Complex.continuous_ofReal.comp hρc).neg.aestronglyMeasurable).mul
          (Complex.continuous_conj.comp_aestronglyMeasurable (hVk k))).mono_measure
          (Measure.restrict_mono (fun z hz => hz.2.1) le_rfl)
      refine h1.congr (ae_restrict_of_forall_mem (hWm k) fun z hz => ?_)
      simp only [Function.comp_apply, hz.2.2, hu k z hz.2.1]
    have hmK : AEStronglyMeasurable (u ∘ s') (volume.restrict K) := hmW.mono_set (hKV.trans hWc)
    have hbd : ∀ z ∈ V', ‖u (s' z)‖ ≤
        1 + (1 + ‖z‖ ^ 2) * (trY p (fun y => ‖u y‖ ^ 2) z / (1 + ‖z‖ ^ 2)) := by
      intro z hz
      rw [mul_div_cancel₀ _ (by positivity)]
      obtain ⟨n, hn⟩ := sh.cover z (hzS z hz)
      obtain ⟨j, hj, he⟩ := sh.surj n z hn (s' z) (hs'.2.2.2 z hz)
      have h1 : ‖u (s' z)‖ ^ 2 ≤ trY p (fun y => ‖u y‖ ^ 2) z := by
        rw [trY, dif_neg (hzS z hz), sh.finsum_O _ hn, ← he]
        exact Finset.single_le_sum (f := fun j => ‖u (sh.s n j z)‖ ^ 2)
          (fun i _ => by positivity) (Finset.mem_range.2 hj)
      nlinarith [sq_nonneg (‖u (s' z)‖ - 1), norm_nonneg (u (s' z))]
    have hdom : IntegrableOn (fun z => 1 + (1 + ‖z‖ ^ 2) *
        (trY p (fun y => ‖u y‖ ^ 2) z / (1 + ‖z‖ ^ 2))) K :=
      (continuous_const.continuousOn.integrableOn_compact hK).add
        (hint_u.integrableOn.continuousOn_mul (continuous_const.add (continuous_norm.pow 2)).continuousOn hK)
    refine hdom.mono' hmK (ae_restrict_of_forall_mem hK.measurableSet fun z hz => ?_)
    simp only [Function.comp_apply]; exact hbd z (hKV hz)
  refine ⟨u, hloc, hint_u, fun a ha has => ?_⟩
  let a' : D := ⟨a, ha, has⟩
  have hTe := (hTY a ha has).1.coeFn_toLp
  have hprod : (fun x => -(conj ((v : (ℕ × ℕ) × ℂ → ℂ) x) * (T a' : (ℕ × ℕ) × ℂ → ℂ) x))
      =ᵐ[sh.ν] sh.lift (fun y => u y * dbarOnCover p a y) := by
    filter_upwards [hTe, sh.ae_ν] with x h1 h3
    show -(conj ((v : (ℕ × ℕ) × ℂ → ℂ) x) *
      ((hTY a ha has).1.toLp _ : (ℕ × ℕ) × ℂ → ℂ) x) = _
    rw [h1]
    obtain ⟨k, z⟩ := x
    simp only [Sheets.lift, TY, hu k z h3, sh.ps h3]
    ring
  have hint0 : Integrable
      (fun x => -(conj ((v : (ℕ × ℕ) × ℂ → ℂ) x) * (T a' : (ℕ × ℕ) × ℂ → ℂ) x)) sh.ν := by
    refine (L2.integrable_inner (𝕜 := ℂ) v (T a')).neg.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.neg_apply, RCLike.inner_apply]; ring
  rw [sh.core_int _ (hint0.congr hprod), ← integral_congr_ae hprod, integral_neg,
    ← L2_inner_eq, hv a', hΛ a']

end NonPolarizableAndCovers

end
