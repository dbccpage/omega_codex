import Gln.Functoriality.TensorProducts.Statements.TowersPairFamilies
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.HolomorphicWhittakerFamilies
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.A
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac ArchimedeanWhittakerTheory.GaugeTorusIntegral CyclicBaseChange.I.GodementUniformBounds
open SymplecticTransfer (UniT rt)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem gauge_mono_exponent {β β' : ℝ} (h : β ≤ β') (N : ℕ) (g : G 𝕜 n) : gg β N g ≤ gg β' N g := by
  unfold gg
  have dp := fun a => LocalHarmonicAnalysis.Lr.B.iwasawaDiag_pos g a
  refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun a _ => ?_) fun a _ => ?_)
    (Finset.prod_nonneg fun p _ => inv_nonneg.2 (pow_nonneg (by have := dp p.1.1; have := dp p.1.2; positivity) _))
  · have := dp a
    positivity
  · have p := dp a
    have m1 : 1 ≤ max (dI g a) (dI g a)⁻¹ := by
      rcases le_total 1 (dI g a) with c | c
      · exact le_max_of_le_left c
      · exact le_max_of_le_right ((one_le_inv₀ p).2 c)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le m1 (by gcongr)) (by positivity)
theorem godement_integrand_dominated_family (hI : IwasawaMeasureFormula) (b : Bool) (e α : ℝ) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (R : ℝ) {Z : Type} (S : Set Z) (W : Z → G 𝕜 n → ℂ)
    (hB : ∀ q : ℕ, ∃ C : ℝ, ∀ τ ∈ S, ∀ g, ‖W τ g‖ ≤ C * gg α q g) :
    ∃ D : G 𝕜 n → ℝ, Integrable D (μG 𝕜 n) ∧ ∀ g, ContinuousMatrixHeight g ≤ R → ∀ τ ∈ S, ∀ h,
      ‖GodementInnerIntegral b Φ h g‖ * ‖W τ h⁻¹‖ * ‖dt h‖ ^ (dk 𝕜 * (e + ((n : ℝ) - 1) / 2)) ≤ D h := by
  obtain ⟨-, -, ⟨c, c0, c1, h3⟩, -⟩ := hI 𝕜 n
  set M := Module.finrank ℝ (Fin n → Fin n → 𝕜) + 1
  obtain ⟨q, hq⟩ := exists_gg_inv_mul_norm_dt_pow_le 𝕜 n α (dk 𝕜 * (e + ((n : ℝ) - 1) / 2 - n))
  obtain ⟨C, hC⟩ := hB q
  obtain ⟨C', C0, hC'⟩ := exists_norm_Fy_le_inv_pow b Φ R (q + M)
  refine ⟨fun h => (C' * |C| * (n + 1) ^ q) * (((1 + nm h) ^ M)⁻¹ * ‖dt h‖ ^ (dk 𝕜 * n)), Integrable.const_mul ?_ _, fun g hg τ hτ h => ?_⟩
  · have : (volume : Measure (Fin n → 𝕜)).IsAddHaarMeasure := inferInstance
    have : (volume : Measure (Fin n → Fin n → 𝕜)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
    have ij := integrable_inv_one_add_norm_pow_finrank_succ (volume : Measure (Fin n → Fin n → 𝕜))
    have cf : Continuous fun h : G 𝕜 n => ((1 + nm h) ^ M)⁻¹ * ‖dt h‖ ^ (dk 𝕜 * n) :=
      (((continuous_const.add continuous_matrixSize₂).pow _).inv₀ fun h => by
        have := matrixSize_nonneg h
        show (1 + nm h) ^ M ≠ 0
        positivity).mul (continuous_glDet₂.norm.pow _)
    refine ⟨cf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fun h => by have := matrixSize_nonneg h; positivity)).2 ?_⟩
    have := h3 (fun x => ENNReal.ofReal ((1 + ‖x‖) ^ M)⁻¹) (by fun_prop)
    refine lt_of_eq_of_lt (Eq.trans (lintegral_congr fun h => ?_) this) (ENNReal.mul_lt_top c1.lt_top ij.lintegral_lt_top)
    rw [ENNReal.ofReal_mul (by have := matrixSize_nonneg h; positivity)]; rfl
  · have d0 := norm_pos_iff.2 (SchwartzFiniteDifferences.glDet_ne_zero₃ h)
    have X := matrixSize_nonneg h
    have Z := norm_nonneg (lr h⁻¹)
    have ee : ‖dt h‖ ^ (dk 𝕜 * (e + ((n : ℝ) - 1) / 2)) = ‖dt h‖ ^ (dk 𝕜 * (e + ((n : ℝ) - 1) / 2 - n)) * ‖dt h‖ ^ (dk 𝕜 * n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add d0]
      congr 1; push_cast; ring
    have g0 := SchwartzFiniteDifferences.gauge_nonneg_gl₃ α q h⁻¹
    have w : ‖W τ h⁻¹‖ ≤ |C| * gg α q h⁻¹ := (hC τ hτ _).trans (mul_le_mul_of_nonneg_right (le_abs_self C) g0)
    have z : ((1 + ‖lr h⁻¹‖) ^ M)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    rw [ee]
    calc _ ≤ C' * (((1 + nm h) ^ (q + M))⁻¹ * ((1 + ‖lr h⁻¹‖) ^ (q + M))⁻¹) * (|C| * gg α q h⁻¹) *
          (‖dt h‖ ^ (dk 𝕜 * (e + ((n : ℝ) - 1) / 2 - n)) * ‖dt h‖ ^ (dk 𝕜 * n)) := by gcongr; exact hC' h g hg
      _ = C' * (((1 + nm h) ^ (q + M))⁻¹ * ((1 + ‖lr h⁻¹‖) ^ (q + M))⁻¹) * |C| * ‖dt h‖ ^ (dk 𝕜 * n) *
          (gg α q h⁻¹ * ‖dt h‖ ^ (dk 𝕜 * (e + ((n : ℝ) - 1) / 2 - n))) := by ring
      _ ≤ C' * (((1 + nm h) ^ (q + M))⁻¹ * ((1 + ‖lr h⁻¹‖) ^ (q + M))⁻¹) * |C| * ‖dt h‖ ^ (dk 𝕜 * n) *
          ((n + 1) ^ q * (1 + nm h) ^ q * (1 + ‖lr h⁻¹‖) ^ q) := mul_le_mul_of_nonneg_left (hq h) (by positivity)
      _ = (C' * |C| * (n + 1) ^ q) * (((1 + nm h) ^ M)⁻¹ * ‖dt h‖ ^ (dk 𝕜 * n)) * ((1 + ‖lr h⁻¹‖) ^ M)⁻¹ := by
          rw [pow_add (1 + nm h), pow_add (1 + ‖lr h⁻¹‖)]; field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) z
theorem integral_dominated_uniform_family (hI : IwasawaMeasureFormula) (b : Bool) {A α : ℝ} (hA : 0 ≤ A) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (R : ℝ) {Z : Type} (S : Set Z) (W : Z → G 𝕜 n → ℂ)
    (hB : ∀ q : ℕ, ∃ C : ℝ, ∀ τ ∈ S, ∀ g, ‖W τ g‖ ≤ C * gg α q g) :
    ∃ D : G 𝕜 n → ℝ, Integrable D (μG 𝕜 n) ∧ ∀ g, ContinuousMatrixHeight g ≤ R → ∀ τ ∈ S, ∀ (χ : 𝕜 → ℂ) (ν : ℝ), IsQuasiCharacterOfExponent χ ν → |ν| ≤ A →
      ∀ h, ‖I b χ (W τ) Φ g h‖ ≤ D h := by
  obtain ⟨D₁, i₁, h₁⟩ := godement_integrand_dominated_family hI b (-A) α Φ R S W hB
  obtain ⟨D₂, i₂, h₂⟩ := godement_integrand_dominated_family hI b A α Φ R S W hB
  refine ⟨fun h => D₁ h + D₂ h, i₁.add i₂, fun g hg τ hτ χ ν hχ hν h => ?_⟩
  have d0 := norm_pos_iff.2 (SchwartzFiniteDifferences.glDet_ne_zero₃ h)
  have dd : (0 : ℝ) ≤ dk 𝕜 := by positivity
  obtain ⟨l₁, l₂⟩ := abs_le.1 hν
  have e : ‖χ (dt h) * ab (dt h) (((n : ℂ) - 1) / 2)‖ = ‖dt h‖ ^ (dk 𝕜 * (ν + ((n : ℝ) - 1) / 2)) := by
    rw [norm_mul, hχ.nm _ (SchwartzFiniteDifferences.glDet_ne_zero₃ h), ab_norm (SchwartzFiniteDifferences.glDet_ne_zero₃ h), ← Real.rpow_add d0]
    congr 1; simp; ring
  have s := rpow_le_rpow_add_rpow (a := dk 𝕜 * (-A + ((n : ℝ) - 1) / 2)) (b := dk 𝕜 * (ν + ((n : ℝ) - 1) / 2))
    (c := dk 𝕜 * (A + ((n : ℝ) - 1) / 2)) d0 (by gcongr) (by gcongr)
  rw [I, norm_mul, norm_mul, e]
  calc _ ≤ ‖GodementInnerIntegral b Φ h g‖ * ‖W τ h⁻¹‖ * (‖dt h‖ ^ (dk 𝕜 * (-A + ((n : ℝ) - 1) / 2)) + ‖dt h‖ ^ (dk 𝕜 * (A + ((n : ℝ) - 1) / 2))) := by gcongr
    _ ≤ _ := by rw [mul_add]; exact add_le_add (h₁ g hg τ hτ h) (h₂ g hg τ hτ h)
section fam
variable {Y : Type} [TopologicalSpace Y] {b : Bool} {V : Y → Fn 𝕜 n}
theorem fam_bd (hV : Fam b V) {S : Set Y} (hS : IsCompact S) :
    ∃ β : ℝ, 0 ≤ β ∧ (∀ N, ∃ B : ℝ, ∀ y ∈ S, ∀ g, ‖V y g‖ ≤ B * gg β N g) ∧ ∀ y ∈ S, WhittakerWithSharpGauge b β (V y) := by
  obtain ⟨β, β0, hB⟩ := hV.bd S hS
  refine ⟨β, β0, hB, fun y hy => ⟨hV.cont.comp (Continuous.prodMk_right y), hV.ne y, fun ε hε N => ?_⟩⟩
  obtain ⟨B, hB⟩ := hB N
  exact ⟨|B|, fun g => (hB y hy g).trans ((mul_le_mul_of_nonneg_right (le_abs_self B) (SchwartzFiniteDifferences.gauge_nonneg_gl₃ _ _ _)).trans
    (mul_le_mul_of_nonneg_left (gauge_mono_exponent (by linarith) N g) (abs_nonneg B)))⟩
theorem fam_c (hV : Fam b V) (y : Y) : Continuous (V y) := hV.cont.comp (Continuous.prodMk_right y)
theorem continuous_character_det (C : CF 𝕜) (i : C.I) {m : ℕ} : Continuous fun p : ℂ × G 𝕜 m => C.ch i p.1 (dt p.2) := by
  have e : (fun p : ℂ × G 𝕜 m => C.ch i p.1 (dt p.2)) = fun p => C.ch i 0 (dt p.2) * ab (dt p.2) p.1 :=
    funext fun p => C.sh i p.1 _ (SchwartzFiniteDifferences.glDet_ne_zero₃ p.2)
  rw [e]
  refine ((XC_ch_re C i 0).dt.comp continuous_snd).mul ?_
  unfold ab
  exact (Complex.continuous_ofReal.comp (continuous_glDet₂.norm.comp continuous_snd)).cpow (continuous_const.mul continuous_fst)
    fun p => Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 (SchwartzFiniteDifferences.glDet_ne_zero₃ p.2))
theorem bd_re {X : Type} [TopologicalSpace X] {u : X → ℂ} (hu : Continuous u) {S : Set X} (hS : IsCompact S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ S, |(u x).re| ≤ A := by
  obtain ⟨A₀, hA₀⟩ := hS.exists_bound_of_continuousOn (Complex.continuous_re.comp hu).continuousOn
  exact ⟨max A₀ 0, le_max_right _ _, fun x hx => by
    have := hA₀ x hx
    simp only [Function.comp_apply, Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)⟩
theorem whittakerFamily_godement [LocallyCompactSpace Y] [FirstCountableTopology Y] (hV : Fam b V) (C : CF 𝕜) (i : C.I) {u : Y → ℂ}
    (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (hu : Continuous u) : Fam b fun y => God b (C.ch i (u y)) (V y) Φ := by
  refine ⟨fun y => ArchimedeanWhittakerTheory.GodementGaugeCalculus.godementUnipotentEquivariance_of_Iw CyclicBaseChange.I.hI 𝕜 n b _ _ Φ (hV.ne y), ?_, fun S hS => ?_⟩
  · refine continuous_iff_continuousAt.2 fun p₀ => ?_
    obtain ⟨y₀, g₀⟩ := p₀
    obtain ⟨K₀, hK₀, hK₀n⟩ := exists_compact_mem_nhds y₀
    obtain ⟨β, β0, hB, hW⟩ := fam_bd hV hK₀
    obtain ⟨A, A0, hA⟩ := bd_re hu hK₀
    obtain ⟨D, iD, hD⟩ := integral_dominated_uniform_family CyclicBaseChange.I.hI b A0 Φ (ContinuousMatrixHeight g₀ + 1) K₀ V hB
    have e : (Function.uncurry fun y => God b (C.ch i (u y)) (V y) Φ) = fun p : Y × G 𝕜 (n + 1) =>
        C.ch i (u p.1) (dt p.2) * ab (dt p.2) (n / 2) * ∫ h, I b (C.ch i (u p.1)) (V p.1) Φ p.2 h ∂μG 𝕜 n :=
      funext fun p => godement_eq_integral _ _ _ _ _
    rw [e]
    refine ((((continuous_character_det C i).comp ((hu.comp continuous_fst).prodMk continuous_snd)).mul (ab_cont _ |>.comp continuous_snd)).continuousAt).mul ?_
    have ev1 : ∀ᶠ p : Y × G 𝕜 (n + 1) in 𝓝 (y₀, g₀), p.1 ∈ K₀ :=
      (continuous_fst.continuousAt (x := ((y₀, g₀) : Y × G 𝕜 (n + 1)))).preimage_mem_nhds hK₀n
    have ev : ∀ᶠ p : Y × G 𝕜 (n + 1) in 𝓝 (y₀, g₀), p.1 ∈ K₀ ∧ ContinuousMatrixHeight p.2 ≤ ContinuousMatrixHeight g₀ + 1 := ev1.and
        (((continuous_Rg.comp continuous_snd).continuousAt (x := ((y₀, g₀) : Y × G 𝕜 (n + 1)))).eventually
          (ge_mem_nhds (lt_add_one (ContinuousMatrixHeight g₀))))
    refine continuousAt_of_dominated (bound := D) (.of_forall fun p => ?_) ?_ iD (.of_forall fun h => ?_)
    · exact ((I_cont (b := b) (XC_ch_re C i (u p.1)) (fam_c hV p.1) Φ).comp (Continuous.prodMk_left p.2)).aestronglyMeasurable
    · filter_upwards [ev] with p hp
      exact .of_forall fun h => hD p.2 hp.2 p.1 hp.1 _ _ (XC_ch_re C i _) (hA p.1 hp.1) h
    · unfold I
      refine (((continuous_Fy b Φ).comp (continuous_const.prodMk continuous_snd)).mul
        (hV.cont.comp (continuous_fst.prodMk continuous_const))).mul
        ((((continuous_character_det C i).comp ((hu.comp continuous_fst).prodMk continuous_const)).mul continuous_const)) |>.continuousAt
  · obtain ⟨β, β0, hB, hW⟩ := fam_bd hV hS
    obtain ⟨A, A0, hA⟩ := bd_re hu hS
    obtain ⟨B0, hB0⟩ := hB 0
    refine ⟨max β A + 1, by positivity, fun N => ?_⟩
    obtain ⟨Cc, hc⟩ := godementWhittaker_uniform_gauge_bound CyclicBaseChange.I.hI b A0 (le_max_right β A) one_pos N Φ |B0|
    refine ⟨Cc, fun y hy g => hc _ _ _ β (XC_ch_re C i (u y)) (hA y hy) (hW y hy) (fun g => ?_) g⟩
    exact (hB0 y hy g).trans ((mul_le_mul_of_nonneg_right (le_abs_self B0) (SchwartzFiniteDifferences.gauge_nonneg_gl₃ _ _ _)).trans
      (mul_le_mul_of_nonneg_left (gauge_mono_exponent (by linarith [le_max_left β A]) 0 g) (abs_nonneg B0)))
theorem fam_rt_of_continuous (hV : Fam b V) {x : Y → G 𝕜 n} (hx : Continuous x) : Fam b fun y => rt (x y) (V y) := by
  refine ⟨fun y u hu g => ?_, ?_, fun S hS => ?_⟩
  · show V y (u * g * x y) = _ * V y (g * x y)
    rw [mul_assoc]; exact hV.ne y u hu _
  · exact hV.cont.comp (continuous_fst.prodMk (continuous_snd.mul (hx.comp continuous_fst)))
  · obtain ⟨β, β0, hB, -⟩ := fam_bd hV hS
    refine ⟨β, β0, fun N => ?_⟩
    obtain ⟨B, hB⟩ := hB N
    obtain ⟨Ct, hCt⟩ := SchwartzFiniteDifferences.gauge_mul_compact_le β N β0 (x '' S) (hS.image hx)
    refine ⟨|B| * Ct, fun y hy g => ?_⟩
    calc ‖V y (g * x y)‖ ≤ B * gg β N (g * x y) := hB y hy _
      _ ≤ |B| * gg β N (g * x y) := mul_le_mul_of_nonneg_right (le_abs_self B) (SchwartzFiniteDifferences.gauge_nonneg_gl₃ _ _ _)
      _ ≤ |B| * (Ct * gg β N g) := mul_le_mul_of_nonneg_left (hCt _ (mem_image_of_mem x hy) g) (abs_nonneg B)
      _ = _ := by ring
theorem whittakerFamily_tilde (hV : Fam b V) : Fam (!b) fun y => contragredientWhittaker (V y) := by
  refine ⟨fun y => ?_, ?_, fun S hS => ?_⟩
  · obtain ⟨β, β0, -, hW⟩ := fam_bd hV (isCompact_singleton (x := y))
    exact ((ArchimedeanWhittakerTheory.GodementSections.whB 𝕜 n).2.2.2 b β (V y) β0 (hW y rfl)).1.ne
  · exact hV.cont.comp (continuous_fst.prodMk (continuous_const.mul (SchwartzFiniteDifferences.tr_cont.comp continuous_snd)))
  · obtain ⟨β, β0, hB, -⟩ := fam_bd hV hS
    refine ⟨β, β0, fun N => ?_⟩
    obtain ⟨B, hB⟩ := hB N
    exact ⟨B, fun y hy g => by have := hB y hy (SymplecticTransfer.Jn n 𝕜 * tr g); rwa [SchwartzFiniteDifferences.gg_Jn_mul_tr] at this⟩
theorem differentiable_godement_family (hV : Fam b V) (C : CF 𝕜) (i : C.I) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) {γ : ℂ → Y} {u : ℂ → ℂ}
    (hγ : Continuous γ) (hu : Differentiable ℂ u) (hd : ∀ g, Differentiable ℂ fun τ => V (γ τ) g) (g : G 𝕜 (n + 1)) :
    Differentiable ℂ fun τ => God b (C.ch i (u τ)) (V (γ τ)) Φ g := by
  have hch : ∀ x : 𝕜, x ≠ 0 → Differentiable ℂ fun τ => C.ch i (u τ) x := fun x hx => by
    have e : (fun τ => C.ch i (u τ) x) = fun τ => C.ch i 0 x * ab x (u τ) := funext fun τ => C.sh i (u τ) x hx
    rw [e]
    unfold ab
    exact (differentiable_const _).mul ((hu.const_mul _).const_cpow (Or.inl (by simpa using hx)))
  intro τ₀
  have e : (fun τ => God b (C.ch i (u τ)) (V (γ τ)) Φ g) = fun τ => C.ch i (u τ) (dt g) * ab (dt g) (n / 2) *
      ∫ h, I b (C.ch i (u τ)) (V (γ τ)) Φ g h ∂μG 𝕜 n := funext fun τ => godement_eq_integral _ _ _ _ _
  rw [e]
  refine ((hch _ (SchwartzFiniteDifferences.glDet_ne_zero₃ g) τ₀).mul_const _).mul ?_
  have hK : IsCompact (γ '' Metric.closedBall τ₀ 1) := (isCompact_closedBall τ₀ 1).image hγ
  obtain ⟨β, β0, hB, hW⟩ := fam_bd hV hK
  obtain ⟨A, A0, hA⟩ := bd_re hu.continuous (isCompact_closedBall τ₀ 1)
  obtain ⟨D, iD, hD⟩ := integral_dominated_uniform_family CyclicBaseChange.I.hI b A0 Φ (ContinuousMatrixHeight g) (Metric.closedBall τ₀ 1) (fun τ => V (γ τ))
    (fun q => let ⟨B, hB⟩ := hB q; ⟨B, fun τ hτ g => hB _ (mem_image_of_mem γ hτ) g⟩)
  have H := RankinSelbergTheory.holo_int (μ := μG 𝕜 n) (G := fun τ h => I b (C.ch i (u τ)) (V (γ τ)) Φ g h) Metric.isOpen_ball
    (U := Metric.ball τ₀ 1) (fun h => ?_) (fun τ hτ => ?_) (fun τ hτ => ⟨D, iD, Metric.ball τ₀ 1,
      Metric.isOpen_ball.mem_nhds hτ, .of_forall fun h τ' hτ' => hD g le_rfl τ' (Metric.ball_subset_closedBall hτ') _ _
        (XC_ch_re C i _) (hA τ' (Metric.ball_subset_closedBall hτ')) h⟩)
  · exact H.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
  · unfold I
    exact ((hd h⁻¹).differentiableOn.const_mul _).mul (((hch _ (SchwartzFiniteDifferences.glDet_ne_zero₃ h)).differentiableOn).mul_const _)
  · exact ((I_cont (b := b) (XC_ch_re C i (u τ)) (fam_c hV (γ τ)) Φ).comp (Continuous.prodMk_left g)).aestronglyMeasurable
end fam
end FontaineMazurTheory.Z.A
