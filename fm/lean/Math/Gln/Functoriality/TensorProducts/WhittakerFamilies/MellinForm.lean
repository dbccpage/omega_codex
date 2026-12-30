import Gln.Functoriality.TensorProducts.Statements.TowersPairFamilies
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.LocalFunctionalEquation
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.Gauges
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z.F
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
open UnitaryWhittaker.ArchimedeanZetaAssembly
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
def ad (h : G 𝕜 n) : ℝ := ‖dt h‖ ^ (dk 𝕜 : ℝ)
theorem norm_det_pos₆ (h : G 𝕜 n) : 0 < ‖dt h‖ := norm_pos_iff.2 (ArchimedeanLocalAssembly.glDet_ne_zero₂ h)
theorem ad_pos (h : G 𝕜 n) : 0 < ad h := Real.rpow_pos_of_pos (norm_det_pos₆ h) _
theorem continuous_det_generalLinear : Continuous (dt : G 𝕜 n → 𝕜) := Units.continuous_val.matrix_det
theorem ad_meas : Measurable (ad : G 𝕜 n → ℝ) :=
  (continuous_det_generalLinear.norm.rpow_const fun h => .inl (norm_det_pos₆ h).ne').measurable
theorem ad_rpow (h : G 𝕜 n) (σ : ℝ) : ad h ^ σ = ‖dt h‖ ^ (dk 𝕜 * σ) := (Real.rpow_mul (norm_nonneg _) _ _).symm
theorem ab_ad (h : G 𝕜 n) (z : ℂ) : ab (dt h) z = ((ad h : ℝ) : ℂ) ^ z := by
  have p := norm_det_pos₆ h
  rw [ab, ad, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 p.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos p _).ne'), ← Complex.ofReal_log p.le,
    ← Complex.ofReal_log (Real.rpow_pos_of_pos p _).le, Real.log_rpow p]
  push_cast; ring_nf
theorem psiA_eq_mellin (s : ℂ) (W : Fn 𝕜 (n + 1)) (w : Fn 𝕜 n) : AdjacentRankRankinSelbergIntegral s W w = MellinIntegral₂ (νS 𝕜 n) ad (fun h => W (em h) * w h) s := by
  simp only [AdjacentRankRankinSelbergIntegral, MellinIntegral₂, ab_ad]
theorem psiB_eq_mellin (s : ℂ) (W w : Fn 𝕜 n) (Θ : (Fin n → 𝕜) → ℂ) :
    EqualRankRankinSelbergIntegral s W w Θ = MellinIntegral₂ (νS 𝕜 n) ad (fun h => W h * w h * Θ (lr h) * ab (dt h) (1 / 2)) s := by
  simp only [EqualRankRankinSelbergIntegral, MellinIntegral₂, ← ab_ad]
  congr 1; funext h
  rw [mul_assoc _ (ab _ _), ← ArchimedeanLocalAssembly.ab_add (ArchimedeanLocalAssembly.glDet_ne_zero₂ h), show 1 / 2 + (s - 1 / 2) = s by ring]
theorem gauge_nonneg_mellin (β : ℝ) (N : ℕ) (g : G 𝕜 n) : 0 ≤ gg β N g := EuclideanFourierIntegrals.gauge_nonneg_gl β N g
theorem gg_le_gg_of_le (β : ℝ) {N N' : ℕ} (h : N ≤ N') (g : G 𝕜 n) : gg β N' g ≤ gg β N g := by
  have p : ∀ a, 0 ≤ dI g a := fun a => norm_nonneg _
  unfold gg
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun q _ => ?_) fun q _ => ?_)
    (Finset.prod_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (p a) _) (Real.rpow_nonneg (le_max_of_le_left (p a)) _))
  · have := div_nonneg (p q.1.1) (p q.1.2); positivity
  · have := div_nonneg (p q.1.1) (p q.1.2)
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) h)
theorem continuous_gauge_function (β : ℝ) (N : ℕ) : Continuous (gg β N : G 𝕜 n → ℝ) := ((whB 𝕜 n).2.2.1 β N).1
theorem em_cont : Continuous (em : G 𝕜 n → G 𝕜 (n + 1)) := ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.em_cont
theorem lr_cont : Continuous (lr : G 𝕜 n → Fin n → 𝕜) := continuous_const.matrix_vecMul Units.continuous_val
theorem continuous_norm_det_rpow (σ : ℝ) : Continuous fun h : G 𝕜 n => ‖dt h‖ ^ σ := continuous_det_generalLinear.norm.rpow_const fun h => .inl (norm_det_pos₆ h).ne'
def HasUniformGaugeBound (β : ℝ) (U : Set ℂ) (V : ℂ → Fn 𝕜 n) : Prop := ∀ N, ∃ B : ℝ, ∀ τ ∈ U, ∀ g, ‖V τ g‖ ≤ B * gg β N g
theorem HasUniformGaugeBound.abs {β U} {V : ℂ → Fn 𝕜 n} (h : HasUniformGaugeBound β U V) (N) : ∃ B : ℝ, 0 ≤ B ∧ ∀ τ ∈ U, ∀ g, ‖V τ g‖ ≤ B * gg β N g := by
  obtain ⟨B, h⟩ := h N
  exact ⟨|B|, abs_nonneg _, fun τ a g => (h τ a g).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (gauge_nonneg_mellin _ _ _))⟩
theorem UB_const_of_Wh {b α ε} {W : Fn 𝕜 n} (h : WhittakerWithSharpGauge b α W) (e : 0 < ε) (U) : HasUniformGaugeBound (α + ε) U fun _ => W := fun N =>
  let ⟨B, h⟩ := h.bd ε e N; ⟨B, fun _ _ => h⟩
theorem dominated_rankinSelbergSuccRank_integrand {β β' : ℝ} {U} {W : ℂ → Fn 𝕜 (n + 1)} {w : ℂ → Fn 𝕜 n} (b0 : 0 ≤ β) (b0' : 0 ≤ β') (hW : HasUniformGaugeBound β U W) (hw : HasUniformGaugeBound β' U w) :
    IsUniformlyDominatedFamily (νS 𝕜 n) ad (fun τ h => W τ (em h) * w τ h) U (β + β') := by
  intro a b xa ab'
  obtain ⟨Na, ia, -⟩ := (gauge_integrable_of_iwasawaMeasureFormula iwasawaMeasureFormula_holds 𝕜 n β β' a b0 b0').1 xa
  obtain ⟨Nb, ib, -⟩ := (gauge_integrable_of_iwasawaMeasureFormula iwasawaMeasureFormula_holds 𝕜 n β β' b b0 b0').1 (xa.trans_le ab')
  obtain ⟨B, B0, hB⟩ := hW.abs (max Na Nb)
  obtain ⟨B', B0', hB'⟩ := hw.abs 0
  have key : ∀ (σ : ℝ) N, N ≤ max Na Nb → Integrable (fun h => gg β N (em h) * gg β' 0 h * ‖dt h‖ ^ (dk 𝕜 * (σ - 1 / 2))) (νS 𝕜 n) →
      Integrable (fun h => B * gg β (max Na Nb) (em h) * (B' * gg β' 0 h) * ad h ^ (σ - 1 / 2)) (νS 𝕜 n) := fun σ N hN i => by
    simp only [ad_rpow]
    refine (i.const_mul (B * B')).mono' (Continuous.aestronglyMeasurable ?_) (.of_forall fun h => ?_)
    · exact ((continuous_const.mul ((continuous_gauge_function _ _).comp em_cont)).mul (continuous_const.mul (continuous_gauge_function _ _))).mul (continuous_norm_det_rpow _)
    · have e1 := gg_le_gg_of_le β hN (em h)
      have e2 := gauge_nonneg_mellin β (max Na Nb) (em h)
      have e3 := gauge_nonneg_mellin β' 0 h
      have e4 := Real.rpow_nonneg (norm_nonneg (dt h)) (dk 𝕜 * (σ - 1 / 2))
      rw [Real.norm_of_nonneg (by positivity)]
      calc _ = B * B' * (gg β (max Na Nb) (em h) * gg β' 0 h * ‖dt h‖ ^ (dk 𝕜 * (σ - 1 / 2))) := by ring
        _ ≤ _ := by gcongr
  refine ⟨fun h => B * gg β (max Na Nb) (em h) * (B' * gg β' 0 h), key a Na (le_max_left _ _) ia, key b Nb (le_max_right _ _) ib,
    fun τ hτ h => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hB τ hτ _) (hB' τ hτ _) (norm_nonneg _) (mul_nonneg B0 (gauge_nonneg_mellin _ _ _))
theorem dominated_rankinSelbergEqualRank_integrand {β β' : ℝ} {U} {W w : ℂ → Fn 𝕜 n} (Θ : SchwartzMap (Fin n → 𝕜) ℂ) (b0 : 0 ≤ β) (b0' : 0 ≤ β') (hW : HasUniformGaugeBound β U W) (hw : HasUniformGaugeBound β' U w) :
    IsUniformlyDominatedFamily (νS 𝕜 n) ad (fun τ h => W τ h * w τ h * Θ (lr h) * ab (dt h) (1 / 2)) U (β + β') := by
  intro a b xa ab'
  obtain ⟨Na, -, ia⟩ := (gauge_integrable_of_iwasawaMeasureFormula iwasawaMeasureFormula_holds 𝕜 n β β' a b0 b0').1 xa
  obtain ⟨Nb, -, ib⟩ := (gauge_integrable_of_iwasawaMeasureFormula iwasawaMeasureFormula_holds 𝕜 n β β' b b0 b0').1 (xa.trans_le ab')
  obtain ⟨B, B0, hB⟩ := hW.abs (max Na Nb)
  obtain ⟨B', B0', hB'⟩ := hw.abs 0
  obtain ⟨T, hT⟩ := ArchimedeanWhittakerTheory.GaugeTorusIntegral.schwartz_norm_le_of_le_mul_norm Θ 1 (max Na Nb)
  have hT' : ∀ v, ‖Θ v‖ ≤ |T| * ((1 + ‖v‖) ^ max Na Nb)⁻¹ := fun v =>
    (hT v ‖v‖ (norm_nonneg _) (by rw [one_mul])).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have T0 := abs_nonneg T
  have key : ∀ (σ : ℝ) N, N ≤ max Na Nb →
      Integrable (fun h => gg β N h * gg β' 0 h * ((1 + ‖lr h‖) ^ N)⁻¹ * ‖dt h‖ ^ (dk 𝕜 * σ)) (νS 𝕜 n) →
      Integrable (fun h => B * gg β (max Na Nb) h * (B' * gg β' 0 h) * (|T| * ((1 + ‖lr h‖) ^ max Na Nb)⁻¹) * ad h ^ (1 / 2 : ℝ) *
        ad h ^ (σ - 1 / 2)) (νS 𝕜 n) := fun σ N hN i => by
    have e : ∀ (h : G 𝕜 n) (x : ℝ), x * ad h ^ (1 / 2 : ℝ) * ad h ^ (σ - 1 / 2) = x * ‖dt h‖ ^ (dk 𝕜 * σ) := fun h x => by
      rw [mul_assoc, ← Real.rpow_add (ad_pos h), show 1 / 2 + (σ - 1 / 2) = σ by ring, ad_rpow]
    simp only [e]
    refine (i.const_mul (B * B' * |T|)).mono' (Continuous.aestronglyMeasurable ?_) (.of_forall fun h => ?_)
    · exact (((continuous_const.mul (continuous_gauge_function _ _)).mul (continuous_const.mul (continuous_gauge_function _ _))).mul (continuous_const.mul
        (((continuous_const.add lr_cont.norm).pow _).inv₀ fun h => pow_ne_zero _ (by have := norm_nonneg (lr h); show (1 : ℝ) + ‖lr h‖ ≠ 0; positivity)))).mul (continuous_norm_det_rpow _)
    · have e1 := gg_le_gg_of_le β hN h
      have e2 := gauge_nonneg_mellin β (max Na Nb) h
      have e3 := gauge_nonneg_mellin β' 0 h
      have e4 := Real.rpow_nonneg (norm_nonneg (dt h)) (dk 𝕜 * σ)
      have e5 : ((1 + ‖lr h‖) ^ max Na Nb)⁻¹ ≤ ((1 + ‖lr h‖) ^ N)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [norm_nonneg (lr h)]) hN)
      rw [Real.norm_of_nonneg (by positivity)]
      calc _ = B * B' * |T| * (gg β (max Na Nb) h * gg β' 0 h * ((1 + ‖lr h‖) ^ max Na Nb)⁻¹ * ‖dt h‖ ^ (dk 𝕜 * σ)) := by ring
        _ ≤ _ := by have := gauge_nonneg_mellin β N h; gcongr
  refine ⟨fun h => B * gg β (max Na Nb) h * (B' * gg β' 0 h) * (|T| * ((1 + ‖lr h‖) ^ max Na Nb)⁻¹) * ad h ^ (1 / 2 : ℝ),
    key a Na (le_max_left _ _) ia, key b Nb (le_max_right _ _) ib, fun τ hτ h => ?_⟩
  have e2 := gauge_nonneg_mellin β (max Na Nb) h
  have e3 := gauge_nonneg_mellin β' 0 h
  have e6 : ‖ab (dt h) (1 / 2)‖ = ad h ^ (1 / 2 : ℝ) := by
    rw [ab_ad, Complex.norm_cpow_eq_rpow_re_of_pos (ad_pos h)]; norm_num
  rw [norm_mul, norm_mul, norm_mul, e6]
  have := (Real.rpow_pos_of_pos (ad_pos h) (1 / 2 : ℝ)).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (hB τ hτ _) (hB' τ hτ _) (norm_nonneg _) (mul_nonneg B0 e2)) (hT' _)
    (norm_nonneg _) (mul_nonneg (mul_nonneg B0 e2) (mul_nonneg B0' e3))) this
theorem ab_cont (s : ℂ) : Continuous fun h : G 𝕜 n => ab (dt h) s := ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.ab_cont s
theorem mA {W : Fn 𝕜 (n + 1)} {w : Fn 𝕜 n} (a : Continuous W) (b : Continuous w) : Measurable fun h => W (em h) * w h :=
  ((a.comp em_cont).mul b).measurable
theorem mB {W w : Fn 𝕜 n} (Θ : SchwartzMap (Fin n → 𝕜) ℂ) (a : Continuous W) (b : Continuous w) :
    Measurable fun h => W h * w h * Θ (lr h) * ab (dt h) (1 / 2) :=
  (((a.mul b).mul (Θ.continuous.comp lr_cont)).mul (ab_cont _)).measurable
theorem EG_congr_halfPlanes {x : ℝ} {A B A' B' E : ℂ → ℂ} (h : IsEntireGluing x A B E) (a : ∀ s : ℂ, x < s.re → A s = A' s) (b : ∀ s : ℂ, s.re < -x → B s = B' s) :
    IsEntireGluing x A' B' E := ⟨h.1, fun s => ⟨fun hs => ((h.2.1 s).1 hs).trans (a s hs), fun hs => ((h.2.1 s).2 hs).trans (b s hs)⟩, h.2.2⟩
theorem EG_add_add {x : ℝ} {A B E A' B' E' : ℂ → ℂ} (h : IsEntireGluing x A B E) (h' : IsEntireGluing x A' B' E') :
    IsEntireGluing x (fun s => A s + A' s) (fun s => B s + B' s) fun s => E s + E' s := by
  refine ⟨h.1.add h'.1, fun s => ⟨fun hs => by simp only [(h.2.1 s).1 hs, (h'.2.1 s).1 hs],
    fun hs => by simp only [(h.2.1 s).2 hs, (h'.2.1 s).2 hs]⟩, fun b => ?_⟩
  obtain ⟨C, hC⟩ := h.2.2 b
  obtain ⟨C', hC'⟩ := h'.2.2 b
  refine ⟨|C| + |C'|, fun s hs => (norm_add_le _ _).trans ?_⟩
  have y := sq_nonneg s.im
  have a0 := abs_nonneg C
  have a1 := abs_nonneg C'
  have k : ∀ D : ℝ, |D| ≤ |C| + |C'| → D * Real.exp (D * s.im ^ 2) ≤ |D| * Real.exp ((|C| + |C'|) * s.im ^ 2) := fun D hD =>
    mul_le_mul (le_abs_self D) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ((le_abs_self D).trans hD) y)) (Real.exp_pos _).le (abs_nonneg D)
  have := k C (by linarith)
  have := k C' (by linarith)
  linarith [hC s hs, hC' s hs]
theorem EG_of_differentiableOn_halfPlanes {x x' : ℝ} {A B E : ℂ → ℂ} (h : IsEntireGluing x' A B E) (a : DifferentiableOn ℂ A {s | x < s.re})
    (b : DifferentiableOn ℂ B {s | s.re < -x}) : IsEntireGluing x A B E := by
  have e1 : ∀ s : ℂ, x < s.re → E s - A s = 0 := ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates.half_zero (X' := x') (h.1.differentiableOn.sub a)
    fun s hs => sub_eq_zero.2 ((h.2.1 s).1 hs)
  have e2 : ∀ t : ℂ, x < t.re → E (-t) - B (-t) = 0 := ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates.half_zero (X' := x')
    ((h.1.comp differentiable_neg).differentiableOn.sub (b.comp differentiable_neg.differentiableOn fun t ht => by
      have : x < t.re := ht
      show (-t).re < -x
      simp only [Complex.neg_re]; linarith)) fun t ht => sub_eq_zero.2 ((h.2.1 (-t)).2 (by simp only [Complex.neg_re]; linarith))
  refine ⟨h.1, fun s => ⟨fun hs => sub_eq_zero.1 (e1 s hs), fun hs => ?_⟩, h.2.2⟩
  have := e2 (-s) (by simp only [Complex.neg_re]; linarith)
  rw [neg_neg] at this
  exact sub_eq_zero.1 this
def UniformExponentialTypeOnStrips (U : Set ℂ) (f : ℂ → ℂ → ℂ) : Prop := ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, |s.re| ≤ R → ∀ τ ∈ U, ‖f s τ‖ ≤ C * Real.exp (C * |s.im|)
theorem UniformExponentialTypeOnStrips.const (U) (c : ℂ) : UniformExponentialTypeOnStrips U fun _ _ => c := fun R => ⟨‖c‖, norm_nonneg _, fun s _ τ _ =>
  le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))⟩
theorem UniformExponentialTypeOnStrips.mul {U f g} (a : UniformExponentialTypeOnStrips U f) (b : UniformExponentialTypeOnStrips U g) : UniformExponentialTypeOnStrips U fun s τ => f s τ * g s τ := fun R => by
  obtain ⟨C, C0, hC⟩ := a R
  obtain ⟨D, D0, hD⟩ := b R
  refine ⟨C * D + C + D, by positivity, fun s hs τ hτ => ?_⟩
  have y := abs_nonneg s.im
  have := mul_nonneg C0 D0
  rw [norm_mul]
  calc _ ≤ C * Real.exp (C * |s.im|) * (D * Real.exp (D * |s.im|)) := mul_le_mul (hC s hs τ hτ) (hD s hs τ hτ) (norm_nonneg _) (by positivity)
    _ = C * D * Real.exp ((C + D) * |s.im|) := by rw [add_mul, Real.exp_add]; ring
    _ ≤ _ := by gcongr <;> linarith
theorem UniformExponentialTypeOnStrips.prod {U} {ι : Type} (t : Finset ι) {f : ι → ℂ → ℂ → ℂ} (h : ∀ i ∈ t, UniformExponentialTypeOnStrips U (f i)) : UniformExponentialTypeOnStrips U fun s τ => ∏ i ∈ t, f i s τ := by
  induction t using Finset.induction_on with
  | empty => simpa using UniformExponentialTypeOnStrips.const U 1
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem UniformExponentialTypeOnStrips.refl {U f} (a : UniformExponentialTypeOnStrips U f) : UniformExponentialTypeOnStrips U fun s τ => f (1 - s) τ := fun R => by
  obtain ⟨C, C0, hC⟩ := a (R + 1)
  refine ⟨C, C0, fun s hs τ hτ => ?_⟩
  have := hC (1 - s) (by
    have := abs_le.1 hs
    simp only [Complex.sub_re, Complex.one_re]
    exact abs_le.2 ⟨by linarith, by linarith⟩) τ hτ
  simpa using this
theorem UniformExponentialTypeOnStrips.both {U f g} (a : UniformExponentialTypeOnStrips U f) (b : UniformExponentialTypeOnStrips U g) (R : ℝ) : ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ R → ∀ τ ∈ U,
    ‖f s τ‖ ≤ C * Real.exp (C * |s.im|) ∧ ‖g s τ‖ ≤ C * Real.exp (C * |s.im|) := by
  obtain ⟨C, C0, hC⟩ := a R
  obtain ⟨D, D0, hD⟩ := b R
  have y := fun s : ℂ => abs_nonneg s.im
  refine ⟨C + D, fun s hs τ hτ => ⟨(hC s hs τ hτ).trans ?_, (hD s hs τ hτ).trans ?_⟩⟩ <;> have := y s <;> gcongr <;> linarith
theorem uniformExponentialType_invL_shift {C : CF 𝕜} (L : LF C) (j : C.I) {U : Set ℂ} {u : ℂ → ℂ} {K : ℝ} (hu : ∀ τ ∈ U, ‖u τ‖ ≤ K) :
    UniformExponentialTypeOnStrips U fun s τ => L.iL j (s + u τ) := fun R => by
  obtain ⟨B, hB⟩ := L.gr j (R + |K|)
  have K0 := abs_nonneg K
  have B0 := abs_nonneg B
  refine ⟨|B| * Real.exp (|B| * |K|) + |B|, by positivity, fun s hs τ hτ => ?_⟩
  have h1 := (hu τ hτ).trans (le_abs_self K)
  have r : |(s + u τ).re| ≤ R + |K| := by
    rw [Complex.add_re]; exact (abs_add_le _ _).trans (add_le_add hs ((Complex.abs_re_le_norm _).trans h1))
  have i : |(s + u τ).im| ≤ |s.im| + |K| := by
    rw [Complex.add_im]; exact (abs_add_le _ _).trans (add_le_add le_rfl ((Complex.abs_im_le_norm _).trans h1))
  have y := abs_nonneg s.im
  have e0 := Real.exp_pos (|B| * |K|)
  calc _ ≤ B * Real.exp (B * |(s + u τ).im|) := hB _ r
    _ ≤ |B| * Real.exp (|B| * (|s.im| + |K|)) := mul_le_mul (le_abs_self B)
        (Real.exp_le_exp.2 (mul_le_mul (le_abs_self B) i (abs_nonneg _) B0)) (Real.exp_pos _).le B0
    _ = |B| * Real.exp (|B| * |K|) * Real.exp (|B| * |s.im|) := by rw [mul_add, Real.exp_add]; ring
    _ ≤ _ := by
      have := mul_nonneg B0 e0.le
      gcongr <;> linarith
end FontaineMazurTheory.Z.F
