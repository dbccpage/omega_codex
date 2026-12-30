import Gln.Functoriality.TensorProducts.Statements.AnalyticLocalTheorem
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.IntegralRepresentationProducts
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.LocalIntegrands
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z
namespace GlobalIntegralLemmas
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
open CyclicBaseChange.I.ComplexArchimedeanExponents (Pd ProductIntegralRepresentationLoss TCη)
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}

theorem gauge_le_gauge_of_le₂ {β β' : ℝ} (h : β ≤ β') (N : ℕ) (g : G 𝕜 n) : gg β N g ≤ gg β' N g := by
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
    have hd : (0 : ℝ) ≤ dk 𝕜 := by positivity
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le m1 (mul_le_mul_of_nonneg_left h hd)) (by positivity)

theorem whittaker_mono_exponent {b : Bool} {β β' : ℝ} {W : G 𝕜 n → ℂ} (hW : WhittakerWithSharpGauge b β W) (h : β ≤ β') : WhittakerWithSharpGauge b β' W :=
  ⟨hW.cont, hW.ne, fun ε hε N => by
    obtain ⟨C, hC⟩ := hW.bd ε hε N
    exact ⟨|C|, fun g => (hC g).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.gauge_nonneg_gl₃ _ _ _)).trans
      (mul_le_mul_of_nonneg_left (gauge_le_gauge_of_le₂ (by linarith) N g) (abs_nonneg C)))⟩⟩

theorem one_le_matrixHeight₂ (g : G 𝕜 n) : 1 ≤ hM g := by
  unfold hM
  have a : 0 ≤ ∑ i, ∑ j, ‖g.val i j‖ := by positivity
  have b : 0 ≤ ∑ i, ∑ j, ‖g⁻¹.val i j‖ := by positivity
  linarith

theorem emb_c (h : m ≤ n) : Continuous (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h : G 𝕜 m → G 𝕜 n) :=
  have c : Continuous fun g : Matrix (Fin m) (Fin m) 𝕜 => LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix n g := by unfold LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix; fun_prop
  Units.continuous_iff.2 ⟨c.comp Units.continuous_val, c.comp Units.continuous_coe_inv⟩

theorem ab_le (t : G 𝕜 m) {a b : ℝ} {s δ : ℂ} (ha : a ≤ s.re) (hb : s.re ≤ b) :
    ‖ab (dt t) (s - δ)‖ₑ ≤ ‖ab (dt t) ((a : ℂ) - δ)‖ₑ + ‖ab (dt t) ((b : ℂ) - δ)‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.ab_norm, ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.ab_norm, ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.ab_norm]
  have hX : 0 < ‖dt t‖ := norm_pos_iff.2 (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.glDet_ne_zero₃ t)
  have hd : (0 : ℝ) ≤ dk 𝕜 := by positivity
  simp only [Complex.sub_re, Complex.ofReal_re]
  have p1 := Real.rpow_nonneg hX.le (dk 𝕜 * (a - δ.re))
  have p2 := Real.rpow_nonneg hX.le (dk 𝕜 * (b - δ.re))
  rcases le_total 1 ‖dt t‖ with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h (by gcongr : dk 𝕜 * (s.re - δ.re) ≤ dk 𝕜 * (b - δ.re))
    linarith
  · have := Real.rpow_le_rpow_of_exponent_ge hX h (by gcongr : dk 𝕜 * (a - δ.re) ≤ dk 𝕜 * (s.re - δ.re))
    linarith

theorem enorm_rankinSelberg_le_majorant_add (h : m ≤ n) {a b : ℝ} {s : ℂ} (ha : a ≤ s.re) (hb : s.re ≤ b) {W : G 𝕜 n → ℂ} {w : G 𝕜 m → ℂ}
    (cW : Continuous W) (cw : Continuous w) : ‖PsiM h s W w‖ₑ ≤ SM' h a W w + SM' h b W w := by
  have hm : Measurable fun t : G 𝕜 m => ‖W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h t) * w t * ab (dt t) ((a : ℂ) - ((n : ℂ) - m) / 2)‖ₑ :=
    (((cW.comp (emb_c h)).mul cw).mul (ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.ab_cont _)).enorm.measurable
  unfold PsiM SM'
  rw [← lintegral_add_left hm]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => ?_)
  simp only [enorm_mul]
  rw [← mul_add]
  gcongr
  exact ab_le t ha hb

theorem measurable_majorant_rightTranslate (hI : IwasawaMeasureFormula) (h : m ≤ n) (σ : ℝ) {W : G 𝕜 n → ℂ} {w : G 𝕜 m → ℂ} (cW : Continuous W) (cw : Continuous w) :
    Measurable fun z : G 𝕜 n => SM' h σ (rt z W) w := by
  have : SFinite (νS 𝕜 m) := (hI 𝕜 m).1
  unfold SM'
  have c : Continuous fun p : G 𝕜 n × G 𝕜 m => ‖rt p.1 W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h p.2) * w p.2 * ab (dt p.2) ((σ : ℂ) - ((n : ℂ) - m) / 2)‖ₑ := by
    simp only [rt]
    exact (((cW.comp (((emb_c h).comp continuous_snd).mul continuous_fst)).mul (cw.comp continuous_snd)).mul
      ((ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.ab_cont _).comp continuous_snd)).enorm
  exact c.measurable.lintegral_prod_right'

def TranslatedZetaIntegral₂ (h : m ≤ n) (W : G 𝕜 n → ℂ) (w : G 𝕜 m → ℂ) (s : ℂ) (z : G 𝕜 n) : ℂ := PsiM h s (rt z W) w
def TranslatedZetaMajorant₂ (h : m ≤ n) (y : ℝ) (W : G 𝕜 n → ℂ) (w : G 𝕜 m → ℂ) (σ : ℝ) (z : G 𝕜 n) : ℝ≥0∞ :=
  SM' h σ (rt z W) w + SM' h y (rt z W) w

theorem measurable_translatedZetaMajorant₂ (hI : IwasawaMeasureFormula) (h : m ≤ n) (y σ : ℝ) {W : G 𝕜 n → ℂ} {w : G 𝕜 m → ℂ} (cW : Continuous W) (cw : Continuous w) :
    Measurable (TranslatedZetaMajorant₂ h y W w σ) :=
  (measurable_majorant_rightTranslate hI h σ cW cw).add (measurable_majorant_rightTranslate hI h _ cW cw)

theorem paddedIntegralBounds_translatedZeta (hI : IwasawaMeasureFormula) {h : m ≤ n} {W : G 𝕜 n → ℂ} {w : G 𝕜 m → ℂ} (cW : Continuous W) (cw : Continuous w) {x η ρ y : ℝ}
    {P : ℂ → ℂ} (hy1 : x < y) (hy2 : y ≤ x + η)
    (raw : ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y) (X : Y → G 𝕜 n) (κ : Y → ℂ) (D H : Y → ℝ) (ρ' : ℝ), SFinite ν ∧
      Measurable X ∧ Measurable κ ∧ Measurable D ∧ Measurable H ∧ 0 ≤ ρ' ∧ ρ' ≤ ρ ∧ (∀ y, 0 < D y ∧ 1 ≤ H y ∧ hM (X y) ≤ H y) ∧
      (∀ s : ℂ, x < s.re → s.re ≤ x + η → P s = ∫ y, κ y * (D y : ℂ) ^ s * PsiM h s (rt (X y) W) w ∂ν) ∧
      ∀ σ σ' : ℝ, x < σ → σ ≤ x + η → |σ' - x| ≤ η →
        ∫⁻ y, ENNReal.ofReal (‖κ y‖ * D y ^ σ' * H y ^ η) * SM' h σ (rt (X y) W) w ∂ν < ∞ ∧
        Integrable (fun y => ‖κ y‖ * D y ^ σ' * H y ^ (-ρ')) ν) :
    Pd x η ρ P (TranslatedZetaIntegral₂ h W w) (TranslatedZetaMajorant₂ h y W w) hM := by
  obtain ⟨Y, mY, ν, X, κ, D, H, ρ', sf, mX, mκ, mD, mH, r0, r1, p, e, b⟩ := raw
  refine ⟨Y, mY, ν, X, κ, D, H, sf, mX, mκ, mD, mH, p, e, fun σ σ' hσ hσ' hd => ⟨?_, ?_⟩⟩
  · have A1 := (b σ σ' hσ hσ' hd).1
    have A2 := (b y σ' hy1 hy2 hd).1
    have mB : Measurable fun z => ENNReal.ofReal (‖κ z‖ * D z ^ σ' * H z ^ η) * SM' h σ (rt (X z) W) w :=
      (ENNReal.measurable_ofReal.comp ((mκ.norm.mul (mD.pow_const _)).mul (mH.pow_const _))).mul ((measurable_majorant_rightTranslate hI h σ cW cw).comp mX)
    simp only [TranslatedZetaMajorant₂, mul_add]
    rw [lintegral_add_left mB]
    exact ENNReal.add_lt_top.2 ⟨A1, A2⟩
  · refine (b σ σ' hσ hσ' hd).2.mono' ((mκ.norm.mul (mD.pow_const _)).mul (mH.pow_const _)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    have q := p z
    have n0 : 0 ≤ ‖κ z‖ * D z ^ σ' := by have := q.1; positivity
    have n1 : 0 ≤ H z := zero_le_one.trans q.2.1
    rw [Real.norm_of_nonneg (mul_nonneg n0 (Real.rpow_nonneg n1 _))]
    gcongr
    · exact q.2.1

theorem pd_comp_of_leftInverse {Z Z' : Type} [MeasurableSpace Z] [MeasurableSpace Z'] {x η ρ : ℝ} {P : ℂ → ℂ} {Q : ℂ → Z → ℂ}
    {R : ℝ → Z → ℝ≥0∞} {h : Z → ℝ} (e : Z → Z') (g : Z' → Z) (he : Measurable e) (hge : ∀ z, g (e z) = z)
    (A : Pd x η ρ P Q R h) : Pd x η ρ P (fun s z' => Q s (g z')) (fun σ z' => R σ (g z')) (fun z' => h (g z')) := by
  obtain ⟨Y, mY, ν, X, κ, D, H, sf, mX, mκ, mD, mH, p, a, b⟩ := A
  exact ⟨Y, mY, ν, fun y => e (X y), κ, D, H, sf, he.comp mX, mκ, mD, mH, fun y => by simpa only [hge] using p y,
    fun s h1 h2 => by simpa only [hge] using a s h1 h2, fun σ σ' h1 h2 h3 => by simpa only [hge] using b σ σ' h1 h2 h3⟩

theorem ord_fprod {ι : Type} (T : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ} (h : ∀ i, AnalyticAt ℂ (f i) z) :
    AnalyticAt ℂ (fun s => ∏ i ∈ T, f i s) z ∧ analyticOrderAt (fun s => ∏ i ∈ T, f i s) z = ∑ i ∈ T, analyticOrderAt (f i) z := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact ⟨analyticAt_const, (analyticAt_const (v := (1 : ℂ))).analyticOrderAt_eq_zero.2 one_ne_zero⟩
  | insert i T hi ih =>
    have e : (fun s => ∏ j ∈ insert i T, f j s) = f i * fun s => ∏ j ∈ T, f j s := funext fun s => Finset.prod_insert hi
    rw [e, Finset.sum_insert hi, analyticOrderAt_mul (h i) ih.1, ih.2]
    exact ⟨(h i).mul ih.1, rfl⟩

theorem continuation_after_affine_substitution {c R₀ : ℝ} {r : ℕ} {η : ℝ} (hT : TCη c R₀ r η) {lam x ρ : ℝ} (hl : 1 ≤ lam) (z₀ : ℂ) (hz : z₀.re = 0) {C C₁ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ c * (1 + η)) {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {κ : Y → ℂ} {D H : Y → ℝ}
    (mκ : Measurable κ) (mD : Measurable D) (mH : Measurable H)
    {Ip : Y → ℂ → ℂ} {Fc : ℂ → ℂ} {Mq : ℂ → Y → ℂ} {Bb : ℝ → Y → ℝ≥0∞} (hBm : ∀ σ, Measurable (Bb σ)) (hIm : ∀ s, Measurable (Ip · s))
    (hp : ∀ y, 0 < D y ∧ 1 ≤ H y) (hId : ∀ y, Differentiable ℂ (Ip y))
    (hIb : ∀ y s, ‖s - ((x + lam : ℂ) + z₀)‖ ≤ lam * R₀ → ‖Ip y s‖ ≤ C * H y ^ r)
    (hIe : ∀ y (s : ℂ), x < s.re → Ip y s = Fc s * Mq s y)
    (hFb : ∀ s, ‖s - ((x + lam : ℂ) + z₀)‖ ≤ lam / 2 → ‖Fc s‖ ≤ C₁)
    (hMb : ∀ y (s : ℂ), x + lam / 2 ≤ s.re → s.re ≤ x + 3 * lam / 2 → ‖Mq s y‖ₑ ≤ Bb (x + 3 * lam / 2) y)
    (hInt : ∀ σ σ' : ℝ, x < σ → σ ≤ x + lam * η → |σ' - x| ≤ lam * η →
      ∫⁻ y, ENNReal.ofReal (‖κ y‖ * D y ^ σ' * H y ^ (lam * η)) * Bb σ y ∂ν < ∞ ∧
      Integrable (fun y => ‖κ y‖ * D y ^ σ' * H y ^ (-ρ)) ν) :
    ∃ J, DifferentiableOn ℂ J (Metric.ball ((x + lam : ℂ) + z₀) (2 * lam)) ∧
      ∀ s : ℂ, x < s.re → J s = Fc s * ∫ y, κ y * (D y : ℂ) ^ s * Mq s y ∂ν := by
  have l0 : 0 < lam := by linarith
  have lc : (lam : ℂ) ≠ 0 := by exact_mod_cast l0.ne'
  set φ : ℂ → ℂ := fun s' => x + lam * (s' - x) with hφ
  set ψ : ℂ → ℂ := fun s => x + (s - x) / lam with hψ
  have φψ : ∀ s, φ (ψ s) = s := fun s => by simp only [hφ, hψ]; field_simp; ring
  have φre : ∀ s', (φ s').re = x + lam * (s'.re - x) := fun s' => by simp [hφ]
  have ψre : ∀ s, (ψ s).re = x + (s.re - x) / lam := fun s => by
    simp only [hψ, Complex.add_re, Complex.ofReal_re, Complex.div_ofReal_re, Complex.sub_re]
  set z₁ : ℂ := z₀ / lam with hz₁
  have hz1 : z₁.re = 0 := by simp [hz₁, Complex.div_ofReal_re, hz]
  have nφ : ∀ s', ‖φ s' - ((x + lam : ℂ) + z₀)‖ = lam * ‖s' - ((x + 1 : ℂ) + z₁)‖ := fun s' => by
    have e : φ s' - ((x + lam : ℂ) + z₀) = (lam : ℂ) * (s' - ((x + 1 : ℂ) + z₁)) := by
      simp only [hφ, hz₁]; field_simp; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg l0.le]
  have Dp := fun y => (hp y).1
  set a : ℝ := -(lam - 1) * x with ha
  set κ' : Y → ℂ := fun y => κ y * ((D y ^ a : ℝ) : ℂ) with hκ'
  set D' : Y → ℝ := fun y => D y ^ lam with hD'
  have pw : ∀ y (s' : ℂ), κ' y * (D' y : ℂ) ^ s' = κ y * (D y : ℂ) ^ (φ s') := fun y s' => by
    have d0 : (D y : ℂ) ≠ 0 := by exact_mod_cast (Dp y).ne'
    have e1 : ((D y ^ a : ℝ) : ℂ) = (D y : ℂ) ^ (a : ℂ) := Complex.ofReal_cpow (Dp y).le a
    have e2 : ((D' y : ℝ) : ℂ) ^ s' = (D y : ℂ) ^ ((lam : ℂ) * s') := by
      rw [hD', Complex.ofReal_cpow (Dp y).le lam, ← Complex.cpow_mul]
      · rw [← Complex.ofReal_log (Dp y).le]; simp [Real.pi_pos]
      · rw [← Complex.ofReal_log (Dp y).le]; simp [Real.pi_pos.le]
    show κ y * ((D y ^ a : ℝ) : ℂ) * ((D' y : ℝ) : ℂ) ^ s' = _
    rw [e1, e2, mul_assoc, ← Complex.cpow_add _ _ d0]
    congr 2
    simp only [hφ, ha]; push_cast; ring
  have pn : ∀ y (σ : ℝ), ‖κ' y‖ * D' y ^ σ = ‖κ y‖ * D y ^ (x + lam * (σ - x)) := fun y σ => by
    have q : 0 < D y := Dp y
    rw [hκ', norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg q.le _), hD', ← Real.rpow_mul q.le, mul_assoc,
      ← Real.rpow_add q]
    congr 2
    simp only [ha]; ring
  have mκ' : Measurable κ' := mκ.mul (Complex.measurable_ofReal.comp (mD.pow_const a))
  have mD' : Measurable D' := mD.pow_const lam
  obtain ⟨J', dJ', eJ'⟩ := CyclicBaseChange.I.ComplexArchimedeanExponents.weighted_kernel_moment_consequence hT z₁ hz1 (C := C) (C₁ := C₁) h0 h1 mκ' mD' mH
    (Ip := fun y s' => Ip y (φ s')) (Fc := fun s' => Fc (φ s')) (Mq := fun s' y => Mq (φ s') y)
    (Bb := fun σ y => Bb (x + lam * (σ - x)) y) (fun σ => hBm _) (fun s' => hIm _)
    (fun y => ⟨Real.rpow_pos_of_pos (Dp y) _, (hp y).2⟩)
    (fun y => (hId y).comp (by simp only [hφ]; fun_prop))
    (fun y s' hs' => hIb y _ (by rw [nφ]; exact mul_le_mul_of_nonneg_left hs' l0.le))
    (fun y s' hs' => hIe y _ (by rw [φre]; nlinarith))
    (fun s' hs' => hFb _ (by rw [nφ]; nlinarith [norm_nonneg (s' - ((x + 1 : ℂ) + z₁))]))
    (fun y s' h1' h2' => by
      have := hMb y (φ s') (by rw [φre]; nlinarith) (by rw [φre]; nlinarith)
      rwa [show x + lam * (x + 3 / 2 - x) = x + 3 * lam / 2 by ring])
    (fun σ σ' hσ hσ' hd => by
      have hη : 0 < η := by linarith
      have c1 : x < x + lam * (σ - x) := by nlinarith
      have c2 : x + lam * (σ - x) ≤ x + lam * η := by nlinarith
      have c3 : |x + lam * (σ' - x) - x| ≤ lam * η := by
        rw [show x + lam * (σ' - x) - x = lam * (σ' - x) by ring, abs_mul, abs_of_pos l0]
        exact mul_le_mul_of_nonneg_left hd l0.le
      obtain ⟨A1, A2⟩ := hInt _ _ c1 c2 c3
      refine ⟨lt_of_le_of_lt (lintegral_mono fun y => ?_) A1, A2.congr (ae_of_all _ fun y => ?_)⟩
      · simp only [pn]
        gcongr
        · have := (hp y).1; positivity
        · exact (hp y).2
        · nlinarith
      · simp only [pn])
  refine ⟨fun s => J' (ψ s), dJ'.comp (by simp only [hψ]; fun_prop) fun s hs => ?_, fun s hs => ?_⟩
  · simp only [Metric.mem_ball, dist_eq_norm] at hs ⊢
    have := nφ (ψ s)
    rw [φψ] at this
    rw [this] at hs
    nlinarith [norm_nonneg (ψ s - ((x + 1 : ℂ) + z₁))]
  · have hr : x < (ψ s).re := by
      rw [ψre]
      have : 0 < (s.re - x) / lam := div_pos (by linarith) l0
      linarith
    show J' (ψ s) = _
    rw [eJ' _ hr, φψ]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only []
    rw [pw, φψ]
end GlobalIntegralLemmas
end FontaineMazurTheory.Z
