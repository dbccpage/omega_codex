import Gln.Functoriality.SmallRank.Parts.Part04
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.PolynomialGrowth
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.ApproximateIdentity
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.IwasawaIntegral
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.SchwartzSlices
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.JacquetIntegral
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.ArchimedeanLocalIntegrals
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
theorem lint_cat' : ∃ d : ℝ≥0, d ≠ 0 ∧ ∀ f : (NP (n + 1) → 𝕜) → ℝ≥0∞, Measurable f →
    ∫⁻ Y : NP n → 𝕜, ∫⁻ z : Fin n → 𝕜, f (cat Y z) = d * ∫⁻ Y, f Y := by
  have : ((volume : Measure (NP n → 𝕜)).prod (volume : Measure (Fin n → 𝕜))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨d, d0, hd⟩ := GaugeTorusIntegral.haar_map ((volume : Measure (NP n → 𝕜)).prod (volume : Measure (Fin n → 𝕜))) volume appendColumnLinearEquiv
  refine ⟨d, d0, fun f hf => ?_⟩
  have := lintegral_map (μ := (volume : Measure (NP n → 𝕜)).prod (volume : Measure (Fin n → 𝕜))) hf (cat_c (𝕜 := 𝕜) (n := n)).measurable
  rw [show (fun p : (NP n → 𝕜) × (Fin n → 𝕜) => cat p.1 p.2) = appendColumnLinearEquiv from rfl, hd, lintegral_smul_measure] at this
  rw [← lintegral_prod (fun p : (NP n → 𝕜) × (Fin n → 𝕜) => f (cat p.1 p.2)) (hf.comp cat_c.measurable).aemeasurable]
  exact this.symm
def MIs (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (c : ℝ≥0) : Prop := ∀ (t : G 𝕜 n) (H : G 𝕜 (n + 1) → ℝ≥0∞), Measurable H →
    ∫⁻ Y : NP n → 𝕜, ∫⁻ g, ∫⁻ y : Fin n → 𝕜, H (PP (t⁻¹ * uN Y) y * g) ∂volume ∂νS 𝕜 (n + 1) =
      (c * jc t : ℝ≥0) * ∫⁻ x, H x ∂μG 𝕜 (n + 1)
theorem MIn (hw : IwasawaMeasureFormula) : ∃ c : ℝ≥0, c ≠ 0 ∧ MIs 𝕜 n c := by
  obtain ⟨sf, ⟨c, c0, c1, h⟩, -⟩ := hw 𝕜 (n + 1)
  obtain ⟨d, d0, hd⟩ := lint_cat' (𝕜 := 𝕜) (n := n)
  lift c to ℝ≥0 using c1
  have c0' : c ≠ 0 := by simpa using c0
  refine ⟨d * c⁻¹, mul_ne_zero d0 (inv_ne_zero c0'), fun t H hH => ?_⟩
  have hl := SchwartzFiniteDifferences.μG_left (𝕜 := 𝕜) (n := n + 1)
  have m0 : Continuous fun p : ((NP n → 𝕜) × G 𝕜 (n + 1)) × (Fin n → 𝕜) => em t⁻¹ * (uN (cat p.1.1 p.2) * p.1.2) :=
    continuous_const.mul ((GaugeTorusIntegral.continuous_unipotentOfCoordinates₂.comp (cat_c.comp (continuous_fst.fst.prodMk continuous_snd))).mul continuous_fst.snd)
  have e1 : ∀ (Y : NP n → 𝕜) (g : G 𝕜 (n + 1)), ∫⁻ y : Fin n → 𝕜, H (PP (t⁻¹ * uN Y) y * g) =
      jc t * ∫⁻ z : Fin n → 𝕜, H (em t⁻¹ * (uN (cat Y z) * g)) := fun Y g => by
    simp only [PP_inv_mul_uN, mul_assoc]
    exact lint_mv t (f := fun z => H (em t⁻¹ * (uN (cat Y z) * g)))
      (hH.comp (m0.comp ((continuous_const (y := (Y, g))).prodMk continuous_id)).measurable)
  simp only [e1, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  rw [lintegral_lintegral_swap (hH.comp m0.measurable).lintegral_prod_right'.aemeasurable]
  have e2 : ∀ g : G 𝕜 (n + 1), ∫⁻ Y : NP n → 𝕜, ∫⁻ z : Fin n → 𝕜, H (em t⁻¹ * (uN (cat Y z) * g)) =
      d * ∫⁻ Y, H (em t⁻¹ * (uN Y * g)) := fun g => hd (fun Y => H (em t⁻¹ * (uN Y * g)))
    (hH.comp (continuous_const.mul (GaugeTorusIntegral.continuous_unipotentOfCoordinates₂.mul continuous_const)).measurable)
  simp only [e2, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  rw [← lintegral_mul_left_eq_self H (em t⁻¹), h (fun x => H (em t⁻¹ * x)) (hH.comp (measurable_const_mul _)), ← mul_assoc, ← mul_assoc]
  congr 1
  norm_cast
  field_simp
theorem integral_unfolding_eq_mul_integral_haar (hw : IwasawaMeasureFormula) {c : ℝ≥0} (hc : MIs 𝕜 n c) (t : G 𝕜 n) (H : G 𝕜 (n + 1) → ℂ) (hH : Integrable H (μG 𝕜 (n + 1))) :
    ∫ Y : NP n → 𝕜, ∫ g, ∫ y : Fin n → 𝕜, H (PP (t⁻¹ * uN Y) y * g) ∂volume ∂νS 𝕜 (n + 1) =
      (c * jc t : ℝ≥0) * ∫ x, H x ∂μG 𝕜 (n + 1) := by
  have sf := (hw 𝕜 (n + 1)).1
  set T : (NP n → 𝕜) × G 𝕜 (n + 1) × (Fin n → 𝕜) → G 𝕜 (n + 1) := fun p => PP (t⁻¹ * uN p.1) p.2.2 * p.2.1 with hT
  have mm : Measurable T := ((continuous_PP (continuous_const.mul (GaugeTorusIntegral.continuous_unipotentOfCoordinates₂.comp continuous_fst)) continuous_snd.snd).mul
    continuous_snd.fst).measurable
  have e : (volume.prod ((νS 𝕜 (n + 1)).prod volume)).map T = (c * jc t) • μG 𝕜 (n + 1) := by
    ext s hs
    have ms : Measurable fun p => s.indicator (1 : G 𝕜 (n + 1) → ℝ≥0∞) (T p) := (measurable_one.indicator hs).comp mm
    rw [Measure.smul_apply, ← lintegral_indicator_one hs, ← lintegral_indicator_one hs, lintegral_map (measurable_one.indicator hs) mm,
      lintegral_prod _ ms.aemeasurable, ENNReal.smul_def, smul_eq_mul, ← hc t _ (measurable_one.indicator hs)]
    exact lintegral_congr fun Y => lintegral_prod _ (ms.comp measurable_prodMk_left).aemeasurable
  have i0 : Integrable H ((volume.prod ((νS 𝕜 (n + 1)).prod volume)).map T) := by rw [e]; exact hH.smul_measure_nnreal
  have i := (integrable_map_measure i0.1 mm.aemeasurable).1 i0
  have e2 := integral_map mm.aemeasurable i0.1
  rw [e, integral_smul_nnreal_measure, integral_prod (fun p => H (T p)) i] at e2
  rw [show ((c * jc t : ℝ≥0) : ℂ) * ∫ x, H x ∂μG 𝕜 (n + 1) = (c * jc t) • ∫ x, H x ∂μG 𝕜 (n + 1) by
    rw [NNReal.smul_def, Complex.real_smul], e2]
  refine integral_congr_ae (i.prod_right_ae.mono fun Y hY => ?_)
  exact (integral_prod (fun q => H (T (Y, q))) hY).symm
theorem unfoldN (hw : IwasawaMeasureFormula) (hI : GaugeIntegrability₂) : ∃ c : ℂ, c ≠ 0 ∧ ∀ {b α α' σ} {s : ℂ} {W : G 𝕜 (n + 1) → ℂ} {w : G 𝕜 n → ℂ} {lam}, 0 ≤ α → 0 ≤ α' →
    WhittakerWithSharpGauge b α W → WhittakerWithSharpGauge (!b) α' w → α + α' < s.re → α < σ → IsMultiplierOfExponent (n + 1) σ lam → ∀ Ψ : SchwartzMatrixSpace 𝕜 (n + 1) (n + 1),
    ∫ g, ∫ h, FourierKernelIntegrand b W (fun t => w t * ab (dt t) (s - 1 / 2)) lam Ψ g h ∂μG 𝕜 n ∂νS 𝕜 (n + 1) = c * AdjacentRankRankinSelbergIntegral s (TwistedMatrixConvolution Ψ W lam) w := by
  have sf := (hw 𝕜 (n + 1)).1
  obtain ⟨c, c0, hc⟩ := GaugeTorusIntegral.integral_eq_integral_inv_mul_unipotent hw 𝕜 n
  obtain ⟨c', c0', hc'⟩ := MIn (𝕜 := 𝕜) (n := n) hw
  refine ⟨c * c', mul_ne_zero (by exact_mod_cast c0) (by exact_mod_cast c0'), fun {b α α' σ s W w lam} h0 h0' h h' hs hσ hl Ψ => ?_⟩
  obtain ⟨ε, e0, e1, e3⟩ : ∃ ε > (0 : ℝ), (α + ε) + (α' + ε) < s.re ∧ α + ε < σ :=
    ⟨min ((s.re - α - α') / 3) ((σ - α) / 2), lt_min (by linarith) (by linarith),
      by have := min_le_left ((s.re - α - α') / 3) ((σ - α) / 2); linarith,
      by have := min_le_right ((s.re - α - α') / 3) ((σ - α) / 2); linarith⟩
  have I := KF_int (b := b) hw hI h0 h (β := α + ε) (by linarith) e3 (by linarith) e1 hl Ψ (wt_of h' (β := α' + ε) (by linarith) s)
  have nv : GodementSections.IsUnipotentEquivariant (!b) fun t => w t * ab (dt t) (s - 1 / 2) := fun u hu g => by simp only [h'.ne u hu, EuclideanFourierIntegrals.glDet_unipotent_mul hu, mul_assoc]
  rw [integral_integral_swap I, (hc (fun h => ∫ g, FourierKernelIntegrand b W (fun t => w t * ab (dt t) (s - 1 / 2)) lam Ψ g h ∂νS 𝕜 (n + 1)) I.integral_prod_right).2, mul_assoc, AdjacentRankRankinSelbergIntegral, ← integral_const_mul (c' : ℂ)]
  congr 2; funext t
  simp only [KF_eq lam Ψ h.ne nv, integral_mul_const]
  rw [integral_unfolding_eq_mul_integral_haar hw hc' t _ (Wp_int hI h0 h hσ hl (isContinuousRapidlyDecreasing_schwartz Ψ) (em t))]
  have := congrArg (fun x : ℝ => (x : ℂ)) (jacobian_mul_norm_det_pow t)
  simp only [TwistedMatrixConvolution, NNReal.coe_mul, Complex.ofReal_mul, Complex.ofReal_one] at this ⊢
  linear_combination (c' * (∫ x, Ψ (EuclideanFourierIntegrals.mv x) * W (em t * x) * lam (dt x) ∂μG 𝕜 (n + 1)) * w t * ab (dt t) (s - 1 / 2)) * this
theorem psiB_godement_eq_mul_psiA (hw : IwasawaMeasureFormula) (hI : GaugeIntegrability₂) : ∃ c : ℂ, c ≠ 0 ∧ ∀ {b α α' σ} {s : ℂ} {W : G 𝕜 (n + 1) → ℂ} {w : G 𝕜 n → ℂ} {χ lam : 𝕜 → ℂ} {Φ Θ},
    0 ≤ α → 0 ≤ α' → WhittakerWithSharpGauge b α W → WhittakerWithSharpGauge (!b) α' w → α + α' < s.re → α < σ → IsMultiplierOfExponent (n + 1) σ lam →
    (∀ x y, x ≠ 0 → y ≠ 0 → χ (x * y) = χ x * χ y) → (∀ x, x ≠ 0 → lam x = χ x * ab x (s + n / 2)) →
    ∀ Ψ : SchwartzMatrixSpace 𝕜 (n + 1) (n + 1), ⇑Ψ = RowTensorProduct Φ Θ → EqualRankRankinSelbergIntegral s W (God (!b) χ w Φ) Θ = c * AdjacentRankRankinSelbergIntegral s (TwistedMatrixConvolution Ψ W lam) w := by
  obtain ⟨c, c0, hc⟩ := unfoldN (𝕜 := 𝕜) (n := n) hw hI
  refine ⟨c, c0, fun {b α α' σ s W w χ lam Φ Θ} h0 h0' h h' hs hσ hl hm he Ψ hΨ => ?_⟩
  rw [← hc h0 h0' h h' hs hσ hl Ψ, EqualRankRankinSelbergIntegral]
  congr 1; funext g
  simp only [God, ← integral_mul_const, ← integral_const_mul, Bool.not_not]
  congr 1; funext x
  have dx := EuclideanFourierIntegrals.glDet_ne_zero x
  have dg := EuclideanFourierIntegrals.glDet_ne_zero g
  have e1 : InnerFourierTransform b x g Ψ = (∫ y, Φ (hy x y g) * ps b (lr x⁻¹ ⬝ᵥ y)) * Θ (lr g) := by
    simp only [InnerFourierTransform, hΨ, RowTensorProduct, mirabolic_mul_top_rows, mv_PP_mul_last, ← integral_mul_const]
    congr 1; funext y; ring
  have e2 : ((‖dt x⁻¹‖ ^ dk 𝕜 : ℝ) : ℂ) = ab (dt x)⁻¹ 1 := by simp [ab, EuclideanFourierIntegrals.glDet_inv]
  have e3 : ab (dt x) (s + n / 2) = ab (dt x) ((n - 1) / 2) * ab (dt x) (s - 1 / 2) * ab (dt x) 1 := by
    rw [← EuclideanFourierIntegrals.ab_add dx, ← EuclideanFourierIntegrals.ab_add dx]; congr 1; ring
  have e4 := ab_inv dx (s - 1 / 2)
  have e5 := ab_inv dx 1
  simp only [integral_mul_const, integral_const_mul]
  rw [FourierKernelIntegrand, e1, e2, he _ (mul_ne_zero dx dg), hm _ _ dx dg, EuclideanFourierIntegrals.ab_mul, e3, EuclideanFourierIntegrals.ab_add dg, EuclideanFourierIntegrals.glDet_inv]
  set I := ∫ y, Φ (hy x y g) * ps b (lr x⁻¹ ⬝ᵥ y)
  linear_combination (-(W g * I * Θ (lr g) * χ (dt x) * χ (dt g) * ab (dt x) ((n - 1) / 2) * ab (dt g) s * ab (dt g) (n / 2) * w x⁻¹)) *
    (ab (dt x)⁻¹ 1 * ab (dt x) 1 * e4 + e5)
end CyclicBaseChange.I.ArchimedeanLocalIntegrals
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.ArchimedeanLocalIntegrals
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂
variable {n : ℕ}
theorem exists_CF_chC_eq_ch : ∃ C : CF ℂ, ∃ e : ℤ → C.I, ∀ j u, chC j u = C.ch (e j) u := by
  obtain ⟨-, C, e, h, -⟩ := ArchimedeanWhittakerTheory.GodementSections.exC
  exact ⟨C, e, fun j u => funext fun x => (h j u x).symm⟩
theorem measurable_chC (j : ℤ) (u : ℂ) : Measurable (chC j u) := by
  obtain ⟨C, e, h⟩ := exists_CF_chC_eq_ch; rw [h]; exact C.ms _ _
theorem complexCharacter_mul_of_ne_zero (j : ℤ) (u : ℂ) (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) : chC j u (x * y) = chC j u x * chC j u y := by
  obtain ⟨C, e, h⟩ := exists_CF_chC_eq_ch; rw [h]; exact (C.qc _ _).mul x y hx hy
theorem complexCharacter_one (j : ℤ) (u : ℂ) : chC j u 1 = 1 := by
  obtain ⟨C, e, h⟩ := exists_CF_chC_eq_ch; rw [h]; exact (C.qc _ _).one
theorem complexCharacter_add_exponent (j : ℤ) (u s : ℂ) {x : ℂ} (hx : x ≠ 0) : chC j (s + u) x = chC j u x * ab x s := by
  obtain ⟨C, e, h⟩ := exists_CF_chC_eq_ch; rw [h, h, add_comm]; exact SchwartzFiniteDifferences.characterFamily_add C _ u s hx
theorem norm_complexCharacter₂ (j : ℤ) (u : ℂ) {x : ℂ} (hx : x ≠ 0) : ‖chC j u x‖ = ‖x‖ ^ (dk ℂ * u.re) := by
  obtain ⟨C, e, h⟩ := exists_CF_chC_eq_ch; rw [h, C.sh _ _ _ hx, norm_mul, C.nm _ _ hx, one_mul, EuclideanFourierIntegrals.ab_nrm hx]
theorem lam_Lm (m : ℕ) (j : ℤ) (s : ℂ) : IsMultiplierOfExponent m s.re (lam m j s) := ⟨(measurable_chC j s).mul (EuclideanFourierIntegrals.measurable_absPow _), fun x hx => le_of_eq (by
  rw [lam, norm_mul, norm_complexCharacter₂ j s hx, EuclideanFourierIntegrals.ab_nrm hx, ← Real.rpow_add (norm_pos_iff.2 hx)]; congr 1; simp; ring)⟩
theorem dec_mul_schwartz (Ψ : SchwartzMatrixSpace ℂ n n) (Θ : SchwartzMap (Fin n → ℂ) ℂ) : EuclideanFourierIntegrals.Dec fun x η => Ψ x * Θ η := by
  refine ⟨((Ψ.continuous.comp continuous_fst).mul (Θ.continuous.comp continuous_snd)).measurable, fun N M => ?_⟩
  obtain ⟨A, A0, hA⟩ := (isContinuousRapidlyDecreasing_schwartz Ψ).2 N
  obtain ⟨B, B0, hB⟩ := (isContinuousRapidlyDecreasing_schwartz Θ).2 M
  refine ⟨A * B, fun x η => ?_⟩
  rw [norm_mul]
  calc _ ≤ (A * ph0 N x) * (B * ph0 M η) := mul_le_mul (hA x) (hB η) (norm_nonneg _) (by have := decayWeight_pos N x; positivity)
    _ = _ := by simp only [ph0]; ring
theorem rankinSelberg_succ_godement_eq_sum (hw : IwasawaMeasureFormula) {α α' : ℝ} {j : ℤ} {u s : ℂ} {W w : Fn n} {Φ : SchwartzMatrixSpace ℂ n (n + 1)} {r : ℕ} {Ψ : Fin r → SchwartzMatrixSpace ℂ n n}
    {Θ : Fin r → SchwartzMap (Fin n → ℂ) ℂ} (hu : |u.re| ≤ α) (h0' : 0 ≤ α') (hs : α + α' < s.re) (hW : WhittakerWithSharpGauge true α W) (hV : WhittakerWithSharpGauge false α' w)
    (hΦ : ∀ x η, EuclideanFourierIntegrals.pY false Φ x η = ∑ i, Ψ i x * Θ i η) :
    AdjacentRankRankinSelbergIntegral s (God true (chC j u) W Φ) w = ∑ i, EqualRankRankinSelbergIntegral s W (TwistedMatrixConvolution (Ψ i) w (lam n j (s + u))) (Θ i) := by
  have hI := gauge_integrable_of_iwasawaMeasureFormula hw
  have sf := (hw ℂ n).1
  have h0 : 0 ≤ α := (abs_nonneg _).trans hu
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  have hK := ((EuclideanFourierIntegrals.fk ℂ n Φ).1 false)
  have hr : α' < (s + u).re := by simp; linarith
  have hn : ∀ x : ℂ, x ≠ 0 → ‖chC j (s + u) x‖ = ‖x‖ ^ (dk ℂ * (s + u).re) := fun x hx => norm_complexCharacter₂ j _ hx
  have A := EuclideanFourierIntegrals.zetaIntegral_godement_eq_double_integral (b := true) (χ := chC j u) (χs := chC j (s + u)) (r := (s + u).re) hw hI h0 h0' hW hV hK (measurable_chC j _) (complexCharacter_one j u)
    (complexCharacter_mul_of_ne_zero j u) (fun x hx => complexCharacter_add_exponent j u s hx) hn hs hr
  have I := EuclideanFourierIntegrals.integrable_doubleZetaIntegrand (τ := id) hw hI h0 h0' hW hV continuous_id (fun _ _ => rfl) hK (measurable_chC j (s + u)) hn hs hr
  have Ii := fun i => EuclideanFourierIntegrals.integrable_doubleZetaIntegrand (τ := id) hw hI h0 h0' hW hV continuous_id (fun _ _ => rfl) (dec_mul_schwartz (Ψ i) (Θ i)) (measurable_chC j (s + u)) hn hs hr
  simp only [Bool.not_true] at A
  rw [A, ← integral_integral_swap I]
  refine Eq.trans (integral_prod _ I).symm ?_
  have e : ∀ z, Function.uncurry (EuclideanFourierIntegrals.DoubleZetaIntegrand W w id (EuclideanFourierIntegrals.pY false Φ) s (chC j (s + u))) z =
      ∑ i, Function.uncurry (EuclideanFourierIntegrals.DoubleZetaIntegrand W w id (fun x η => Ψ i x * Θ i η) s (chC j (s + u))) z := fun z => by
    simp only [Function.uncurry, EuclideanFourierIntegrals.DoubleZetaIntegrand, hΦ, Finset.mul_sum, Finset.sum_mul]
  simp only [e]
  rw [integral_finset_sum _ fun i _ => Ii i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_prod _ (Ii i), EqualRankRankinSelbergIntegral]
  congr 1; funext t
  simp only [Function.uncurry, EuclideanFourierIntegrals.DoubleZetaIntegrand, TwistedMatrixConvolution, lam, id, ← integral_const_mul, ← integral_mul_const]
  congr 1; funext x; ring
theorem rankinSelberg_equal_rank_godement_eq (hw : IwasawaMeasureFormula) (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ ∀ (α α' : ℝ) (j : ℤ) (u s : ℂ) (W : Fn (n + 1)) (w : Fn n) (Φ : SchwartzMatrixSpace ℂ n (n + 1))
    (Θ : SchwartzMap (Fin (n + 1) → ℂ) ℂ), |u.re| ≤ α' → 0 ≤ α → α + α' < s.re → WhittakerWithSharpGauge true α W → WhittakerWithSharpGauge false α' w →
    EqualRankRankinSelbergIntegral s W (God false (chC j u) w Φ) Θ =
      c * AdjacentRankRankinSelbergIntegral s (TwistedMatrixConvolution (fun x => Φ (fun i => x i.castSucc) * Θ (x (Fin.last n))) W (lam (n + 1) j (s + u))) w := by
  have hI := gauge_integrable_of_iwasawaMeasureFormula hw
  obtain ⟨c, c0, hc⟩ := psiB_godement_eq_mul_psiA (𝕜 := ℂ) (n := n) hw hI
  refine ⟨c, c0, fun α α' j u s W w Φ Θ hu h0 hs hW hV => ?_⟩
  have h0' : 0 ≤ α' := (abs_nonneg _).trans hu
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  obtain ⟨Ψ, hΨ⟩ := exists_schwartz_rowTensorProduct Φ Θ
  have := hc (b := true) (χ := chC j u) (lam := lam (n + 1) j (s + u)) h0 h0' hW hV hs (σ := (s + u).re) (by simp; linarith) (lam_Lm _ _ _)
    (complexCharacter_mul_of_ne_zero j u) (fun x hx => by
      have e : (((n + 1 : ℕ) : ℂ) - 1) / 2 = n / 2 := by push_cast; ring
      rw [lam, e, complexCharacter_add_exponent j u s hx, EuclideanFourierIntegrals.ab_add hx, mul_assoc]) Ψ hΨ
  rw [show God false = God (𝕜 := ℂ) (n := n) (!true) from rfl, this, hΨ]
  rfl
end CyclicBaseChange.I.ArchimedeanLocalIntegrals
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.ArchimedeanLocalIntegrals
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂
variable {n : ℕ}
theorem ent_eq {x : ℝ} {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (h : ∀ s : ℂ, x < s.re → f s = g s) : f = g := by
  have hz : f =ᶠ[𝓝 (((x + 1 : ℝ)) : ℂ)] g := by
    have : {s : ℂ | x < s.re} ∈ 𝓝 (((x + 1 : ℝ)) : ℂ) := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [this] with s hs using h s hs
  exact AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf.analyticAt z) (fun z _ => hg.analyticAt z) hz
theorem eq_of_continuation_of_continuation {x : ℝ} {F G G' : ℂ → ℂ} (h : Ct x F G) (h' : Ct x F G') : G = G' :=
  ent_eq h.1 h'.1 fun s hs => (h.2 s hs).trans (h'.2 s hs).symm
structure Lin (x : ℝ) (P : ℂ → Fn n → ℂ) (S : Submodule ℂ (Fn n × Fn n)) : Prop where
  add : ∀ s : ℂ, x < s.re → ∀ v ∈ S, ∀ v' ∈ S, P s (v.2 + v'.2) = P s v.2 + P s v'.2
  smul : ∀ s : ℂ, x < s.re → ∀ a : ℂ, ∀ v ∈ S, P s (a • v.2) = a * P s v.2
section
variable {x : ℝ} {e : ℂ → ℂ} {P : ℂ → Fn n → ℂ} {S : Submodule ℂ (Fn n × Fn n)}
theorem Lin.zero (hL : Lin x P S) {s : ℂ} (hs : x < s.re) : P s 0 = 0 := by
  have := hL.smul s hs 0 0 S.zero_mem
  simpa using this
theorem continuation_zero (hL : Lin x P S) : Ct x (fun s => e s * P s (0 : Fn n × Fn n).2) 0 :=
  ⟨differentiable_const _, fun s hs => by simp [hL.zero hs]⟩
theorem continuation_add (hL : Lin x P S) {v v' : Fn n × Fn n} (hv : v ∈ S) (hv' : v' ∈ S) {G G' : ℂ → ℂ} (h : Ct x (fun s => e s * P s v.2) G)
    (h' : Ct x (fun s => e s * P s v'.2) G') : Ct x (fun s => e s * P s (v + v').2) (fun s => G s + G' s) :=
  ⟨h.1.add h'.1, fun s hs => by
    dsimp only
    rw [h.2 s hs, h'.2 s hs, Prod.snd_add, hL.add s hs v hv v' hv']; ring⟩
theorem continuation_smul (hL : Lin x P S) (a : ℂ) {v : Fn n × Fn n} (hv : v ∈ S) {G : ℂ → ℂ} (h : Ct x (fun s => e s * P s v.2) G) :
    Ct x (fun s => e s * P s (a • v).2) (fun s => a * G s) :=
  ⟨(differentiable_const a).mul h.1, fun s hs => by
    dsimp only
    rw [h.2 s hs, Prod.smul_snd, hL.smul s hs a v hv]; ring⟩
theorem ex_span {A : Set (Fn n × Fn n)} (hL : Lin x P (Submodule.span ℂ A)) (hg : ∀ v ∈ A, ∃ G, Ct x (fun s => e s * P s v.2) G) :
    ∀ v ∈ Submodule.span ℂ A, ∃ G, Ct x (fun s => e s * P s v.2) G := fun v hv => by
  induction hv using Submodule.span_induction with
  | mem v h => exact hg v h
  | zero => exact ⟨0, continuation_zero hL⟩
  | add v v' h h' i i' =>
    obtain ⟨G, g⟩ := i; obtain ⟨G', g'⟩ := i'
    exact ⟨_, continuation_add hL h h' g g'⟩
  | smul a v h i =>
    obtain ⟨G, g⟩ := i
    exact ⟨_, continuation_smul hL a h g⟩
theorem P_sum (hL : Lin x P S) {s : ℂ} (hs : x < s.re) {ι : Type} (t : Finset ι) (c : ι → ℂ) (v : ι → Fn n × Fn n) (hv : ∀ i, v i ∈ S) :
    P s (∑ i ∈ t, c i • v i).2 = ∑ i ∈ t, c i * P s (v i).2 := by
  induction t using Finset.induction_on with
  | empty => simpa using hL.zero hs
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Prod.snd_add, hL.add s hs _ (S.smul_mem _ (hv i)) _ (S.sum_mem fun j _ => S.smul_mem _ (hv j)),
      ih, Prod.smul_snd, hL.smul s hs _ _ (hv i)]
variable {T : Fn n × Fn n → ℂ → ℂ}
theorem T_add (hL : Lin x P S) (hT : ∀ v ∈ S, Ct x (fun s => e s * P s v.2) (T v)) {v v' : Fn n × Fn n} (hv : v ∈ S) (hv' : v' ∈ S) :
    T (v + v') = fun s => T v s + T v' s := eq_of_continuation_of_continuation (hT _ (S.add_mem hv hv')) (continuation_add hL hv hv' (hT v hv) (hT v' hv'))
theorem T_smul (hL : Lin x P S) (hT : ∀ v ∈ S, Ct x (fun s => e s * P s v.2) (T v)) (a : ℂ) {v : Fn n × Fn n} (hv : v ∈ S) :
    T (a • v) = fun s => a * T v s := eq_of_continuation_of_continuation (hT _ (S.smul_mem a hv)) (continuation_smul hL a hv (hT v hv))
theorem T_zero (hL : Lin x P S) (hT : ∀ v ∈ S, Ct x (fun s => e s * P s v.2) (T v)) : T 0 = 0 := eq_of_continuation_of_continuation (hT _ S.zero_mem) (continuation_zero hL)
theorem T_snd (hL : Lin x P S) (hT : ∀ v ∈ S, Ct x (fun s => e s * P s v.2) (T v)) {v : Fn n × Fn n} (hv : v ∈ S) (h : v.2 = 0) : T v = 0 :=
  eq_of_continuation_of_continuation (hT _ hv) ⟨differentiable_const _, fun s hs => by simp [h, hL.zero hs]⟩
theorem T_sum (hL : Lin x P S) (hT : ∀ v ∈ S, Ct x (fun s => e s * P s v.2) (T v)) {ι : Type} (t : Finset ι) (c : ι → ℂ) (v : ι → Fn n × Fn n)
    (hv : ∀ i, v i ∈ S) (s : ℂ) : T (∑ i ∈ t, c i • v i) s = ∑ i ∈ t, c i * T (v i) s := by
  induction t using Finset.induction_on with
  | empty => simp [T_zero hL hT]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, T_add hL hT (S.smul_mem _ (hv i)) (S.sum_mem fun j _ => S.smul_mem _ (hv j)), T_smul hL hT _ (hv i)]
    simp only [ih]
theorem zetaVector_mem {r : ℕ} {v : Fin r → Fn n × Fn n} {c : Fin r → ℂ → ℂ} {V : ℂ → Fn n × Fn n} (hv : ∀ i, v i ∈ S)
    (hV : ∀ s, V s = ∑ i, c i s • v i) (s : ℂ) : V s ∈ S := by
  rw [hV]; exact S.sum_mem fun j _ => S.smul_mem _ (hv j)
theorem exists_continuation_of_entire_sum (hL : Lin x P S) (hT : ∀ v ∈ S, Ct x (fun s => e s * P s v.2) (T v)) {r : ℕ} {v : Fin r → Fn n × Fn n} {c : Fin r → ℂ → ℂ}
    {V : ℂ → Fn n × Fn n} (hv : ∀ i, v i ∈ S) (hc : ∀ i, Differentiable ℂ (c i)) (hV : ∀ s, V s = ∑ i, c i s • v i) (m : ℂ) :
    ∃ H, Ct x (fun s => e s * P s (V (s + m)).2) H ∧ ∀ s, H s = T (V (s + m)) s := by
  refine ⟨fun s => T (V (s + m)) s, ⟨?_, fun s hs => ?_⟩, fun _ => rfl⟩
  · have : (fun s => T (V (s + m)) s) = fun s => ∑ i, c i (s + m) * T (v i) s := funext fun s => by rw [hV, T_sum hL hT _ _ _ hv]
    rw [this]
    exact Differentiable.fun_sum fun i _ => ((hc i).comp (differentiable_id.add (differentiable_const m))).mul (hT _ (hv i)).1
  · dsimp only
    rw [hV, T_sum hL hT _ _ _ hv, P_sum hL hs _ _ _ hv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hT _ (hv i)).2 s hs]; ring
theorem differentiable_continuation_of_entire_sum (hL : Lin x P S) (hT : ∀ v ∈ S, Ct x (fun s => e s * P s v.2) (T v)) {r : ℕ} {v : Fin r → Fn n × Fn n} {c : Fin r → ℂ → ℂ}
    {V : ℂ → Fn n × Fn n} (hv : ∀ i, v i ∈ S) (hc : ∀ i, Differentiable ℂ (c i)) (hV : ∀ s, V s = ∑ i, c i s • v i) (s₀ : ℂ) :
    Differentiable ℂ fun s => T (V s) s₀ := by
  have : (fun s => T (V s) s₀) = fun s => ∑ i, c i s * T (v i) s₀ := funext fun s => by rw [hV, T_sum hL hT _ _ _ hv]
  rw [this]
  exact Differentiable.fun_sum fun i _ => (hc i).mul (differentiable_const _)
theorem nz (hL : Lin x P S) (hT : ∀ v ∈ S, Ct x (fun s => e s * P s v.2) (T v)) {D : Set (Fn n × Fn n)} (hD : D ⊆ S) (hS : S ≤ Submodule.span ℂ D)
    {v₀ : Fn n × Fn n} (h₀ : v₀ ∈ S) {s₀ : ℂ} (hne : T v₀ s₀ ≠ 0) : ∃ d ∈ D, T d s₀ ≠ 0 := by
  by_contra hc
  push Not at hc
  have hDS : Submodule.span ℂ D ≤ S := Submodule.span_le.2 hD
  have key : ∀ v ∈ Submodule.span ℂ D, T v s₀ = 0 := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem v h => exact hc v h
    | zero => simp [T_zero hL hT]
    | add v v' h h' i i' => rw [T_add hL hT (hDS h) (hDS h')]; simp [i, i']
    | smul a v h i => rw [T_smul hL hT a (hDS h)]; simp [i]
  exact hne (key _ (hS h₀))
end
end CyclicBaseChange.I.ArchimedeanLocalIntegrals
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.ArchimedeanLocalIntegrals
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂
variable {n : ℕ}
theorem eps_ex {α α' σ : ℝ} (h : α + α' < σ) : ∃ ε > (0 : ℝ), (α + ε) + (α' + ε) < σ :=
  ⟨(σ - α - α') / 3, by linarith, by linarith⟩
theorem integrable_rankinSelberg_integrand_succ (hI : GaugeIntegrability₂) {b b' : Bool} {α α' : ℝ} {W : Fn (n + 1)} {w : Fn n} (h0 : 0 ≤ α) (h0' : 0 ≤ α') (hW : WhittakerWithSharpGauge b α W) (hw : WhittakerWithSharpGauge b' α' w)
    {s : ℂ} (hs : α + α' < s.re) : Integrable (fun h => W (em h) * w h * ab (dt h) (s - 1 / 2)) (νS ℂ n) := by
  obtain ⟨ε, e0, e1⟩ := eps_ex hs
  obtain ⟨N, i1, -⟩ := (hI ℂ n (α + ε) (α' + ε) s.re (by linarith) (by linarith)).1 e1
  obtain ⟨A, bA⟩ := hW.bd ε e0 N
  obtain ⟨B, bB⟩ := hw.bd ε e0 0
  refine (i1.const_mul (A * B)).mono' ((((hW.cont.comp GaugeIntegrability₃.em_cont).measurable.mul hw.cont.measurable).mul
    ((EuclideanFourierIntegrals.measurable_absPow _).comp EuclideanFourierIntegrals.continuous_glDet.measurable)).aestronglyMeasurable) (.of_forall fun h => ?_)
  have a1 := bA (em h)
  have a2 := bB h
  have p1 := (norm_nonneg _).trans a1
  rw [norm_mul, norm_mul, EuclideanFourierIntegrals.ab_nrm (EuclideanFourierIntegrals.glDet_ne_zero h)]
  have e : (s - 1 / 2).re = s.re - 1 / 2 := by simp
  rw [e]
  calc _ ≤ (A * gg (α + ε) N (em h)) * (B * gg (α' + ε) 0 h) * ‖dt h‖ ^ (dk ℂ * (s.re - 1 / 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul a1 a2 (norm_nonneg _) p1) (by positivity)
    _ = _ := by ring
theorem integrable_rankinSelberg_integrand_equal_rank (hI : GaugeIntegrability₂) {b b' : Bool} {α α' : ℝ} {W w : Fn n} {Θ : (Fin n → ℂ) → ℂ} (h0 : 0 ≤ α) (h0' : 0 ≤ α') (hW : WhittakerWithSharpGauge b α W) (hw : WhittakerWithSharpGauge b' α' w)
    (hΘ : IsContinuousRapidlyDecreasing Θ) {s : ℂ} (hs : α + α' < s.re) : Integrable (fun h => W h * w h * Θ (lr h) * ab (dt h) s) (νS ℂ n) := by
  obtain ⟨ε, e0, e1⟩ := eps_ex hs
  obtain ⟨N, -, i1⟩ := (hI ℂ n (α + ε) (α' + ε) s.re (by linarith) (by linarith)).1 e1
  obtain ⟨A, bA⟩ := hW.bd ε e0 N
  obtain ⟨B, bB⟩ := hw.bd ε e0 0
  obtain ⟨C, C0, bC⟩ := hΘ.2 N
  refine (i1.const_mul (A * B * C)).mono' (((hW.cont.measurable.mul hw.cont.measurable).mul (hΘ.1.comp EuclideanFourierIntegrals.lr_c).measurable).mul
    ((EuclideanFourierIntegrals.measurable_absPow _).comp EuclideanFourierIntegrals.continuous_glDet.measurable)).aestronglyMeasurable (.of_forall fun h => ?_)
  have a1 := bA h
  have a2 := bB h
  have a3 := bC (lr h)
  have p1 := (norm_nonneg _).trans a1
  have p2 := (norm_nonneg _).trans a2
  rw [norm_mul, norm_mul, norm_mul, EuclideanFourierIntegrals.ab_nrm (EuclideanFourierIntegrals.glDet_ne_zero h)]
  calc _ ≤ (A * gg (α + ε) N h) * (B * gg (α' + ε) 0 h) * (C * ph0 N (lr h)) * ‖dt h‖ ^ (dk ℂ * s.re) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul a1 a2 (norm_nonneg _) p1) a3 (norm_nonneg _) (mul_nonneg p1 p2)) (by positivity)
    _ = _ := by simp only [ph0]; ring
theorem linear_rankinSelberg_succ (hI : GaugeIntegrability₂) {α α' : ℝ} {w : Fn n} {S : Submodule ℂ (Fn (n + 1) × Fn (n + 1))} (h0 : 0 ≤ α) (h0' : 0 ≤ α')
    (hw : WhittakerWithSharpGauge false α' w) (hS : ∀ v ∈ S, WhittakerWithSharpGauge true α v.2) : Lin (α + α') (fun s f => AdjacentRankRankinSelbergIntegral s f w) S :=
  ⟨fun s hs v hv v' hv' => by
    simp only [AdjacentRankRankinSelbergIntegral, Pi.add_apply, add_mul]
    exact integral_add (integrable_rankinSelberg_integrand_succ hI h0 h0' (hS v hv) hw hs) (integrable_rankinSelberg_integrand_succ hI h0 h0' (hS v' hv') hw hs),
   fun s hs a v hv => by simp only [AdjacentRankRankinSelbergIntegral, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]⟩
theorem linear_rankinSelberg_equal_rank (hI : GaugeIntegrability₂) {α α' : ℝ} {W : Fn n} {Θ : (Fin n → ℂ) → ℂ} {S : Submodule ℂ (Fn n × Fn n)} (h0 : 0 ≤ α) (h0' : 0 ≤ α')
    (hW : WhittakerWithSharpGauge true α W) (hΘ : IsContinuousRapidlyDecreasing Θ) (hS : ∀ v ∈ S, WhittakerWithSharpGauge false α' v.2) : Lin (α + α') (fun s f => EqualRankRankinSelbergIntegral s W f Θ) S :=
  ⟨fun s hs v hv v' hv' => by
    simp only [EqualRankRankinSelbergIntegral, Pi.add_apply, add_mul, mul_add]
    exact integral_add (integrable_rankinSelberg_integrand_equal_rank hI h0 h0' hW (hS v hv) hΘ hs) (integrable_rankinSelberg_integrand_equal_rank hI h0 h0' hW (hS v' hv') hΘ hs),
   fun s hs a v hv => by
    simp only [EqualRankRankinSelbergIntegral, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]; congr 1; funext h; ring⟩
theorem iL_succ_succ_eq_mul_iZ (l l' : ℕ → ℤ) (μ μ' : ℕ → ℂ) (n : ℕ) (s : ℂ) :
    iL l μ (n + 1) l' μ' (n + 1) s = iL l μ (n + 1) l' μ' n s * iZ l μ (n + 1) (l' n) (s + μ' n) := Finset.prod_range_succ _ _
theorem iL_succ_left_eq_mul_iZ (l l' : ℕ → ℤ) (μ μ' : ℕ → ℂ) (n : ℕ) (s : ℂ) :
    iL l μ (n + 1) l' μ' n s = iL l μ n l' μ' n s * iZ l' μ' n (l n) (s + μ n) := by
  simp only [iL, iZ, Finset.prod_range_succ, Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [add_comm (l n), show s + μ' c + μ n = s + μ n + μ' c by ring]
theorem wp_sum (hI : GaugeIntegrability₂) {m : ℕ} {b α σ} {W : Fn m} (h0 : 0 ≤ α) (h : WhittakerWithSharpGauge b α W) (hσ : α < σ) {la} (hl : IsMultiplierOfExponent m σ la) {r : ℕ}
    (f : Fin r → SquareArraySpace ℂ m → ℂ) (hf : ∀ i, IsContinuousRapidlyDecreasing (f i)) : TwistedMatrixConvolution (fun x => ∑ i, f i x) W la = ∑ i, TwistedMatrixConvolution (f i) W la := by
  funext g
  simp only [TwistedMatrixConvolution, Finset.sum_mul, Finset.sum_apply]
  exact integral_finsetSum _ fun i _ => Wp_int hI h0 h hσ hl (hf i) g
theorem S0 (b) (l : ℕ → ℤ) (μ : ℕ → ℂ) : S b l μ 0 = Submodule.span ℂ {((1 : Fn 0), (1 : Fn 0))} := rfl
theorem nu0 (f : Fn 0) : ∫ t, f t ∂νS ℂ 0 = f 1 := by
  have := isProbabilityMeasure_hm (MaximalCompactGL ℂ 0)
  have c : ∀ t : Gc 0, t = 1 := fun t => Units.ext (Subsingleton.elim _ _)
  have m : Measurable fun p : (Fin 0 → ℝ) × MaximalCompactGL ℂ 0 => (dg p.1 : Gc 0) * p.2.1 := by
    have : (fun p : (Fin 0 → ℝ) × MaximalCompactGL ℂ 0 => (dg p.1 : Gc 0) * p.2.1) = fun _ => 1 := funext fun p => c _
    rw [this]; exact measurable_const
  have mu : νS ℂ 0 univ = 1 := by
    unfold νS
    rw [Measure.map_apply m MeasurableSet.univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := hm (MaximalCompactGL ℂ 0)), mul_one,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp [volume_pi, Measure.pi_of_empty]
  have : f = fun _ => f 1 := funext fun t => by rw [c t]
  rw [this]
  simp [Measure.real, mu]
theorem rankinSelberg_rank_zero (s : ℂ) (W w : Fn 0) (Θ : (Fin 0 → ℂ) → ℂ) : EqualRankRankinSelbergIntegral s W w Θ = W 1 * w 1 * Θ (lr 1) := by
  rw [EqualRankRankinSelbergIntegral, nu0 (fun h => W h * w h * Θ (lr h) * ab (dt h) s)]
  simp [dt, ab]
theorem base (x : ℝ) (l l' : ℕ → ℤ) (μ μ' : ℕ → ℂ) :
    (∀ W ∈ S true l μ 0, ∀ w ∈ S false l' μ' 0, ∀ Θ, PG1 Θ → ∃ G, Ct x (fun s => iL l μ 0 l' μ' 0 s * EqualRankRankinSelbergIntegral s W.2 w.2 Θ) G) ∧
    ∀ s₀ : ℂ, ∃ W ∈ S true l μ 0, ∃ w ∈ S false l' μ' 0, ∃ Θ G, PG1 Θ ∧ Ct x (fun s => iL l μ 0 l' μ' 0 s * EqualRankRankinSelbergIntegral s W.2 w.2 Θ) G ∧ G s₀ ≠ 0 := by
  have e : ∀ s, iL l μ 0 l' μ' 0 s = 1 := fun s => by simp [iL]
  refine ⟨fun W _ w _ Θ _ => ⟨fun _ => W.2 1 * w.2 1 * Θ (lr 1), differentiable_const _, fun s _ => by simp only [e, rankinSelberg_rank_zero, one_mul]⟩,
    fun s₀ => ⟨(1, 1), by rw [S0]; exact Submodule.mem_span_singleton_self _, (1, 1), by rw [S0]; exact Submodule.mem_span_singleton_self _,
      fun _ => 1, fun _ => 1, ⟨1, fun x => by simp [ev]⟩, ⟨differentiable_const _, fun s _ => by simp [e, rankinSelberg_rank_zero]⟩, one_ne_zero⟩⟩
end CyclicBaseChange.I.ArchimedeanLocalIntegrals
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.ArchimedeanLocalIntegrals
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂
variable {n : ℕ}
def HasEntireFiniteExpansion (S : Submodule ℂ (Fn n × Fn n)) (V : ℂ → Fn n × Fn n) : Prop := ∃ (r : ℕ) (v : Fin r → Fn n × Fn n) (c : Fin r → ℂ → ℂ),
  (∀ i, v i ∈ S ∧ Differentiable ℂ (c i)) ∧ ∀ s, V s = ∑ i, c i s • v i
theorem hasEntireFiniteExpansion_of_zeta_family {b l μ α j} {u : Fn n × Fn n} {Ψ V} (h : ZV b l μ α j u Ψ V) : HasEntireFiniteExpansion (S b l μ n) V ∧ ∀ s : ℂ, α < s.re →
    V s = iZ l μ n j s • (TwistedMatrixConvolution Ψ u.1 (lam n j s), TwistedMatrixConvolution Ψ u.2 (lam n j s)) := by
  obtain ⟨r, v, c, h1, h2, h3⟩ := h
  exact ⟨⟨r, v, c, h1, h2⟩, h3⟩
section
variable {x : ℝ} {e : ℂ → ℂ} {P : ℂ → Fn n → ℂ} {S : Submodule ℂ (Fn n × Fn n)} {T : Fn n × Fn n → ℂ → ℂ} {V : ℂ → Fn n × Fn n}
theorem mem_of_hasEntireFiniteExpansion (h : HasEntireFiniteExpansion S V) (s : ℂ) : V s ∈ S := by
  obtain ⟨r, v, c, h1, h2⟩ := h
  exact zetaVector_mem (fun i => (h1 i).1) h2 s
theorem exists_continuation_of_hasEntireFiniteExpansion (hL : Lin x P S) (hT : ∀ v ∈ S, Ct x (fun s => e s * P s v.2) (T v)) (h : HasEntireFiniteExpansion S V) (m : ℂ) :
    ∃ H, Ct x (fun s => e s * P s (V (s + m)).2) H ∧ ∀ s, H s = T (V (s + m)) s := by
  obtain ⟨r, v, c, h1, h2⟩ := h
  exact exists_continuation_of_entire_sum hL hT (fun i => (h1 i).1) (fun i => (h1 i).2) h2 m
theorem differentiable_continuation_of_hasEntireFiniteExpansion (hL : Lin x P S) (hT : ∀ v ∈ S, Ct x (fun s => e s * P s v.2) (T v)) (h : HasEntireFiniteExpansion S V) (s₀ : ℂ) :
    Differentiable ℂ fun s => T (V s) s₀ := by
  obtain ⟨r, v, c, h1, h2⟩ := h
  exact differentiable_continuation_of_entire_sum hL hT (fun i => (h1 i).1) (fun i => (h1 i).2) h2 s₀
theorem T_eq (hT : ∀ v ∈ S, Ct x (fun s => e s * P s v.2) (T v)) {v v' : Fn n × Fn n} (hv : v ∈ S) (hv' : v' ∈ S) (h : v.2 = v'.2) : T v = T v' :=
  eq_of_continuation_of_continuation (hT v hv) (h ▸ hT v' hv')
end
theorem small_exponents_of_succ {α : ℝ} {μ : ℕ → ℂ} (h : Sm α μ (n + 1)) : Sm α μ n := ⟨h.1, h.2.1, fun a ha => h.2.2 a (by omega)⟩
theorem polyGaussian_dc (hP : PGF) {Θ : (Fin n → ℂ) → ℂ} (h : PG1 Θ) : IsContinuousRapidlyDecreasing Θ := by
  obtain ⟨T, rfl⟩ := hP.1 _ Θ h
  exact isContinuousRapidlyDecreasing_schwartz T
theorem sectionSpace_succ_eq_span (b l μ n) : S b l μ (n + 1) = Submodule.span ℂ {v | ∃ u ∈ S b l μ n, ∃ Φ, PG Φ ∧
    v = (GodementSection (chC (l n) (μ n)) u.1 Φ, God b (chC (l n) (μ n)) u.2 Φ)} := rfl
theorem rankinSelberg_equal_rank_smul (s a : ℂ) (W f : Fn n) (Θ : (Fin n → ℂ) → ℂ) : EqualRankRankinSelbergIntegral s W (a • f) Θ = a * EqualRankRankinSelbergIntegral s W f Θ := by
  simp only [EqualRankRankinSelbergIntegral, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]; congr 1; funext h; ring
theorem rankinSelberg_succ_smul (s a : ℂ) (f : Fn (n + 1)) (w : Fn n) : AdjacentRankRankinSelbergIntegral s (a • f) w = a * AdjacentRankRankinSelbergIntegral s f w := by
  simp only [AdjacentRankRankinSelbergIntegral, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
def GodementInductionStatement (x : ℝ) (l : ℕ → ℤ) (μ : ℕ → ℂ) (l' : ℕ → ℤ) (μ' : ℕ → ℂ) (n : ℕ) : Prop :=
  (∀ W ∈ S true l μ n, ∀ w ∈ S false l' μ' n, ∀ Θ, PG1 Θ → ∃ G, Ct x (fun s => iL l μ n l' μ' n s * EqualRankRankinSelbergIntegral s W.2 w.2 Θ) G) ∧
    ∀ s₀ : ℂ, ∃ W ∈ S true l μ n, ∃ w ∈ S false l' μ' n, ∃ Θ G, PG1 Θ ∧ Ct x (fun s => iL l μ n l' μ' n s * EqualRankRankinSelbergIntegral s W.2 w.2 Θ) G ∧ G s₀ ≠ 0
def PairContinuation (x : ℝ) (l : ℕ → ℤ) (μ : ℕ → ℂ) (l' : ℕ → ℤ) (μ' : ℕ → ℂ) (n : ℕ) : Prop :=
  (∀ W ∈ S true l μ (n + 1), ∀ w ∈ S false l' μ' n, ∃ G, Ct x (fun s => iL l μ (n + 1) l' μ' n s * AdjacentRankRankinSelbergIntegral s W.2 w.2) G) ∧
    ∀ s₀ : ℂ, ∃ W ∈ S true l μ (n + 1), ∃ w ∈ S false l' μ' n, ∃ G, Ct x (fun s => iL l μ (n + 1) l' μ' n s * AdjacentRankRankinSelbergIntegral s W.2 w.2) G ∧ G s₀ ≠ 0
variable {l l' : ℕ → ℤ} {μ μ' : ℕ → ℂ} {α α' : ℝ}
theorem normalised_rankinSelberg_succ_godement (hR : Rec) (hS : Sm α μ (n + 1)) (h0' : 0 ≤ α') {W w : Fn n} (hW : WhittakerWithSharpGauge true α W) (hw : WhittakerWithSharpGauge false α' w) {Φ : SchwartzMatrixSpace ℂ n (n + 1)} {r : ℕ}
    {Ψ : Fin r → SchwartzMatrixSpace ℂ n n} {Θ : Fin r → SchwartzMap (Fin n → ℂ) ℂ} (hΦ : ∀ x η, EuclideanFourierIntegrals.pY false Φ x η = ∑ i, Ψ i x * Θ i η)
    {V : Fin r → ℂ → Fn n × Fn n} (hV : ∀ i (s : ℂ), α' < s.re → (V i s).2 = iZ l' μ' n (l n) s • TwistedMatrixConvolution (Ψ i) w (lam n (l n) s))
    {s : ℂ} (hs : α + α' < s.re) : iL l μ (n + 1) l' μ' n s * AdjacentRankRankinSelbergIntegral s (God true (chC (l n) (μ n)) W Φ) w =
      ∑ i, iL l μ n l' μ' n s * EqualRankRankinSelbergIntegral s W (V i (s + μ n)).2 (Θ i) := by
  have hu := hS.2.2 n (by omega)
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  rw [(hR n).1 α α' (l n) (μ n) s W w Φ r Ψ Θ hu h0' hs hW hw hΦ, iL_succ_left_eq_mul_iZ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hV i _ (by simp; linarith), rankinSelberg_equal_rank_smul]; ring
theorem pairContinuation_of_equal_rank (hI : IwasawaMeasureFormula) (hP : PGF) (hSB : SB) (h1 : GJ1) (h2 : GJ2) (hR : Rec) (hS : Sm α μ (n + 1)) (hS' : Sm α' μ' n)
    (hB : GodementInductionStatement (α + α') l μ l' μ' n) : PairContinuation (α + α') l μ l' μ' n := by
  have hG := gauge_integrable_of_iwasawaMeasureFormula hI
  have h0 := hS.1
  have h0' := hS'.1
  have w1 : ∀ v ∈ S true l μ (n + 1), WhittakerWithSharpGauge true α v.2 := fun v hv => (hSB true l μ α (n + 1) hS v hv).2.1
  have w0 : ∀ v ∈ S true l μ n, WhittakerWithSharpGauge true α v.2 := fun v hv => (hSB true l μ α n (small_exponents_of_succ hS) v hv).2.1
  have w2 : ∀ v ∈ S false l' μ' n, WhittakerWithSharpGauge false α' v.2 := fun v hv => (hSB false l' μ' α' n hS' v hv).2.1
  obtain ⟨hB1, hB2⟩ := hB
  have exT : ∀ u ∈ S true l μ n, ∀ Θ, PG1 Θ → ∃ T : Fn n × Fn n → ℂ → ℂ, ∀ v ∈ S false l' μ' n,
      Ct (α + α') (fun s => iL l μ n l' μ' n s * EqualRankRankinSelbergIntegral s u.2 v.2 Θ) (T v) := fun u hu Θ hΘ => by
    have := fun v hv => hB1 u hu v hv Θ hΘ
    choose! T hT using this
    exact ⟨T, hT⟩
  refine ⟨fun W hW w hw => ?_, fun s₀ => ?_⟩
  · refine ex_span (A := {v | ∃ u ∈ S true l μ n, ∃ Φ, PG Φ ∧ v = (GodementSection (chC (l n) (μ n)) u.1 Φ, God true (chC (l n) (μ n)) u.2 Φ)})
      (e := iL l μ (n + 1) l' μ' n) (P := fun s f => AdjacentRankRankinSelbergIntegral s f w.2) (linear_rankinSelberg_succ hG h0 h0' (w2 w hw) w1) ?_ W hW
    rintro v ⟨u, hu, Φ', hΦ', rfl⟩
    obtain ⟨Φ, rfl⟩ := ((hP.2 n (n + 1)).1 Φ' hΦ').1
    obtain ⟨r, Ψ, Θ, g1, g2⟩ := (hP.2 n 0).2.1 false Φ hΦ'
    have a1 := fun i => ((hP.2 n n).1 (Ψ i) (g1 i).1).1
    choose Ψs eΨ using a1
    have a2 := fun i => hP.1 _ (Θ i) (g1 i).2
    choose Θs eΘ using a2
    have a3 := fun i => h1 false l' μ' α' (l n) n hS' w hw (Ψ i) (g1 i).1
    choose V hV using a3
    have ex : ∀ i, ∃ H, Ct (α + α') (fun s => iL l μ n l' μ' n s * EqualRankRankinSelbergIntegral s u.2 (V i (s + μ n)).2 (Θ i)) H := fun i => by
      obtain ⟨T, hT⟩ := exT u hu (Θ i) (g1 i).2
      obtain ⟨H, hH, -⟩ := exists_continuation_of_hasEntireFiniteExpansion (P := fun s f => EqualRankRankinSelbergIntegral s u.2 f (Θ i)) (linear_rankinSelberg_equal_rank hG h0 h0' (w0 u hu) (polyGaussian_dc hP (g1 i).2) w2) hT (hasEntireFiniteExpansion_of_zeta_family (hV i)).1 (μ n)
      exact ⟨H, hH⟩
    choose H hH using ex
    refine ⟨fun s => ∑ i, H i s, Differentiable.fun_sum fun i _ => (hH i).1, fun s hs => ?_⟩
    have := normalised_rankinSelberg_succ_godement (l := l) (l' := l') (μ' := μ') (s := s) (V := V) (Ψ := Ψs) (Θ := Θs) (Φ := Φ) hR hS h0' (w0 u hu) (w2 w hw)
      (fun x η => by simp only [eΨ, eΘ]; exact g2 x η)
      (fun i s hs => by rw [(hasEntireFiniteExpansion_of_zeta_family (hV i)).2 s hs, eΨ]; rfl) hs
    simp only [eΘ] at this
    refine Eq.trans (Finset.sum_congr rfl fun i _ => (hH i).2 s hs) this.symm
  · obtain ⟨W0, hW0, w0', hw0, Θ0, G0, hΘ0, hG0, hne⟩ := hB2 s₀
    obtain ⟨T, hT⟩ := exT W0 hW0 Θ0 hΘ0
    have hL := linear_rankinSelberg_equal_rank (S := S false l' μ' n) hG h0 h0' (w0 W0 hW0) (polyGaussian_dc hP hΘ0) w2
    have e0 : T w0' = G0 := eq_of_continuation_of_continuation (hT _ hw0) hG0
    obtain ⟨d, ⟨u, hu, Ψ, V, hΨ, hZ, rfl⟩, hd⟩ := nz (P := fun s f => EqualRankRankinSelbergIntegral s W0.2 f Θ0) hL hT
      (fun d => by rintro ⟨u, hu, Ψ, V, hΨ, hZ, rfl⟩; exact mem_of_hasEntireFiniteExpansion (hasEntireFiniteExpansion_of_zeta_family hZ).1 _)
      (h2 false l' μ' α' (l n) n (s₀ + μ n) hS') hw0 (by rw [e0]; exact hne)
    obtain ⟨Φ', hΦ', g⟩ := (hP.2 n 0).2.2.1 false Ψ Θ0 hΨ hΘ0
    obtain ⟨Φ, rfl⟩ := ((hP.2 n (n + 1)).1 Φ' hΦ').1
    obtain ⟨Ψs, rfl⟩ := ((hP.2 n n).1 Ψ hΨ).1
    obtain ⟨Θs, rfl⟩ := hP.1 _ Θ0 hΘ0
    obtain ⟨H, hH, eH⟩ := exists_continuation_of_hasEntireFiniteExpansion (P := fun s f => EqualRankRankinSelbergIntegral s W0.2 f Θs) hL hT (hasEntireFiniteExpansion_of_zeta_family hZ).1 (μ n)
    refine ⟨_, Submodule.subset_span ⟨W0, hW0, Φ, hΦ', rfl⟩, u, hu, H, ⟨hH.1, fun s hs => ?_⟩, by rw [eH]; exact hd⟩
    have := normalised_rankinSelberg_succ_godement (l := l) (l' := l') (μ' := μ') (r := 1) (s := s) (V := fun _ => V) (Ψ := fun _ => Ψs) (Θ := fun _ => Θs) (Φ := Φ) hR hS h0'
      (w0 W0 hW0) (w2 u hu) (fun x η => by simpa using g x η) (fun i s hs => by rw [(hasEntireFiniteExpansion_of_zeta_family hZ).2 s hs]; rfl) hs
    simp only [Finset.univ_unique, Finset.sum_singleton] at this
    exact (hH.2 s hs).trans this.symm
end CyclicBaseChange.I.ArchimedeanLocalIntegrals
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.ArchimedeanLocalIntegrals
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂
variable {n : ℕ} {l l' : ℕ → ℤ} {μ μ' : ℕ → ℂ} {α α' : ℝ}
def Tq (Φ : (Fin n → Fin (n + 1) → ℂ) → ℂ) (Θ : (Fin (n + 1) → ℂ) → ℂ) (x : Fin (n + 1) → Fin (n + 1) → ℂ) : ℂ :=
  Φ (fun i => x i.castSucc) * Θ (x (Fin.last n))
theorem normalised_rankinSelberg_equal_rank_godement {c : ℂ} (hc : ∀ (α α' : ℝ) (j : ℤ) (u s : ℂ) (W : Fn (n + 1)) (w : Fn n) (Φ : SchwartzMatrixSpace ℂ n (n + 1))
    (Θ : SchwartzMap (Fin (n + 1) → ℂ) ℂ), |u.re| ≤ α' → 0 ≤ α → α + α' < s.re → WhittakerWithSharpGauge true α W → WhittakerWithSharpGauge false α' w →
    EqualRankRankinSelbergIntegral s W (God false (chC j u) w Φ) Θ = c * AdjacentRankRankinSelbergIntegral s (TwistedMatrixConvolution (fun x => Φ (fun i => x i.castSucc) * Θ (x (Fin.last n))) W (lam (n + 1) j (s + u))) w)
    (hS' : Sm α' μ' (n + 1)) (h0 : 0 ≤ α) {W : Fn (n + 1)} {w : Fn n} (hW : WhittakerWithSharpGauge true α W) (hw : WhittakerWithSharpGauge false α' w) {Φ : SchwartzMatrixSpace ℂ n (n + 1)}
    {Θ : SchwartzMap (Fin (n + 1) → ℂ) ℂ} {V : ℂ → Fn (n + 1) × Fn (n + 1)}
    (hV : ∀ s : ℂ, α < s.re → (V s).2 = iZ l μ (n + 1) (l' n) s • TwistedMatrixConvolution (Tq Φ Θ) W (lam (n + 1) (l' n) s))
    {s : ℂ} (hs : α + α' < s.re) : iL l μ (n + 1) l' μ' (n + 1) s * EqualRankRankinSelbergIntegral s W (God false (chC (l' n) (μ' n)) w Φ) Θ =
      c * (iL l μ (n + 1) l' μ' n s * AdjacentRankRankinSelbergIntegral s (V (s + μ' n)).2 w) := by
  have hu := hS'.2.2 n (by omega)
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  have h0' := hS'.1
  rw [hc α α' (l' n) (μ' n) s W w Φ Θ hu h0 hs hW hw, iL_succ_succ_eq_mul_iZ, hV _ (by simp; linarith), rankinSelberg_succ_smul]
  change _ * _ * (c * AdjacentRankRankinSelbergIntegral s (TwistedMatrixConvolution (Tq Φ Θ) W (lam (n + 1) (l' n) (s + μ' n))) w) = _
  ring
theorem equal_rank_continuation_of_pairContinuation (hI : IwasawaMeasureFormula) (hP : PGF) (hSB : SB) (h1 : GJ1) (h2 : GJ2) (hR : Rec) (hS : Sm α μ (n + 1)) (hS' : Sm α' μ' (n + 1))
    (hA : PairContinuation (α + α') l μ l' μ' n) : GodementInductionStatement (α + α') l μ l' μ' (n + 1) := by
  have hG := gauge_integrable_of_iwasawaMeasureFormula hI
  have h0 := hS.1
  have h0' := hS'.1
  have hSn := small_exponents_of_succ hS'
  have w1 : ∀ v ∈ S true l μ (n + 1), WhittakerWithSharpGauge true α v.2 := fun v hv => (hSB true l μ α (n + 1) hS v hv).2.1
  have w2 : ∀ v ∈ S false l' μ' n, WhittakerWithSharpGauge false α' v.2 := fun v hv => (hSB false l' μ' α' n hSn v hv).2.1
  have w3 : ∀ v ∈ S false l' μ' (n + 1), WhittakerWithSharpGauge false α' v.2 := fun v hv => (hSB false l' μ' α' (n + 1) hS' v hv).2.1
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨c, c0, hc⟩ := (hR n).2
  have exT : ∀ w ∈ S false l' μ' n, ∃ T : Fn (n + 1) × Fn (n + 1) → ℂ → ℂ, ∀ v ∈ S true l μ (n + 1),
      Ct (α + α') (fun s => iL l μ (n + 1) l' μ' n s * AdjacentRankRankinSelbergIntegral s v.2 w.2) (T v) := fun w hw => by
    have := fun v hv => hA1 v hv w hw
    choose! T hT using this
    exact ⟨T, hT⟩
  have pq : ∀ (Φ : (Fin n → Fin (n + 1) → ℂ) → ℂ) (Θ : (Fin (n + 1) → ℂ) → ℂ), PG Φ → PG1 Θ → PG (Tq Φ Θ) := fun Φ Θ a b =>
    (hP.2 n 0).2.2.2.1 Φ Θ a b
  refine ⟨fun W hW w hw Θ hΘ => ?_, fun s₀ => ?_⟩
  · refine ex_span (A := {v | ∃ u ∈ S false l' μ' n, ∃ Φ, PG Φ ∧ v = (GodementSection (chC (l' n) (μ' n)) u.1 Φ, God false (chC (l' n) (μ' n)) u.2 Φ)})
      (e := iL l μ (n + 1) l' μ' (n + 1)) (P := fun s f => EqualRankRankinSelbergIntegral s W.2 f Θ) (linear_rankinSelberg_equal_rank hG h0 h0' (w1 W hW) (polyGaussian_dc hP hΘ) w3) ?_ w hw
    rintro v ⟨u, hu, Φ', hΦ', rfl⟩
    obtain ⟨Φ, rfl⟩ := ((hP.2 n (n + 1)).1 Φ' hΦ').1
    obtain ⟨Θs, rfl⟩ := hP.1 _ Θ hΘ
    obtain ⟨V, hV⟩ := h1 true l μ α (l' n) (n + 1) hS W hW _ (pq _ _ hΦ' hΘ)
    obtain ⟨T, hT⟩ := exT u hu
    obtain ⟨H, hH, -⟩ := exists_continuation_of_hasEntireFiniteExpansion (P := fun s f => AdjacentRankRankinSelbergIntegral s f u.2) (linear_rankinSelberg_succ hG h0 h0' (w2 u hu) w1) hT (hasEntireFiniteExpansion_of_zeta_family hV).1 (μ' n)
    refine ⟨fun s => c * H s, (differentiable_const c).mul hH.1, fun s hs => ?_⟩
    have := normalised_rankinSelberg_equal_rank_godement (l := l) (μ := μ) (l' := l') (μ' := μ') (s := s) (V := V) (Φ := Φ) (Θ := Θs) hc hS' h0 (w1 W hW) (w2 u hu)
      (fun s hs => by rw [(hasEntireFiniteExpansion_of_zeta_family hV).2 s hs]; rfl) hs
    refine Eq.trans ?_ this.symm
    dsimp only
    rw [hH.2 s hs]
  · obtain ⟨W0, hW0, w0, hw0, G0, hG0, hne⟩ := hA2 s₀
    obtain ⟨T, hT⟩ := exT w0 hw0
    have hL := linear_rankinSelberg_succ (S := S true l μ (n + 1)) hG h0 h0' (w2 w0 hw0) w1
    have e0 : T W0 = G0 := eq_of_continuation_of_continuation (hT _ hW0) hG0
    obtain ⟨d, ⟨u, hu, Ψ, V, hΨ, hZ, rfl⟩, hd⟩ := nz (P := fun s f => AdjacentRankRankinSelbergIntegral s f w0.2) hL hT
      (fun d => by rintro ⟨u, hu, Ψ, V, hΨ, hZ, rfl⟩; exact mem_of_hasEntireFiniteExpansion (hasEntireFiniteExpansion_of_zeta_family hZ).1 _)
      (h2 true l μ α (l' n) (n + 1) (s₀ + μ' n) hS) hW0 (by rw [e0]; exact hne)
    obtain ⟨r, Φ, Θ, g1, g2⟩ := (hP.2 n 0).2.2.2.2 Ψ hΨ
    have a1 := fun i => h1 true l μ α (l' n) (n + 1) hS u hu (Tq (Φ i) (Θ i)) (pq _ _ (g1 i).1 (g1 i).2)
    choose Vi hVi using a1
    have dq : ∀ i, IsContinuousRapidlyDecreasing (Tq (Φ i) (Θ i)) := fun i => by
      obtain ⟨Q, eQ⟩ := ((hP.2 (n + 1) (n + 1)).1 _ (pq _ _ (g1 i).1 (g1 i).2)).1
      rw [← eQ]; exact isContinuousRapidlyDecreasing_schwartz Q
    have es : ∀ s' : ℂ, T (V s') s₀ = ∑ i, T (Vi i s') s₀ := fun s' => by
      have f0 : (fun s' => T (V s') s₀) = fun s' => ∑ i, T (Vi i s') s₀ := by
        refine ent_eq (x := α) (differentiable_continuation_of_hasEntireFiniteExpansion (P := fun s f => AdjacentRankRankinSelbergIntegral s f w0.2) hL hT (hasEntireFiniteExpansion_of_zeta_family hZ).1 s₀)
          (Differentiable.fun_sum fun i _ => differentiable_continuation_of_hasEntireFiniteExpansion (P := fun s f => AdjacentRankRankinSelbergIntegral s f w0.2) hL hT (hasEntireFiniteExpansion_of_zeta_family (hVi i)).1 s₀) fun s hs => ?_
        have t1 := T_sum (P := fun s f => AdjacentRankRankinSelbergIntegral s f w0.2) hL hT Finset.univ (fun _ => (1 : ℂ)) (fun i => Vi i s) (fun i => mem_of_hasEntireFiniteExpansion (hasEntireFiniteExpansion_of_zeta_family (hVi i)).1 s) s₀
        simp only [one_smul, one_mul] at t1
        rw [← t1]
        refine congrFun (T_eq (P := fun s f => AdjacentRankRankinSelbergIntegral s f w0.2) hT (mem_of_hasEntireFiniteExpansion (hasEntireFiniteExpansion_of_zeta_family hZ).1 s)
          (Submodule.sum_mem _ fun i _ => mem_of_hasEntireFiniteExpansion (hasEntireFiniteExpansion_of_zeta_family (hVi i)).1 s) ?_) s₀
        have e1 : Ψ = fun x => ∑ i, Tq (Φ i) (Θ i) x := funext fun x => g2 x
        rw [(hasEntireFiniteExpansion_of_zeta_family hZ).2 s hs, Prod.snd_sum]
        simp only [(hasEntireFiniteExpansion_of_zeta_family (hVi _)).2 s hs, Prod.smul_snd]
        rw [e1, wp_sum hG h0 (w1 u hu) hs (lam_Lm _ _ _) _ dq, Finset.smul_sum]
      exact congrFun f0 s'
    obtain ⟨i, hi⟩ : ∃ i, T (Vi i (s₀ + μ' n)) s₀ ≠ 0 := by
      by_contra hc'
      push Not at hc'
      exact hd (by rw [es]; exact Finset.sum_eq_zero fun i _ => hc' i)
    obtain ⟨Φs, eΦ⟩ := ((hP.2 n (n + 1)).1 (Φ i) (g1 i).1).1
    obtain ⟨Θs, eΘ⟩ := hP.1 _ (Θ i) (g1 i).2
    obtain ⟨H, hH, eH⟩ := exists_continuation_of_hasEntireFiniteExpansion (P := fun s f => AdjacentRankRankinSelbergIntegral s f w0.2) hL hT (hasEntireFiniteExpansion_of_zeta_family (hVi i)).1 (μ' n)
    refine ⟨u, hu, _, Submodule.subset_span ⟨w0, hw0, Φ i, (g1 i).1, rfl⟩, Θ i, fun s => c * H s, (g1 i).2,
      ⟨(differentiable_const c).mul hH.1, fun s hs => ?_⟩, mul_ne_zero c0 (by rw [eH]; exact hi)⟩
    have := normalised_rankinSelberg_equal_rank_godement (l := l) (μ := μ) (l' := l') (μ' := μ') (s := s) (V := Vi i) (Φ := Φs) (Θ := Θs) hc hS' h0 (w1 u hu) (w2 w0 hw0)
      (fun s hs => by rw [(hasEntireFiniteExpansion_of_zeta_family (hVi i)).2 s hs, eΦ, eΘ]; rfl) hs
    rw [eΦ, eΘ] at this
    refine Eq.trans ?_ this.symm
    dsimp only
    rw [hH.2 s hs]
theorem allB (hI : IwasawaMeasureFormula) (hP : PGF) (hSB : SB) (h1 : GJ1) (h2 : GJ2) (hR : Rec) (n : ℕ) (hS : Sm α μ n) (hS' : Sm α' μ' n) :
    GodementInductionStatement (α + α') l μ l' μ' n := by
  induction n with
  | zero => exact base _ l l' μ μ'
  | succ n ih => exact equal_rank_continuation_of_pairContinuation hI hP hSB h1 h2 hR hS hS' (pairContinuation_of_equal_rank hI hP hSB h1 h2 hR hS (small_exponents_of_succ hS') (ih (small_exponents_of_succ hS) (small_exponents_of_succ hS')))
end CyclicBaseChange.I.ArchimedeanLocalIntegrals
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I
open CyclicBaseChange.I.ArchimedeanLocalIntegrals
theorem recT (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) : Rec := fun n =>
  ⟨fun α α' j u s W w Φ r Ψ Θ hu h0 hs hW hw hΦ => rankinSelberg_succ_godement_eq_sum hI hu h0 hs hW hw hΦ, rankinSelberg_equal_rank_godement_eq hI n⟩
theorem loc (hP : PGF) (hSB : SB) (h1 : GJ1) (h2 : GJ2) (hR : Rec) (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) : Loc := fun n l μ α l' μ' α' hS hS' =>
  ⟨pairContinuation_of_equal_rank hI hP hSB h1 h2 hR hS (small_exponents_of_succ hS') (allB hI hP hSB h1 h2 hR n (small_exponents_of_succ hS) (small_exponents_of_succ hS')),
    allB hI hP hSB h1 h2 hR n (small_exponents_of_succ hS) (small_exponents_of_succ hS')⟩
end CyclicBaseChange.I
end
end
section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.GaussianPairInduction
open AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GodementSections.G4 ArchimedeanWhittakerTheory.GodementSections.G1
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
theorem exists_norm_hy_le_mul_wt {Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ} {N : ℕ} {c0 : ℝ} (c00 : 0 ≤ c0)
    (hc0 : ∀ M : Matrix (Fin n) (Fin (n + 1)) 𝕜, ‖Φ M‖ ≤ c0 * wt N M) (g : G 𝕜 (n + 1)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ h : G 𝕜 n, ‖Φ (hy h 0 g)‖ ≤ c * wt N h.val := by
  set R := pn (g⁻¹).val with hR
  have R0 : 0 ≤ R := pn_nonneg₂ _
  refine ⟨c0 * (1 + (n + 1 : ℕ) * R) ^ N, by positivity, fun h => ?_⟩
  have h1 : pn h.val ≤ ((n + 1 : ℕ) * R) * pn (P0 h 0 * g.val) := by
    have e0 : pn h.val ≤ pn (P0 h 0) := pn_le_of_entry_le (pn_nonneg₂ _) fun a b => by
      rw [← P0_c h 0 a b]; exact norm_entry_le_supNorm _ _ _
    have e1 : P0 h 0 = (P0 h 0 * g.val) * (g⁻¹).val := by
      rw [Matrix.mul_assoc, ← Units.val_mul]; simp
    refine e0.trans ?_
    conv_lhs => rw [e1]
    refine (pn_mul_le₂ _ _).trans ?_
    have p0 := pn_nonneg₂ (P0 h 0 * g.val)
    calc _ ≤ ((n + 1 : ℕ) : ℝ) * pn (P0 h 0 * g.val) * R := by gcongr
      _ = _ := by ring
  have h2 := wt_of N (by positivity) h1
  calc ‖Φ (hy h 0 g)‖ ≤ c0 * wt N (P0 h 0 * g.val) := hc0 _
    _ ≤ c0 * ((1 + (n + 1 : ℕ) * R) ^ N * wt N h.val) := by gcongr
    _ = _ := by ring
theorem integrable_godementSection_integrand (hI : IwasawaMeasureFormula) (C : CF 𝕜) (i : C.I) (u : ℂ) {χv : Fin n → 𝕜 → ℂ} {f : G 𝕜 n → ℂ} {μ : Fin n → ℝ} (hf : IsLowerBorelSection χv f)
    (hχ : ∀ a x, x ≠ 0 → ‖χv a x‖ = ‖x‖ ^ ((dk 𝕜 : ℝ) * μ a)) (hσ : ∀ a, μ a - 1 < u.re)
    {Φ : (Fin n → Fin (n + 1) → 𝕜) → ℂ} (hΦ : Continuous Φ)
    (hd : ∀ N : ℕ, ∃ c : ℝ, 0 ≤ c ∧ ∀ M : Matrix (Fin n) (Fin (n + 1)) 𝕜, ‖Φ M‖ ≤ c * wt N M) (g : G 𝕜 (n + 1)) :
    Integrable (GodementSectionIntegrand (C.ch i u) f Φ g) (μG 𝕜 n) := by
  obtain ⟨N, hN⟩ := lintegral_matrixWeight_mul_comp_inv_ne_top (𝕜 := 𝕜) hI hσ
  obtain ⟨Cf, hCf⟩ := K_bd hf.1
  have fin := hN _ (hf.1.norm.measurable.ennreal_ofReal) (low_norm_of_lsec hf hχ) _ ENNReal.ofReal_ne_top hCf
  obtain ⟨c0, c00, hc0⟩ := hd N
  obtain ⟨c, c0', hc⟩ := exists_norm_hy_le_mul_wt c00 hc0 g
  have cw : Continuous fun h : G 𝕜 n => wt N h.val := (wt_cont N).comp Units.continuous_val
  have cfi : Continuous fun h : G 𝕜 n => ‖f h⁻¹‖ := (hf.1.comp continuous_inv).norm
  have cd : Continuous fun h : G 𝕜 n => ‖dt h‖ ^ ((dk 𝕜 : ℝ) * (u.re + ((n : ℝ) + 1) / 2)) :=
    (continuous_norm.comp continuous_det_val).rpow_const fun x => .inl (norm_ne_zero_iff.2 (determinant_ne_zero x))
  have ib : Integrable (fun h : G 𝕜 n => c * (wt N h.val * ‖f h⁻¹‖ * ‖dt h‖ ^ ((dk 𝕜 : ℝ) * (u.re + ((n : ℝ) + 1) / 2)))) (μG 𝕜 n) := by
    refine ⟨(continuous_const.mul ((cw.mul cfi).mul cd)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun h => by have := wt_nn N h.val; positivity), lt_top_iff_ne_top]
    refine fin_of_le (C := ENNReal.ofReal c) ENNReal.ofReal_ne_top (fun h => ?_) fin
    rw [ENNReal.ofReal_mul c0', ENNReal.ofReal_mul (by have := wt_nn N h.val; positivity), ENNReal.ofReal_mul (wt_nn _ _)]
  have cI : Continuous (GodementSectionIntegrand (C.ch i u) f Φ g) := by
    refine ((hΦ.comp (continuous_blockRow_mul.comp (Continuous.prodMk continuous_const continuous_id))).mul (hf.1.comp continuous_inv)).mul
      ((continuous_character_comp_dt (C.qc i u)).mul (continuous_absPow_det _))
  refine ib.mono' cI.aestronglyMeasurable (ae_of_all _ fun h => ?_)
  rw [GodementSectionIntegrand, norm_mul, norm_mul, X_norm]
  calc _ ≤ (c * wt N h.val) * ‖f h⁻¹‖ * ‖dt h‖ ^ ((dk 𝕜 : ℝ) * (u.re + ((n : ℝ) + 1) / 2)) := by
        gcongr; exact hc h
    _ = _ := by ring
def ga (a : ℝ) (x : Fin n → Fin m → 𝕜) : ℂ := (Real.exp (-(a * ∑ i, ∑ j, ‖x i j‖ ^ 2)) : ℝ)
theorem continuous_matrixGaussian (a : ℝ) : Continuous (ga a : (Fin n → Fin m → 𝕜) → ℂ) := by
  unfold ga
  refine Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul ?_)))
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact ((continuous_apply j).comp (continuous_apply i)).norm.pow 2
theorem pn_sq_le_sum_norm_sq (M : Matrix (Fin n) (Fin m) 𝕜) : pn M ^ 2 ≤ ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  have S0 : 0 ≤ ∑ i, ∑ j, ‖M i j‖ ^ 2 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  have h : pn M ≤ Real.sqrt (∑ i, ∑ j, ‖M i j‖ ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    refine Real.le_sqrt_of_sq_le ?_
    calc ‖M i j‖ ^ 2 ≤ ∑ j, ‖M i j‖ ^ 2 := Finset.single_le_sum (f := fun j => ‖M i j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ j)
      _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖ ^ 2) (fun i _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ i)
  calc pn M ^ 2 ≤ Real.sqrt (∑ i, ∑ j, ‖M i j‖ ^ 2) ^ 2 := by have := pn_nonneg₂ M; gcongr
    _ = _ := Real.sq_sqrt S0
theorem exp_dec {a : ℝ} (ha : 0 < a) (N : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℝ, 0 ≤ t → Real.exp (-(a * t ^ 2)) ≤ c * ((1 + t) ^ N)⁻¹ := by
  refine ⟨2 ^ N * (N.factorial / a ^ N) * Real.exp a, by positivity, fun t t0 => ?_⟩
  have h1 : (1 + t) ^ N ≤ ((1 + t) ^ 2) ^ N := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : (1 + t) ^ 2 ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (1 - t)]
  have h3 : (a * (1 + t ^ 2)) ^ N / N.factorial ≤ Real.exp (a * (1 + t ^ 2)) := Real.pow_div_factorial_le_exp _ (by positivity) N
  have h4 : (1 + t ^ 2) ^ N ≤ (N.factorial / a ^ N) * Real.exp (a * (1 + t ^ 2)) := by
    rw [div_le_iff₀ (by positivity), mul_pow] at h3
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have h5 : (1 + t) ^ N ≤ 2 ^ N * ((N.factorial / a ^ N) * Real.exp (a * (1 + t ^ 2))) := by
    calc _ ≤ ((1 + t) ^ 2) ^ N := h1
      _ ≤ (2 * (1 + t ^ 2)) ^ N := by gcongr
      _ = 2 ^ N * (1 + t ^ 2) ^ N := mul_pow _ _ _
      _ ≤ _ := by gcongr
  have e : Real.exp (a * (1 + t ^ 2)) = Real.exp a * Real.exp (a * t ^ 2) := by rw [← Real.exp_add]; ring_nf
  rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  rw [e] at h5
  calc _ ≤ _ := h5
    _ = _ := by ring
theorem matrixGaussian_decay {a : ℝ} (ha : 0 < a) (N : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ M : Matrix (Fin n) (Fin m) 𝕜, ‖ga a (fun i j => M i j)‖ ≤ c * wt N M := by
  obtain ⟨c, c0, hc⟩ := exp_dec ha N
  refine ⟨c, c0, fun M => ?_⟩
  rw [ga, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, wt]
  refine le_trans ?_ (hc _ (pn_nonneg₂ M))
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  exact mul_le_mul_of_nonneg_left (pn_sq_le_sum_norm_sq M) ha.le
end CyclicBaseChange.I.GaussianPairInduction
namespace CyclicBaseChange.I
open AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GodementSections.G4 GaussianPairInduction
theorem re_sub_one_lt_of_small_exponents {α : ℝ} {μ : ℕ → ℂ} {n : ℕ} (h : Sm α μ (n + 1)) (a : Fin n) : (μ a).re - 1 < (μ n).re := by
  obtain ⟨h0, h1, h2⟩ := h
  have ha := abs_le.1 (h2 a (by omega))
  have hn := abs_le.1 (h2 n (by omega))
  linarith [ha.2, hn.1]
theorem GaussianPairInduction.gS0 (hI : IwasawaMeasureFormula) : GS := by
  intro n l μ α f Φ hS hf
  have hχ : ∀ (a : Fin n) x, x ≠ 0 → ‖chs l μ n a x‖ = ‖x‖ ^ ((dk ℂ : ℝ) * (μ a).re) := fun a x hx => norm_characterFamily_eq_rpow GindikinKarpelevichCone.cfC (l a) (μ a) hx
  refine ⟨⟨godementSection_cont hI GindikinKarpelevichCone.cfC (l n) (μ n) hf hχ (re_sub_one_lt_of_small_exponents hS) Φ, fun b g hb => ?_⟩, fun g a ha => ?_⟩
  · exact godementSection_mul (χw := chs l μ (n + 1)) (GindikinKarpelevichCone.cfC.qc _ _) (fun x hx => qc_ne (GindikinKarpelevichCone.cfC.qc (l n) (μ n)) hx) (fun a => rfl) rfl Φ hf hb g
  · exact integrable_godementSection_integrand hI GindikinKarpelevichCone.cfC (l n) (μ n) hf hχ (re_sub_one_lt_of_small_exponents hS) (continuous_matrixGaussian a) (fun N => matrixGaussian_decay ha N) g
end CyclicBaseChange.I
end
end
section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Classical ENNReal NNReal ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.GaussianPairInduction
open AutomorphicRepresentationsGL SymplecticTransfer LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GodementSections.G4 ArchimedeanWhittakerTheory.GodementSections.G1 MvPolynomial
variable {n m : ℕ}
theorem ev_mul {ι : Type} (p q : MvPolynomial (ι × Bool) ℂ) (x : ι → ℂ) : ev (p * q) x = ev p x * ev q x := by simp [ev]
theorem ev_add {ι : Type} (p q : MvPolynomial (ι × Bool) ℂ) (x : ι → ℂ) : ev (p + q) x = ev p x + ev q x := by simp [ev]
theorem ev_C {ι : Type} (c : ℂ) (x : ι → ℂ) : ev (C c : MvPolynomial (ι × Bool) ℂ) x = c := by simp [ev]
theorem ev_pow {ι : Type} (p : MvPolynomial (ι × Bool) ℂ) (r : ℕ) (x : ι → ℂ) : ev (p ^ r) x = ev p x ^ r := by simp [ev]
theorem ev_sum {ι κ : Type} (s : Finset κ) (p : κ → MvPolynomial (ι × Bool) ℂ) (x : ι → ℂ) : ev (∑ i ∈ s, p i) x = ∑ i ∈ s, ev (p i) x := by simp [ev]
theorem ev_X {ι : Type} (v : ι) (β : Bool) (x : ι → ℂ) : ev (X (v, β) : MvPolynomial (ι × Bool) ℂ) x = if β then conj (x v) else x v := by simp [ev]
theorem mul_ent (β : Bool) (x : Matrix (Fin n) (Fin m) ℂ) (k : Matrix (Fin m) (Fin m) ℂ) (r c) :
    (if β then conj ((x * k) r c) else (x * k) r c) = ∑ e, (if β then conj (x r e) else x r e) * (if β then conj (k e c) else k e c) := by
  cases β <;> simp [Matrix.mul_apply, _root_.map_sum]
theorem ex_mul (p : MvPolynomial ((Fin n × Fin m) × Bool) ℂ) : ∃ (ι : Type) (_ : Fintype ι) (q : ι → MvPolynomial ((Fin n × Fin m) × Bool) ℂ)
    (t : ι → MvPolynomial ((Fin m × Fin m) × Bool) ℂ), ∀ (x : Matrix (Fin n) (Fin m) ℂ) (k : Matrix (Fin m) (Fin m) ℂ),
      ev p (fun a => (x * k) a.1 a.2) = ∑ i, ev (q i) (fun a => x a.1 a.2) * ev (t i) (fun a => k a.1 a.2) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨Unit, inferInstance, fun _ => C a, fun _ => 1, fun x k => by simp [ev]⟩
  | add p q hp hq =>
    obtain ⟨ι, _, a, b, h⟩ := hp
    obtain ⟨ι', _, a', b', h'⟩ := hq
    refine ⟨ι ⊕ ι', inferInstance, Sum.elim a a', Sum.elim b b', fun x k => ?_⟩
    rw [Fintype.sum_sum_type, ev_add, h, h']
    simp only [Sum.elim_inl, Sum.elim_inr]
  | mul_X p v hp =>
    obtain ⟨ι, _, a, b, h⟩ := hp
    obtain ⟨⟨r, c⟩, β⟩ := v
    refine ⟨ι × Fin m, inferInstance, fun z => a z.1 * X ((r, z.2), β), fun z => b z.1 * X ((z.2, c), β), fun x k => ?_⟩
    rw [Fintype.sum_prod_type, ev_mul, ev_X, h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ev_mul, ev_X]
    rw [mul_ent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
theorem det_poly (β : Bool) : ∃ D : MvPolynomial ((Fin n × Fin n) × Bool) ℂ, ∀ M : Matrix (Fin n) (Fin n) ℂ,
    ev D (fun a => M a.1 a.2) = if β then conj M.det else M.det := by
  refine ⟨Matrix.det (of fun i j => X ((i, j), β)), fun M => ?_⟩
  simp only [ev]
  rw [RingHom.map_det]
  cases β
  · simp only [Bool.false_eq_true, if_false]
    congr 1
    ext i j
    simp
  · simp only [if_true]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp
theorem exists_polynomial_complexCharacter_det (j : ℤ) (s : ℂ) : ∃ c : MvPolynomial ((Fin n × Fin n) × Bool) ℂ, ∀ k ∈ MaximalCompactGL ℂ n,
    chC j s (dt k) = ev c (fun a => k.val a.1 a.2) := by
  have base : ∀ k ∈ MaximalCompactGL ℂ n, chC j s (dt k) = dt k ^ j := fun k hk => by
    have d : ‖dt k‖ = 1 := K_det hk
    simp [chC, d]
  obtain ⟨r, rfl | rfl⟩ := j.eq_nat_or_neg
  · obtain ⟨D, hD⟩ := det_poly (n := n) false
    refine ⟨D ^ r, fun k hk => ?_⟩
    rw [base k hk, ev_pow, hD]
    simp [dt]
  · obtain ⟨D, hD⟩ := det_poly (n := n) true
    refine ⟨D ^ r, fun k hk => ?_⟩
    have d : ‖dt k‖ = 1 := K_det hk
    rw [base k hk, ev_pow, hD, _root_.zpow_neg, zpow_natCast, ← inv_pow, Complex.inv_eq_conj d]
    simp [dt]
theorem ab_K {k : G ℂ n} (hk : k ∈ MaximalCompactGL ℂ n) (s : ℂ) : ab (dt k) s = 1 := by
  have d : ‖dt k‖ = 1 := K_det hk
  simp [ab, d]
theorem row_sq (M : Matrix (Fin n) (Fin m) ℂ) (i) : ((∑ j, ‖M i j‖ ^ 2 : ℝ) : ℂ) = (M * Mᴴ) i i := by
  simp [Matrix.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
theorem gauss_K (x : Matrix (Fin n) (Fin m) ℂ) {k : G ℂ m} (hk : k ∈ MaximalCompactGL ℂ m) :
    ∑ a : Fin n × Fin m, ‖(x * k.val) a.1 a.2‖ ^ 2 = ∑ a : Fin n × Fin m, ‖x a.1 a.2‖ ^ 2 := by
  have h1 : k.val * k.valᴴ = 1 := by
    have e : (k⁻¹).val = k.valᴴ := Units.inv_eq_of_mul_eq_one_left (Loc.mem_unitaryMaximalCompact.1 hk)
    rw [← e, ← Units.val_mul]; simp
  have h2 : (x * k.val) * (x * k.val)ᴴ = x * xᴴ := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc k.val, h1, Matrix.one_mul]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := row_sq (x * k.val) i
  rw [h2, ← row_sq] at this
  exact_mod_cast this
open Real in
theorem exists_pk_godementSection (hI : IwasawaMeasureFormula) (hP : PGF) {l : ℕ → ℤ} {μ : ℕ → ℂ} {α : ℝ} {f : Fn n} {Φ : (Fin n → Fin (n + 1) → ℂ) → ℂ}
    (hS : Sm α μ (n + 1)) (hf : IsLowerBorelSection (chs l μ n) f) (hΦ : PG Φ) : ∃ d, PK d (GodementSection (chC (l n) (μ n)) f Φ) := by
  obtain ⟨Θ, ⟨p, hp⟩, hΘ⟩ := hΦ
  obtain ⟨ι, _, q, t, hqt⟩ := ex_mul p
  obtain ⟨c, hc⟩ := exists_polynomial_complexCharacter_det (n := n + 1) (l n) (μ n)
  have hχ : ∀ (a : Fin n) x, x ≠ 0 → ‖chs l μ n a x‖ = ‖x‖ ^ ((dk ℂ : ℝ) * (μ a).re) := fun a x hx => norm_characterFamily_eq_rpow GindikinKarpelevichCone.cfC (l a) (μ a) hx
  let Q : ι → (Fin n → Fin (n + 1) → ℂ) → ℂ := fun i x => ev (q i) (fun a => x a.1 a.2) *
    ((Real.exp (-(2 * Real.pi * ∑ a : Fin n × Fin (n + 1), ‖x a.1 a.2‖ ^ 2)) : ℝ) : ℂ)
  have hQ : ∀ i, PG (Q i) := fun i => ⟨fun y => ev (q i) y * ((Real.exp (-(2 * Real.pi * ∑ a, ‖y a‖ ^ 2)) : ℝ) : ℂ),
    ⟨q i, fun _ => rfl⟩, fun x => rfl⟩
  have hint : ∀ i, Integrable (GodementSectionIntegrand (chC (l n) (μ n)) f (Q i) 1) (μG ℂ n) := fun i => by
    obtain ⟨T, hT⟩ := ((hP.2 n (n + 1)).1 _ (hQ i)).1
    rw [← hT]
    exact integrable_godementSection_integrand hI GindikinKarpelevichCone.cfC (l n) (μ n) hf hχ (CyclicBaseChange.I.re_sub_one_lt_of_small_exponents hS) T.continuous (fun N => schwartz_dec T N) 1
  let J : ι → ℂ := fun i => ∫ h, GodementSectionIntegrand (chC (l n) (μ n)) f (Q i) 1 h ∂μG ℂ n
  refine ⟨(c * ∑ i, C (J i) * t i).totalDegree, c * ∑ i, C (J i) * t i, le_rfl, fun k hk => ?_⟩
  have key : ∀ h : G ℂ n, GodementSectionIntegrand (chC (l n) (μ n)) f Φ k h =
      ∑ i, ev (t i) (fun a => k.val a.1 a.2) * GodementSectionIntegrand (chC (l n) (μ n)) f (Q i) 1 h := fun h => by
    have e1 : hy h 0 k = P0 h 0 * k.val := rfl
    have e2 : hy h 0 (1 : G ℂ (n + 1)) = P0 h 0 := by
      show P0 h 0 * (1 : G ℂ (n + 1)).val = _
      simp
    have e3 : Φ (hy h 0 k) = (ev p fun a => (P0 h 0 * k.val) a.1 a.2) *
        ((Real.exp (-(2 * Real.pi * ∑ a : Fin n × Fin (n + 1), ‖(P0 h 0 * k.val) a.1 a.2‖ ^ 2)) : ℝ) : ℂ) := (hΘ _).trans (hp _)
    rw [hqt, gauss_K _ hk] at e3
    simp only [GodementSectionIntegrand]
    rw [e3, e2, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Q]
    ring
  show GodementSection (chC (l n) (μ n)) f Φ k = _
  rw [godementSection_eq]
  simp only [key]
  rw [integral_finsetSum _ (fun i _ => (hint i).const_mul _), pf, hc k hk, ab_K hk, mul_one, ev_mul, ev_sum]
  simp only [integral_const_mul, ev_mul, ev_C]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _
end CyclicBaseChange.I.GaussianPairInduction
end
end
