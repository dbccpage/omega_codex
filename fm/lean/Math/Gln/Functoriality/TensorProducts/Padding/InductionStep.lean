import Gln.Functoriality.TensorProducts.Padding.KernelBound
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FontaineMazurTheory.Z.PaddedIntegralBounds
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GaugeTorusIntegral
open SymplecticTransfer (rt UniT)
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
open CyclicBaseChange.I.PaddingHeightsGauge (lintegral_swap_three sw3 int_of)
variable {χ : 𝕜 → ℂ} {r : ℝ}
def φ (z : G 𝕜 n × (NP n → 𝕜)) : G 𝕜 n := uN z.2 * z.1
theorem φ_cont : Continuous (φ : G 𝕜 n × (NP n → 𝕜) → G 𝕜 n) := (continuous_unipotentOfCoordinates₂.comp continuous_snd).mul continuous_fst
theorem iw2 (hI : IwasawaMeasureFormula) (n : ℕ) : ∃ c : ℝ≥0, ((νS 𝕜 n).prod volume).map (φ (𝕜 := 𝕜)) = c • μG 𝕜 n := by
  obtain ⟨sf, ⟨c, c0, c1, h⟩, -⟩ := hI 𝕜 n
  refine ⟨(c⁻¹).toNNReal, ?_⟩
  ext s hs
  have m := measurable_one.indicator (β := ℝ≥0∞) hs
  rw [Measure.smul_apply, ← lintegral_indicator_one hs, ← lintegral_indicator_one hs, h _ m, lintegral_map m φ_cont.measurable,
    lintegral_prod (fun z => s.indicator 1 (φ z)) (m.comp φ_cont.measurable).aemeasurable, ENNReal.smul_def,
    ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 c0), smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel c0 c1, one_mul]
  rfl
theorem continuous_character_det₂ (h : IsQuasiCharacterOfExponent χ r) : Continuous fun x : G 𝕜 n => χ (dt x) :=
  h.cont.comp_continuous (Continuous.matrix_det Units.continuous_val) fun x => SchwartzFiniteDifferences.glDet_ne_zero₃ x
theorem norm_abs_pow_det (t : G 𝕜 n) (s : ℂ) : ‖ab (dt t) s‖ = nd t ^ (2 * s.re) := by rw [ab_norm (SchwartzFiniteDifferences.glDet_ne_zero₃ t), dn]
theorem norm_character_det (h : IsQuasiCharacterOfExponent χ r) (t : G 𝕜 n) : ‖χ (dt t)‖ = nd t ^ (2 * r) := by rw [h.nm _ (SchwartzFiniteDifferences.glDet_ne_zero₃ t), dn]
theorem ab_0 (x : 𝕜) : ab x 0 = 1 := by simp [ab]
theorem ab_inv (t : G 𝕜 n) (s : ℂ) : ab (dt t⁻¹) s = ab (dt t) (-s) := by
  have a : ab (dt t⁻¹) s * ab (dt t) s = 1 := by rw [← SchwartzFiniteDifferences.ab_mul, ← SchwartzFiniteDifferences.determinant_mul_eq_mul, inv_mul_cancel]; simp [dt, SchwartzFiniteDifferences.ab_one]
  have b : ab (dt t) s * ab (dt t) (-s) = 1 := by rw [← SchwartzFiniteDifferences.ab_add (SchwartzFiniteDifferences.glDet_ne_zero₃ t), add_neg_cancel, ab_0]
  rw [← mul_one (ab (dt t⁻¹) s), ← b, ← mul_assoc, a, one_mul]
def kx (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (χ : 𝕜 → ℂ) (x : G 𝕜 (n + 1)) : ℂ := Φ (hy 1 0 x) * (χ (dt x) * ab (dt x) (n / 2))
theorem continuous_paddingKernel (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (h : IsQuasiCharacterOfExponent χ r) : Continuous (kx Φ χ) :=
  (Φ.continuous.comp (continuous_augmentedRows_uncurry.comp (f := fun x => ((1 : G 𝕜 n), 0, x)) (by fun_prop))).mul ((continuous_character_det₂ h).mul (ab_cont _))
theorem norm_paddingKernel (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (h : IsQuasiCharacterOfExponent χ r) (x) : ‖kx Φ χ x‖ = ‖Φ (hy 1 0 x)‖ * nd x ^ (2 * (r + n / 2)) := by
  rw [kx, norm_mul, norm_mul, norm_character_det h, norm_abs_pow_det, ← Real.rpow_add (normDet_pos₂ x)]
  congr 2; simp; ring
theorem norm_absDet_pow_neg_half (t : G 𝕜 n) : ‖ab (dt t) (-1 / 2)‖ = (nd t)⁻¹ := by
  rw [norm_abs_pow_det, ← Real.rpow_neg_one]; congr 1; norm_num
def PaddingKernel (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (χ : 𝕜 → ℂ) (P : G 𝕜 n → ℂ) (t : G 𝕜 n) (g : G 𝕜 (n + 1)) : ℂ :=
  Φ (hy t⁻¹ 0 g) * (χ (dt g) * ab (dt g) (n / 2)) * (P t * (χ (dt t⁻¹) * ab (dt t⁻¹) ((n + 1) / 2)))
theorem Rk_cont (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (h : IsQuasiCharacterOfExponent χ r) {P : G 𝕜 n → ℂ} (hP : Continuous P) :
    Continuous fun z : G 𝕜 (n + 1) × G 𝕜 n => PaddingKernel Φ χ P z.2 z.1 :=
  ((Φ.continuous.comp (continuous_augmentedRows_uncurry.comp (f := fun z : G 𝕜 (n + 1) × G 𝕜 n => (z.2⁻¹, 0, z.1)) (by fun_prop))).mul
    (((continuous_character_det₂ h).mul (ab_cont _)).comp continuous_fst)).mul ((hP.comp continuous_snd).mul
    (((continuous_character_det₂ h).mul (ab_cont _)).comp continuous_snd.inv))
theorem Rk_em (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (hq : IsQuasiCharacter₂ χ) (P : G 𝕜 n → ℂ) (t x) : PaddingKernel Φ χ P t (em t * x) = kx Φ χ x * (P t * ab (dt t) (-1 / 2)) := by
  have : ab (dt t) (n / 2) * ab (dt t) (-((n + 1) / 2)) = ab (dt t) (-1 / 2) := by
    simp only [← SchwartzFiniteDifferences.ab_add (SchwartzFiniteDifferences.glDet_ne_zero₃ t)]; congr 1; ring
  have e : χ (dt t) * χ (dt t⁻¹) = 1 := by
    rw [← hq.mul _ _ (SchwartzFiniteDifferences.glDet_ne_zero₃ _) (SchwartzFiniteDifferences.glDet_ne_zero₃ _), ← SchwartzFiniteDifferences.determinant_mul_eq_mul, mul_inv_cancel]; simpa [dt] using hq.one
  rw [PaddingKernel, kx, hy_inv_embed_mul, SchwartzFiniteDifferences.determinant_mul_eq_mul, det_embed_succ, ab_inv, SchwartzFiniteDifferences.ab_mul, hq.mul _ _ (SchwartzFiniteDifferences.glDet_ne_zero₃ _) (SchwartzFiniteDifferences.glDet_ne_zero₃ _), ← this]
  linear_combination (Φ (hy 1 0 x) * χ (dt x) * ab (dt t) (n / 2) * ab (dt x) (n / 2) * P t * ab (dt t) (-((n + 1) / 2))) * e
def KernelTransform (c : ℝ≥0) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (χ : 𝕜 → ℂ) (V : G 𝕜 (n + 1) → ℂ) (t : G 𝕜 n) : ℂ :=
  c * ab (dt t) (-1 / 2) * ∫ x, kx Φ χ x * V (em t * x) ∂μG 𝕜 (n + 1)
theorem enorm_le_of_norm_le_gauge {V : G 𝕜 n → ℂ} {p q C : ℝ} (h : ∀ g, ‖V g‖ ≤ C * gb p q g) (g) : ‖V g‖ₑ ≤ ENNReal.ofReal |C| * ENNReal.ofReal (gb p q g) := by
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((h g).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (gauge_pos₂ _ _ _).le))
theorem kl0 (hI : IwasawaMeasureFormula) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) {p q q' : ℝ} (hχ : IsQuasiCharacterOfExponent χ r) (h1 : 0 ≤ p + q') (h2 : q' < r) (h3 : r < q) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : G 𝕜 n,
    (∫⁻ x, ‖kx Φ χ x‖ₑ * ENNReal.ofReal (gb p q (em t * x)) ∂μG 𝕜 (n + 1)) * ‖ab (dt t) (-1 / 2)‖ₑ ≤
      ENNReal.ofReal C * ENNReal.ofReal (gb p q' t) := by
  obtain ⟨C, C0, hC⟩ := kl hI Φ (η := 0) (q := q) (ν := r) le_rfl h1 (by simpa) (by simpa)
  refine ⟨C, C0, fun t => ?_⟩
  have e : ∀ x, ‖kx Φ χ x‖ₑ * ENNReal.ofReal (gb p q (em t * x)) = ENNReal.ofReal (Kx Φ p q r 0 t x) := fun x => by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), norm_paddingKernel Φ hχ, Kx, Real.rpow_zero, mul_one]
  have := gauge_pos₂ p q' t; have := normDet_pos₂ t
  simp only [e]
  refine (mul_le_mul_left (hC t) _).trans (le_of_eq ?_)
  rw [← ofReal_norm, norm_absDet_pow_neg_half, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul C0]
  congr 1; field_simp
theorem one (hI : IwasawaMeasureFormula) (n : ℕ) : ∃ c : ℝ≥0, ∀ (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (χ : 𝕜 → ℂ) (r : ℝ) (P : G 𝕜 n → ℂ) (α p q q' : ℝ), IsQuasiCharacterOfExponent χ r → IsQuasiCharacter₂ χ →
    WhittakerWithSharpGauge false α P → 0 ≤ p + q' → q' < r → r < q → ∫⁻ t, ENNReal.ofReal (gb p q' t) * ‖P t‖ₑ ∂νS 𝕜 n < ∞ →
    ∫⁻ g, ENNReal.ofReal (gb p q g) * ‖God false χ P Φ g‖ₑ ∂νS 𝕜 (n + 1) < ∞ ∧
    ∀ V : G 𝕜 (n + 1) → ℂ, Measurable V → GodementSections.IsUnipotentEquivariant true V → (∃ C, ∀ g, ‖V g‖ ≤ C * gb p q g) →
      ∫ g, V g * God false χ P Φ g ∂νS 𝕜 (n + 1) = ∫ t, KernelTransform c Φ χ V t * P t ∂νS 𝕜 n := by
  obtain ⟨c, -, hc⟩ := godement_integral_unfolding hI 𝕜 n
  obtain ⟨d, hd⟩ := iw2 (𝕜 := 𝕜) hI (n + 1)
  have sf := (hI 𝕜 n).1
  have sf' := (hI 𝕜 (n + 1)).1
  have : (μG 𝕜 (n + 1)).IsMulLeftInvariant := SchwartzFiniteDifferences.μG_left
  refine ⟨c * d, fun Φ χ r P α p q q' hχ hq hP h1 h2 h3 hi => ?_⟩
  obtain ⟨C, C0, hC⟩ := kl0 hI Φ hχ h1 h2 h3
  have GG : ∀ g, God false χ P Φ g = c * ∫ t, ∫ Y : NP (n + 1) → 𝕜,
      PaddingKernel Φ χ P t (φ (g, Y)) * ps true (SymplecticTransfer.supA (uN Y).val) ∂volume ∂νS 𝕜 n := fun g => by
    rw [(hc false _ _ α P Φ g hχ hP).2, mul_left_comm, ← integral_const_mul]
    congr 2; funext t
    simp only [K, ← integral_mul_const, ← integral_const_mul]
    congr 1; funext Y
    simp only [PaddingKernel, φ, ArchimedeanWhittakerTheory.GodementGaugeCalculus.dt_mul_left_of_uniT (uniT_uN Y), Bool.not_false]; ring
  have Rm := (Rk_cont Φ hχ hP.cont).measurable
  set M : (G 𝕜 (n + 1) × (NP (n + 1) → 𝕜)) × G 𝕜 n → ℝ≥0∞ := fun z => ENNReal.ofReal (gb p q (φ z.1)) * ‖PaddingKernel Φ χ P z.2 (φ z.1)‖ₑ with hM
  have φm : Measurable fun z : (G 𝕜 (n + 1) × (NP (n + 1) → 𝕜)) × G 𝕜 n => (φ z.1, z.2) :=
    (φ_cont.measurable.comp measurable_fst).prodMk measurable_snd
  have gm : Measurable fun g : G 𝕜 (n + 1) => ENNReal.ofReal (gb p q g) := (continuous_gauge₂ p q).measurable.ennreal_ofReal
  have R1 : Measurable fun z : (G 𝕜 (n + 1) × (NP (n + 1) → 𝕜)) × G 𝕜 n => PaddingKernel Φ χ P z.2 (φ z.1) := by
    simpa only [Function.comp_def] using Rm.comp φm
  have R2 : ∀ t, Measurable fun g => PaddingKernel Φ χ P t g := fun t => by
    simpa only [Function.comp_def] using Rm.comp (measurable_prodMk_right (y := t))
  have φ1 : Measurable fun z : (G 𝕜 (n + 1) × (NP (n + 1) → 𝕜)) × G 𝕜 n => φ z.1 := φ_cont.measurable.comp measurable_fst
  have Mm : Measurable M := Measurable.mul (gm.comp φ1) R1.enorm
  have L : ∫⁻ z, ∫⁻ t, M (z, t) ∂νS 𝕜 n ∂(νS 𝕜 (n + 1)).prod volume < ∞ := by
    rw [lintegral_lintegral_swap (f := fun z t => M (z, t)) Mm.aemeasurable]
    refine (lintegral_mono (g := fun t => d * ENNReal.ofReal C * (ENNReal.ofReal (gb p q' t) * ‖P t‖ₑ)) fun t => ?_).trans_lt ?_
    · have m1 : Measurable fun g => ENNReal.ofReal (gb p q g) * ‖PaddingKernel Φ χ P t g‖ₑ := gm.mul (R2 t).enorm
      have e := lintegral_map (μ := (νS 𝕜 (n + 1)).prod volume) m1 φ_cont.measurable
      rw [hd, lintegral_smul_measure, ← lintegral_mul_left_eq_self _ (em t)] at e
      simp only [hM]
      rw [← e, ENNReal.smul_def, smul_eq_mul, mul_assoc, ← mul_assoc (ENNReal.ofReal C)]
      refine mul_le_mul_right (le_trans (le_of_eq ?_) (mul_le_mul_left (hC t) _)) _
      rw [mul_assoc, ← lintegral_mul_const' _ _ (by finiteness)]
      exact lintegral_congr fun x => by rw [Rk_em Φ hq, enorm_mul, enorm_mul]; ring
    · rw [lintegral_const_mul' _ _ (by finiteness)]; exact ENNReal.mul_lt_top (by finiteness) hi
  refine ⟨?_, fun V Vm Vn ⟨B, hB⟩ => ?_⟩
  · rw [← lintegral_swap_three _ _ _ Mm] at L
    refine (lintegral_mono (g := fun g => c * ∫⁻ t, ∫⁻ Y, M ((g, Y), t) ∂volume ∂νS 𝕜 n) fun g => ?_).trans_lt ?_
    · simp only [hM, φ, gauge_unipotent_mul₂ p q (uniT_uN _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [GG, enorm_mul, mul_left_comm]
      gcongr
      · simp [enorm]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => (enorm_integral_le_lintegral_enorm _).trans
        (lintegral_mono fun Y => le_of_eq ?_))
      rw [enorm_mul, ← ofReal_norm (ps _ _), ps_norm]; simp [φ]
    · rw [lintegral_const_mul' _ _ (by finiteness)]; exact ENNReal.mul_lt_top (by finiteness) L
  · have i : Integrable (fun z : (G 𝕜 (n + 1) × (NP (n + 1) → 𝕜)) × G 𝕜 n => V (φ z.1) * PaddingKernel Φ χ P z.2 (φ z.1))
        (((νS 𝕜 (n + 1)).prod volume).prod (νS 𝕜 n)) :=
      int_of _ _ (Measurable.mul (Vm.comp φ1) R1) Mm (C := ENNReal.ofReal |B|) ENNReal.ofReal_ne_top
        (fun z => by rw [enorm_mul, hM, ← mul_assoc]; exact mul_le_mul_left (enorm_le_of_norm_le_gauge hB _) _) L
    have e1 : ∀ g, V g * God false χ P Φ g = c * ∫ t, ∫ Y : NP (n + 1) → 𝕜,
        V (φ (g, Y)) * PaddingKernel Φ χ P t (φ (g, Y)) ∂volume ∂νS 𝕜 n := fun g => by
      rw [GG, mul_left_comm, ← integral_const_mul]
      congr 2; funext t
      rw [← integral_const_mul]
      congr 1; funext Y
      rw [φ, Vn _ (uniT_uN Y)]; ring
    simp only [e1]
    rw [integral_const_mul, sw3 _ _ _ i, integral_integral_swap (f := fun z t => V (φ z) * PaddingKernel Φ χ P t (φ z)) i, ← integral_const_mul]
    congr 1; funext t
    have m1 : Measurable fun g => V g * PaddingKernel Φ χ P t g := Vm.mul (R2 t)
    have e := integral_map (μ := (νS 𝕜 (n + 1)).prod volume) φ_cont.measurable.aemeasurable m1.aestronglyMeasurable
    rw [hd, integral_smul_nnreal_measure, ← integral_mul_left_eq_self _ (em t)] at e
    rw [← e, KernelTransform]
    have e2 : ∀ x, V (em t * x) * PaddingKernel Φ χ P t (em t * x) = kx Φ χ x * V (em t * x) * (P t * ab (dt t) (-1 / 2)) := fun x => by
      rw [Rk_em Φ hq]; ring
    simp only [e2, integral_mul_const, NNReal.smul_def, Complex.real_smul]
    push_cast; ring
end FontaineMazurTheory.Z.PaddedIntegralBounds
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FontaineMazurTheory.Z.PaddedIntegralBounds
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GaugeTorusIntegral
open SymplecticTransfer (rt UniT)
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
open CyclicBaseChange.I.PaddingHeightsGauge (lintegral_swap_three sw3 int_of)
variable {χ : 𝕜 → ℂ} {r : ℝ}
theorem em_ne {V : G 𝕜 (n + 1) → ℂ} (hV : GodementSections.IsUnipotentEquivariant true V) {v : G 𝕜 n} (hv : UniT v) (g) : V (em v * g) = ps true (SymplecticTransfer.supA v.val) * V g :=
  (hV _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ hv) g).trans (by rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_sup])
theorem emb_cont (h : m ≤ n) : Continuous (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h : G 𝕜 m → G 𝕜 n) :=
  have c : Continuous fun g : Matrix (Fin m) (Fin m) 𝕜 => LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix n g := by unfold LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix; fun_prop
  Units.continuous_iff.2 ⟨c.comp Units.continuous_val, c.comp Units.continuous_coe_inv⟩
theorem measurable_kernelTransform (c : ℝ≥0) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (hχ : IsQuasiCharacterOfExponent χ r) {V : G 𝕜 (n + 1) → ℂ} (hV : Measurable V) : Measurable (KernelTransform c Φ χ V) := by
  have : SFinite (μG 𝕜 (n + 1)) := by unfold μG; infer_instance
  refine (measurable_const.mul (ab_cont _).measurable).mul (StronglyMeasurable.integral_prod_right'
    (f := fun z : G 𝕜 n × G 𝕜 (n + 1) => kx Φ χ z.2 * V (em z.1 * z.2)) (Measurable.stronglyMeasurable ?_)).measurable
  exact ((continuous_paddingKernel Φ hχ).measurable.comp measurable_snd).mul (hV.comp ((GaugeIntegrability₃.em_cont.comp continuous_fst).mul continuous_snd).measurable)
theorem kernelTransform_unipotent_equivariant (c : ℝ≥0) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (χ : 𝕜 → ℂ) {V : G 𝕜 (n + 1) → ℂ} (hV : GodementSections.IsUnipotentEquivariant true V) : GodementSections.IsUnipotentEquivariant true (KernelTransform c Φ χ V) := fun v hv t => by
  have e : ∀ x, kx Φ χ x * V (em (v * t) * x) = ps true (SymplecticTransfer.supA v.val) * (kx Φ χ x * V (em t * x)) := fun x => by
    rw [em_mul, mul_assoc, em_ne hV hv]; ring
  simp only [KernelTransform, e, integral_const_mul, ArchimedeanWhittakerTheory.GodementGaugeCalculus.dt_mul_left_of_uniT hv]; ring
theorem norm_kernelTransform_le_gauge (hI : IwasawaMeasureFormula) (c : ℝ≥0) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) {p q q' : ℝ} (hχ : IsQuasiCharacterOfExponent χ r) (h1 : 0 ≤ p + q') (h2 : q' < r) (h3 : r < q)
    {V : G 𝕜 (n + 1) → ℂ} {B : ℝ} (hB : ∀ g, ‖V g‖ ≤ B * gb p q g) : ∃ C, ∀ t, ‖KernelTransform c Φ χ V t‖ ≤ C * gb p q' t := by
  obtain ⟨C, C0, hC⟩ := kl0 hI Φ hχ h1 h2 h3
  refine ⟨c * (|B| * C), fun t => ?_⟩
  have := gauge_pos₂ p q' t
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm, KernelTransform, enorm_mul, enorm_mul, mul_assoc, mul_assoc, mul_assoc,
    ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul C0]
  refine mul_le_mul' (by simp [enorm]) (le_trans ?_ (mul_le_mul_right (hC t) _))
  rw [← mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm]
  refine mul_le_mul_left ((enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)) _
  rw [enorm_mul, mul_left_comm]
  exact mul_le_mul_right (enorm_le_of_norm_le_gauge hB _) _
theorem hint (hI : IwasawaMeasureFormula) (n : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ Integrable (fun x : G 𝕜 n => hM x ^ (-D)) (μG 𝕜 n) := by
  obtain ⟨D, hD⟩ := SchwartzFiniteDifferences₂.base_int (𝕜 := 𝕜) (m := n) hI
  refine ⟨D + n * |(-(dk 𝕜 * n) : ℝ)|, by positivity, (hD.const_mul (2 ^ D * (n.factorial : ℝ) ^ |(-(dk 𝕜 * n) : ℝ)|)).mono'
    (continuous_matrixHeight₃.rpow_const fun x => .inl (hM_pos x).ne').aestronglyMeasurable (.of_forall fun x => ?_)⟩
  have p := hM_pos x; have p1 := hM_ge x; have d := norm_det_pos₇ x
  have a := norm_det_rpow_le_matrixHeight₂ x (-(dk 𝕜 * n))
  have b : ‖EuclideanFourierIntegrals.mv x‖ ≤ hM x := (pi_norm_le_iff_of_nonneg p.le).2 fun i => (pi_norm_le_iff_of_nonneg p.le).2 fun j => norm_entry_le_matrixHeight₂ x i j
  have b2 : (1 + ‖EuclideanFourierIntegrals.mv x‖) ^ D ≤ 2 ^ D * hM x ^ D := by rw [← mul_pow]; gcongr; linarith
  have e : ‖dt x‖ ^ (dk 𝕜 * n) = (‖dt x‖ ^ (-(dk 𝕜 * n) : ℝ))⁻¹ := by
    rw [Real.rpow_neg d.le, inv_inv, ← Real.rpow_natCast]; push_cast; rfl
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg p.le, Real.rpow_add p, Real.rpow_natCast, e, SchwartzFiniteDifferences₂.ph0, ← mul_inv,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  exact (mul_le_mul b2 a (by positivity) (by positivity)).trans (le_of_eq (by ring))
def wt (w : G 𝕜 m → ℂ) (n : ℕ) (t : G 𝕜 m) : ℂ := w t * ab (dt t) (-(((n : ℂ) - m) / 2))
theorem wt_succ (w : G 𝕜 m → ℂ) (n : ℕ) (t) : wt w (n + 1) t = wt w n t * ab (dt t) (-1 / 2) := by
  rw [wt, wt, mul_assoc, ← SchwartzFiniteDifferences.ab_add (SchwartzFiniteDifferences.glDet_ne_zero₃ t)]; congr 2; push_cast; ring
def PaddingMajorant (h : m ≤ n) (w : G 𝕜 m → ℂ) (p q δ η : ℝ) (k : ℂ) (x : G 𝕜 n) (H : ℝ) (t : G 𝕜 m) : ℝ :=
  ‖k‖ * nd x ^ (2 * δ) * H ^ η * (gb p q (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h t * x) * ‖wt w n t‖)
theorem measurable_paddingMajorant (h : m ≤ n) {w : G 𝕜 m → ℂ} (hw : Continuous w) (p q δ η : ℝ) {Y : Type} [MeasurableSpace Y] {X : Y → G 𝕜 n} {κ : Y → ℂ} {H : Y → ℝ}
    (mX : Measurable X) (mκ : Measurable κ) (mH : Measurable H) :
    Measurable fun z : Y × G 𝕜 m => ENNReal.ofReal (PaddingMajorant h w p q δ η (κ z.1) (X z.1) (H z.1) z.2) :=
  ((((mκ.comp measurable_fst).norm.mul (((continuous_normDet.measurable.comp mX).comp measurable_fst).pow_const _)).mul
    ((mH.comp measurable_fst).pow_const _)).mul (((continuous_gauge₂ p q).measurable.comp (((emb_cont h).measurable.comp measurable_snd).mul
    (mX.comp measurable_fst))).mul ((hw.mul (ab_cont _)).measurable.comp measurable_snd).norm)).ennreal_ofReal
structure Dat (h : m ≤ n) (w : G 𝕜 m → ℂ) (P : G 𝕜 n → ℂ) (α' η q ρ : ℝ) {Y : Type} [MeasurableSpace Y] (ν : Measure Y) (X : Y → G 𝕜 n)
    (κ : Y → ℂ) (H : Y → ℝ) : Prop where
  sf : SFinite ν
  mX : Measurable X
  mκ : Measurable κ
  mH : Measurable H
  h1 : ∀ y, 1 ≤ H y ∧ hM (X y) ≤ H y
  c : Integrable (fun y => ‖κ y‖ * H y ^ (-ρ)) ν
  a' : ∀ p, α' < p → ∫⁻ g, ENNReal.ofReal (gb p q g) * ‖P g‖ₑ ∂νS 𝕜 n < ∞
  a : ∀ p δ, α' < p → |δ| ≤ 2 * η → ∫⁻ y, ∫⁻ t, ENNReal.ofReal (PaddingMajorant h w p q δ η (κ y) (X y) (H y) t) ∂νS 𝕜 m ∂ν < ∞
  b : ∀ p, α' < p → ∀ V : G 𝕜 n → ℂ, Measurable V → GodementSections.IsUnipotentEquivariant true V → (∃ C, ∀ g, ‖V g‖ ≤ C * gb p q g) →
    ∫ g, V g * P g ∂νS 𝕜 n = ∫ y, κ y * ∫ t, V (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h t * X y) * wt w n t ∂νS 𝕜 m ∂ν
theorem lintegral_gauge_mul_enorm_lt_top {w : G 𝕜 m → ℂ} {α' p q : ℝ} (hw : WhittakerWithSharpGauge false α' w) (hp : α' < p) (hq : α' < q) :
    ∫⁻ g, ENNReal.ofReal (gb p q g) * ‖w g‖ₑ ∂νS 𝕜 m < ∞ := by
  have h0 : α' < min p q := lt_min hp hq
  have h1 := min_le_left p q; have h2 := min_le_right p q
  obtain ⟨A, A0, hA⟩ := SchwartzFiniteDifferences₂.whittaker_norm_le_gauge hw (β := (α' + min p q) / 2) (by linarith) 0
  refine (GaugeIntegrability₃.nu_le (GaugeIntegrability₃.fcont _) (GaugeIntegrability₃.int_f (δ := (min p q - α') / 2) (by linarith)) (fun _ => (Real.exp_pos _).le) A0
    fun t k hk => ?_).trans_lt ENNReal.ofReal_lt_top
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (gauge_pos₂ _ _ _).le]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hA _) (gauge_pos₂ _ _ _).le).trans ?_)
  rw [gauge_diagonal_mul_compact p q t hk, GaugeTorusIntegral.gauge_dg _ _ t hk, ← Real.exp_sum, mul_assoc A, ← Real.exp_add, mul_left_comm]
  simp only [pow_zero, inv_one, Finset.prod_const_one, mul_one, ← Real.exp_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (Finset.sum_le_sum fun a _ => ?_)) A0
  rw [GaugeIntegrability₃.rho_re]
  have e1 := d1 (𝕜 := 𝕜)
  have m1 := mul_le_mul_of_nonneg_left (min_le_left (p * t a) (-(q * t a))) (zero_le_one.trans e1)
  have m2 := mul_le_mul_of_nonneg_left (min_le_right (p * t a) (-(q * t a))) (zero_le_one.trans e1)
  have k0 := mul_le_mul_of_nonneg_right e1 (show 0 ≤ min p q - α' by linarith)
  rcases le_total 0 (t a) with h | h
  · rw [abs_of_nonneg h]
    nlinarith [mul_nonneg h (mul_nonneg (zero_le_one.trans e1) (sub_nonneg.2 h2)), mul_le_mul_of_nonneg_right k0 h]
  · rw [abs_of_nonpos h]
    nlinarith [mul_nonneg (neg_nonneg.2 h) (mul_nonneg (zero_le_one.trans e1) (sub_nonneg.2 h1)),
      mul_le_mul_of_nonneg_right k0 (neg_nonneg.2 h)]
theorem base {w : G 𝕜 m → ℂ} {α' q : ℝ} (η : ℝ) (hw : WhittakerWithSharpGauge false α' w) (hq : α' < q) :
    Dat le_rfl w w α' η q 0 (Measure.dirac ()) (fun _ => 1) (fun _ => 1) (fun _ => hM (1 : G 𝕜 m)) := by
  have e : wt w m = w := funext fun t => by simp [wt, ab_0]
  refine ⟨inferInstance, measurable_const, measurable_const, measurable_const, fun _ => ⟨hM_ge _, le_rfl⟩, integrable_const _,
    fun p hp => lintegral_gauge_mul_enorm_lt_top hw hp hq, fun p δ hp _ => ?_, fun p _ V _ _ _ => by simp [e, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_self]⟩
  have := hM_pos (1 : G 𝕜 m)
  have := normDet_pos₂ (1 : G 𝕜 m)
  simp only [lintegral_dirac, PaddingMajorant, e, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_self, mul_one]
  simp only [ENNReal.ofReal_mul (show 0 ≤ ‖(1 : ℂ)‖ * nd (1 : G 𝕜 m) ^ (2 * δ) * hM (1 : G 𝕜 m) ^ η by positivity),
    ENNReal.ofReal_mul (gauge_pos₂ _ _ _).le, ofReal_norm]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_gauge_mul_enorm_lt_top hw hp hq)
theorem step (hI : IwasawaMeasureFormula) (n : ℕ) : ∃ γ : ℝ, 0 ≤ γ ∧ ∀ (h : m ≤ n) (w : G 𝕜 m → ℂ) (P : G 𝕜 n → ℂ) (α α' η q q' ρ : ℝ) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (χ : 𝕜 → ℂ) (r b : ℝ)
    (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y) X κ H, IsQuasiCharacterOfExponent χ r → IsQuasiCharacter₂ χ → |r| ≤ b → Continuous w → WhittakerWithSharpGauge false α P → 0 ≤ α' → 0 ≤ q' → 0 ≤ η → 0 ≤ ρ →
    q' + (n + 5) * η < r → r + (n + 5) * η < q → Dat h w P α' η q' ρ ν X κ H →
    ∃ (ν' : Measure (Y × G 𝕜 (n + 1))), ∃ X' κ' H',
      Dat (h.trans n.le_succ) w (God false χ P Φ) α' η q (ρ + γ * (1 + b)) ν' X' κ' H' := by
  obtain ⟨c, hc⟩ := one (𝕜 := 𝕜) hI n
  obtain ⟨D, D0, hD⟩ := hint (𝕜 := 𝕜) hI (n + 1)
  have sG : SFinite (μG 𝕜 (n + 1)) := by unfold μG; infer_instance
  have sm := (hI 𝕜 m).1
  refine ⟨n + D + ((n + 1 : ℕ) : ℝ) * (n + 2), by positivity, fun h w P α α' η q q' ρ Φ χ r b Y _ ν X κ H hχ hq hb hw hP a0 q0 η0 ρ0 h2 h3 d => ?_⟩
  have sf := d.sf
  have nη : 0 ≤ (n : ℝ) * η := by positivity
  set X' : Y × G 𝕜 (n + 1) → G 𝕜 (n + 1) := fun z => em (X z.1) * z.2 with hX
  set κ' : Y × G 𝕜 (n + 1) → ℂ := fun z => c * κ z.1 * ab (dt (X z.1)) (-1 / 2) * kx Φ χ z.2 with hκ
  set H' : Y × G 𝕜 (n + 1) → ℝ := fun z => H z.1 * (3 * hM z.2) with hH
  have mX : Measurable X' := ((GaugeIntegrability₃.em_cont.measurable.comp d.mX).comp measurable_fst).mul measurable_snd
  have mκ : Measurable κ' := ((measurable_const.mul (d.mκ.comp measurable_fst)).mul
    (((ab_cont _).measurable.comp d.mX).comp measurable_fst)).mul ((continuous_paddingKernel Φ hχ).measurable.comp measurable_snd)
  have mH : Measurable H' := (d.mH.comp measurable_fst).mul ((continuous_const.mul continuous_matrixHeight₃).measurable.comp measurable_snd)
  have H1 : ∀ z, 1 ≤ H' z := fun z => one_le_mul_of_one_le_of_one_le (d.h1 z.1).1 (by linarith [hM_ge z.2])
  have eX : ∀ t z, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (h.trans n.le_succ) t * X' z = em (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h t * X z.1) * z.2 := fun t z => by
    rw [em_mul, mul_assoc, GodementSections.em, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_emb]
  have o := fun p (hp : α' < p) => hc Φ χ r P α p q q' hχ hq hP (by linarith) (by linarith) (by linarith) (d.a' p hp)
  have A : ∀ p δ, α' < p → |δ| ≤ 2 * η → ∫⁻ z, ∫⁻ t, ENNReal.ofReal (PaddingMajorant (h.trans n.le_succ) w p q δ η (κ' z) (X' z) (H' z) t)
      ∂νS 𝕜 m ∂ν.prod (μG 𝕜 (n + 1)) < ∞ := fun p δ hp hδ => by
    obtain ⟨δ1, δ2⟩ := abs_le.1 hδ
    obtain ⟨C, C0, hC⟩ := kl hI Φ (p := p) (q := q) (q' := q') (ν := r + δ) η0 (by linarith) (by linarith) (by linarith)
    rw [← lintegral_swap_three _ _ _ (measurable_paddingMajorant _ hw p q δ η mX mκ mH)]
    refine (lintegral_mono (g := fun y => ENNReal.ofReal (c * C) * ∫⁻ t, ENNReal.ofReal (PaddingMajorant h w p q' δ η (κ y) (X y) (H y) t) ∂νS 𝕜 m)
      fun y => ?_).trans_lt ?_
    · simp only
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun t => ?_
      set T := LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h t * X y with hT
      have H0 : 0 < H y := one_pos.trans_le (d.h1 y).1
      set F := c * ‖κ y‖ * nd (X y) ^ (2 * δ) * H y ^ η * ‖wt w n t‖ * (nd T)⁻¹ with hF
      have nX := normDet_pos₂ (X y)
      have nT := normDet_pos₂ T
      have F0 : 0 ≤ F := by positivity
      have e : ∀ x, ENNReal.ofReal (PaddingMajorant (h.trans n.le_succ) w p q δ η (κ' (y, x)) (X' (y, x)) (H' (y, x)) t) =
          ENNReal.ofReal F * ENNReal.ofReal (Kx Φ p q (r + δ) η T x) := fun x => by
        have := hM_pos x
        rw [← ENNReal.ofReal_mul F0, PaddingMajorant, eX, Kx, hF, wt_succ, show 2 * (r + δ + n / 2) = 2 * (r + n / 2) + 2 * δ by ring,
          Real.rpow_add (normDet_pos₂ x)]
        simp only [hX, hκ, hH, hT, norm_mul, norm_absDet_pow_neg_half, norm_paddingKernel Φ hχ, normDet_mul₂, nd_em_eq, nd_emb_eq, Complex.norm_real, NNReal.norm_eq,
          Real.mul_rpow (normDet_pos₂ _).le (normDet_pos₂ _).le, Real.mul_rpow H0.le (show 0 ≤ 3 * hM x by positivity), mul_inv]
        congr 1; ring
      simp only [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (hC T) _).trans (le_of_eq ?_)
      have := normDet_pos₂ T
      rw [← ENNReal.ofReal_mul F0, ← ENNReal.ofReal_mul (by positivity), PaddingMajorant, hF, ← hT]
      congr 1; field_simp
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (d.a p δ hp hδ)
  refine ⟨ν.prod (μG 𝕜 (n + 1)), X', κ', H', inferInstance, mX, mκ, mH, fun z => ⟨H1 z, ?_⟩, ?_, fun p hp => (o p hp).1, A,
    fun p hp V Vm Vn ⟨B, hB⟩ => ?_⟩
  · have := matrixHeight_embed_le (X z.1); have := (d.h1 z.1).2; have := hM_pos z.2
    exact (matrixHeight_mul_le₂ _ _).trans (by simp only [hH]; nlinarith)
  · obtain ⟨C, hC⟩ := schwartz_norm_le_of_le_mul_norm Φ 0 0
    set e := 2 * (r + n / 2)
    have he : |e| ≤ (n + 2) * (1 + b) := by
      have := abs_le.1 hb
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ((abs_nonneg r).trans hb)
      rw [abs_le]; constructor <;> simp only [e] <;> nlinarith
    refine ((d.c.mul_prod hD).const_mul (c * n.factorial * (|C| * ((n + 1).factorial : ℝ) ^ |e|))).mono'
      (mκ.norm.mul (mH.pow_const _)).aestronglyMeasurable (.of_forall fun z => ?_)
    have H0 := (d.h1 z.1).1; have p := hM_ge z.2; have u0 := (abs_nonneg r).trans hb
    set r' := ρ + (n + D + ((n + 1 : ℕ) : ℝ) * (n + 2)) * (1 + b) with hr
    have r1 : (n + 1 : ℕ) * |e| ≤ ((n + 1 : ℕ) : ℝ) * (n + 2) * (1 + b) := by rw [mul_assoc]; gcongr
    have r0 : 0 ≤ ((n + 1 : ℕ) : ℝ) * |e| := by positivity
    have r2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) u0
    have r3 := mul_nonneg D0 u0
    have r4 := Nat.cast_nonneg (α := ℝ) n
    have a1 : (nd (X z.1))⁻¹ * H z.1 ^ (-r') ≤ n.factorial * H z.1 ^ (-ρ) := by
      have := nd_rpow_le_factorial_mul_hM (X z.1) (-1)
      rw [Real.rpow_neg_one, abs_neg, abs_one, Real.rpow_one, mul_one] at this
      have := hM_pos (X z.1)
      calc _ ≤ n.factorial * H z.1 ^ (n : ℝ) * H z.1 ^ (-r') := by
            gcongr; refine le_trans ‹_› ?_; gcongr; exact (d.h1 z.1).2
        _ ≤ _ := by
            rw [mul_assoc, ← Real.rpow_add (by linarith)]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le H0 (by linarith)) (by positivity)
    have a2 : ‖kx Φ χ z.2‖ * (3 * hM z.2) ^ (-r') ≤ |C| * ((n + 1).factorial : ℝ) ^ |e| * hM z.2 ^ (-D) := by
      have f : ‖Φ (hy 1 0 z.2)‖ ≤ |C| := by simpa using (hC _ 0 le_rfl (by simp)).trans (by simpa using le_abs_self C)
      calc _ ≤ |C| * (((n + 1).factorial : ℝ) ^ |e| * hM z.2 ^ ((n + 1 : ℕ) * |e|)) * hM z.2 ^ (-r') := by
            have := normDet_pos₂ z.2
            rw [norm_paddingKernel Φ hχ]
            exact mul_le_mul (mul_le_mul f (nd_rpow_le_factorial_mul_hM _ _) (by positivity) (abs_nonneg _))
              (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)) (by positivity) (by positivity)
        _ ≤ _ := by
            rw [← mul_assoc, mul_assoc, ← Real.rpow_add (by linarith)]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le p (by linarith)) (by positivity)
    have nX := normDet_pos₂ (X z.1)
    have := mul_le_mul_of_nonneg_left (mul_le_mul a1 a2 (by positivity) (by positivity)) (show 0 ≤ c * ‖κ z.1‖ by positivity)
    rw [Real.norm_of_nonneg (by have := H1 z; positivity)]
    simp only [hκ, hH, norm_mul, norm_absDet_pow_neg_half, Complex.norm_real, NNReal.norm_eq,
      Real.mul_rpow (zero_le_one.trans H0) (show 0 ≤ 3 * hM z.2 by positivity)]
    linarith
  · rw [(o p hp).2 V Vm Vn ⟨B, hB⟩, d.b p hp _ (measurable_kernelTransform c Φ hχ Vm) (kernelTransform_unipotent_equivariant c Φ χ Vn)
      (norm_kernelTransform_le_gauge hI c Φ (q := q) hχ (by linarith) (by linarith) (by linarith) hB)]
    have i : Integrable (fun z : (Y × G 𝕜 (n + 1)) × G 𝕜 m => κ' z.1 * (V (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (h.trans n.le_succ) z.2 * X' z.1) * wt w (n + 1) z.2))
        ((ν.prod (μG 𝕜 (n + 1))).prod (νS 𝕜 m)) :=
      int_of _ _ ((mκ.comp measurable_fst).mul ((Vm.comp (((emb_cont _).measurable.comp measurable_snd).mul (mX.comp measurable_fst))).mul
        ((hw.mul (ab_cont _)).measurable.comp measurable_snd))) (measurable_paddingMajorant _ hw p q 0 η mX mκ mH) (C := ENNReal.ofReal |B|) ENNReal.ofReal_ne_top
        (fun z => by
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (abs_nonneg _), PaddingMajorant, mul_zero, Real.rpow_zero, mul_one, norm_mul (κ' z.1), norm_mul (V _)]
          have g := gauge_pos₂ p q (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (h.trans n.le_succ) z.2 * X' z.1)
          have := (hB (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (h.trans n.le_succ) z.2 * X' z.1)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) g.le)
          have k := Real.one_le_rpow (H1 z.1) η0
          refine ENNReal.ofReal_le_ofReal ?_
          calc _ ≤ (‖κ' z.1‖ * H' z.1 ^ η) * (|B| * gb p q (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (h.trans n.le_succ) z.2 * X' z.1) * ‖wt w (n + 1) z.2‖) := by
                gcongr; exact le_mul_of_one_le_right (norm_nonneg _) k
            _ = _ := by ring) (A p 0 hp (by simpa))
    simp only [← integral_const_mul]
    rw [← sw3 _ _ _ i]
    congr 1; funext y; congr 1; funext t
    simp only [KernelTransform, eX, hκ, wt_succ, SchwartzFiniteDifferences.determinant_mul_eq_mul, det_embed_of_le, SchwartzFiniteDifferences.ab_mul, ← integral_const_mul, ← integral_mul_const]
    congr 1; funext x; ring
end FontaineMazurTheory.Z.PaddedIntegralBounds
end
end
