import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
section
open MeasureTheory Filter Topology Set
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace E4
variable {H F : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] {Γ : Subgroup H} [Countable Γ]
  {μ : Measure H} [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {D : Set H}
  [NormedAddCommGroup F]
def per (Γ : Subgroup H) (D : Set H) (u : H → F) (a : H) : F := ∑' γ : Γ, D.indicator u ((γ : H) * a)
theorem per_inv (u : H → F) {γ : H} (hγ : γ ∈ Γ) (a : H) : per Γ D u (γ * a) = per Γ D u a := by
  unfold per
  rw [← (Equiv.mulRight (⟨γ, hγ⟩ : Γ)).tsum_eq (fun g : Γ => D.indicator u ((g : H) * a))]
  refine tsum_congr fun g => ?_
  simp [mul_assoc]
theorem ae_one (hD : IsFundamentalDomain Γ D μ) :
    ∀ᵐ a ∂μ, ∃ γ : Γ, (γ : H) * a ∈ D ∧ ∀ γ' : Γ, (γ' : H) * a ∈ D → γ' = γ := by
  have h1 : ∀ᵐ a ∂μ, ∀ g g' : Γ, g ≠ g' → ¬ (a ∈ g • D ∧ a ∈ g' • D) := by
    rw [ae_all_iff]; intro g
    rw [ae_all_iff]; intro g'
    by_cases e : g = g'
    · exact ae_of_all _ fun a h => absurd e h
    · have := hD.aedisjoint e
      have h0 : μ (g • D ∩ g' • D) = 0 := this
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with a ha _ h
      exact ha h
  filter_upwards [hD.ae_covers, h1] with a ⟨γ, hγ⟩ h
  refine ⟨γ, hγ, fun γ' hγ' => ?_⟩
  by_contra hne
  refine h γ'⁻¹ γ⁻¹ (fun e => hne (inv_injective e)) ⟨?_, ?_⟩
  · exact Set.mem_smul_set_iff_inv_smul_mem.2 (by simpa [Subgroup.smul_def] using hγ')
  · exact Set.mem_smul_set_iff_inv_smul_mem.2 (by simpa [Subgroup.smul_def] using hγ)
theorem per_of {u : H → F} {a : H} {γ : Γ} (h : (γ : H) * a ∈ D) (hu : ∀ γ' : Γ, (γ' : H) * a ∈ D → γ' = γ) :
    per Γ D u a = u ((γ : H) * a) := by
  unfold per
  rw [tsum_eq_single γ fun g hg => Set.indicator_of_notMem (fun h' => hg (hu g h')) _, Set.indicator_of_mem h]
theorem per_ae (hD : IsFundamentalDomain Γ D μ) (u : H → F) : ∀ᵐ a ∂μ.restrict D, per Γ D u a = u a := by
  filter_upwards [ae_restrict_of_ae (ae_one hD), ae_restrict_mem₀ hD.nullMeasurableSet] with a ⟨γ, h, hu⟩ ha
  have e : γ = 1 := (hu 1 (by simpa using ha)).symm
  subst e
  simpa using per_of (u := u) h hu
theorem aestronglyMeasurable_periodicExtension (hD : IsFundamentalDomain Γ D μ) {u : H → F} (hu : AEStronglyMeasurable u (μ.restrict D)) :
    AEStronglyMeasurable (per Γ D u) μ := by
  have h0 : AEStronglyMeasurable (per Γ D u) (μ.restrict D) := hu.congr (Filter.EventuallyEq.symm (per_ae hD u))
  rw [← hD.sum_restrict]
  refine AEStronglyMeasurable.sum_measure fun g => ?_
  exact (hD.aestronglyMeasurable_on_iff (hD.smul g) (fun γ x => per_inv u γ.2 x)).1 h0
end E4
end S
end TwistedTraceFormula
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace E5
variable {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] {Γ : Subgroup H} [Countable Γ]
  {μ : Measure H} [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {D : Set H}
theorem isFundamentalDomain_image_mul_right (hD : IsFundamentalDomain Γ D μ) (h : H) :
    IsFundamentalDomain Γ ((fun y => y * h) '' D) μ := by
  refine hD.image_of_equiv (MeasurableEquiv.mulRight h).toEquiv ?_ (Equiv.refl _) ?_
  · exact (measurePreserving_mul_right μ h⁻¹).quasiMeasurePreserving
  · intro g x
    simp [Subgroup.smul_def, mul_assoc]
theorem setLIntegral_mul_right_of_invariant (hD : IsFundamentalDomain Γ D μ) {f : H → ℝ≥0∞} (hf : ∀ γ ∈ Γ, ∀ a, f (γ * a) = f a) (h : H) :
    ∫⁻ y in D, f (y * h) ∂μ = ∫⁻ y in D, f y ∂μ := by
  have e := (measurePreserving_mul_right μ h).setLIntegral_comp_emb
    (MeasurableEquiv.mulRight h).measurableEmbedding f D
  rw [e]
  exact (isFundamentalDomain_image_mul_right hD h).setLIntegral_eq hD f fun g x => hf g g.2 x
theorem cs {X : Type} [MeasurableSpace X] {l : Measure X} {b f : X → ℝ≥0∞} (hb : AEMeasurable b l)
    (hf : AEMeasurable f l) : (∫⁻ x, b x * f x ∂l) ^ 2 ≤ (∫⁻ x, b x ∂l) * ∫⁻ x, b x * f x ^ 2 ∂l := by
  have hc : AEMeasurable (fun x => b x ^ (1 / 2 : ℝ)) l := hb.pow_const _
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq l (p := 2) (q := 2) (by exact Real.HolderConjugate.two_two) hc
    (hc.mul hf)
  have s1 : ∀ x, (b x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = b x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  have s2 : ∀ x, (b x ^ (1 / 2 : ℝ) * f x) ^ (2 : ℝ) = b x * f x ^ 2 := fun x => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), s1, ENNReal.rpow_two]
  have s3 : ∀ x, b x ^ (1 / 2 : ℝ) * (b x ^ (1 / 2 : ℝ) * f x) = b x * f x := fun x => by
    rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← pow_two, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul]
    norm_num
  simp only [Pi.mul_apply, s1, s2, s3] at h
  calc (∫⁻ x, b x * f x ∂l) ^ 2 ≤ ((∫⁻ x, b x ∂l) ^ (1 / 2 : ℝ) * (∫⁻ x, b x * f x ^ 2 ∂l) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = _ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num
end E5
end S
end TwistedTraceFormula
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace E6
open E5
variable {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] {Γ : Subgroup H} [Countable Γ]
  {μ : Measure H} [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {D : Set H}
  {X : Type} [MeasurableSpace X] {l : Measure X} [SFinite l] {r : ℕ}
def TranslationIntegralOperator (l : Measure X) (g : X → H) (A : X → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r))
    (G : H → EuclideanSpace ℂ (Fin r)) (y : H) : EuclideanSpace ℂ (Fin r) := ∫ x, A x (G (y * g x)) ∂l
structure IntegralOperatorBounds (l : Measure X) (g : X → H) (A : X → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r))
    (b : X → ℝ≥0∞) (Cw : ℝ≥0) (w : H → ℝ) : Prop where
  gm : Measurable g
  Am : StronglyMeasurable A
  bm : Measurable b
  bd : ∀ x, ‖A x‖ₑ ≤ b x
  bi : ∫⁻ x, b x ∂l ≠ ⊤
  wr : ∀ x, A x ≠ 0 → ∀ y, w y ≤ Cw * w (y * g x)
theorem quasiMeasurePreserving_mul_measurable {g : X → H} (hg : Measurable g) :
    Measure.QuasiMeasurePreserving (fun p : H × X => p.1 * g p.2) (μ.prod l) μ := by
  have hm : Measurable (fun p : H × X => p.1 * g p.2) := measurable_fst.mul (hg.comp measurable_snd)
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs)]
  have : ∀ x, μ ((fun y => (y, x)) ⁻¹' ((fun p : H × X => p.1 * g p.2) ⁻¹' s)) = 0 := fun x => by
    have := (measurePreserving_mul_right μ (g x)).measure_preimage hs.nullMeasurableSet
    show μ ((fun y => y * g x) ⁻¹' s) = 0
    rw [this, h0]
  simp [this]
theorem sq_bd (hD : IsFundamentalDomain Γ D μ) {g : X → H} {b : X → ℝ≥0∞} {U : H → ℝ≥0∞} (hg : Measurable g)
    (hb : Measurable b) (hU : AEMeasurable U μ) (hper : ∀ γ ∈ Γ, ∀ a, U (γ * a) = U a) :
    ∫⁻ y in D, (∫⁻ x, b x * U (y * g x) ∂l) ^ 2 ∂μ ≤ (∫⁻ x, b x ∂l) ^ 2 * ∫⁻ y in D, U y ^ 2 ∂μ := by
  set U' := hU.mk U with hU'd
  have hU' : Measurable U' := hU.measurable_mk
  have e : U =ᵐ[μ] U' := hU.ae_eq_mk
  have e2 : ∀ᵐ y ∂μ, ∀ᵐ x ∂l, U (y * g x) = U' (y * g x) :=
    Measure.ae_ae_of_ae_prod ((quasiMeasurePreserving_mul_measurable hg).ae e)
  have step1 : ∀ᵐ y ∂μ, (∫⁻ x, b x * U (y * g x) ∂l) ^ 2 ≤
      (∫⁻ x, b x ∂l) * ∫⁻ x, b x * U' (y * g x) ^ 2 ∂l := by
    filter_upwards [e2] with y hy
    have : ∫⁻ x, b x * U (y * g x) ∂l = ∫⁻ x, b x * U' (y * g x) ∂l :=
      lintegral_congr_ae (hy.mono fun x h => by simp [h])
    rw [this]
    exact cs hb.aemeasurable (hU'.comp (measurable_const.mul hg)).aemeasurable
  have hj : Measurable fun p : H × X => b p.2 * U' (p.1 * g p.2) ^ 2 :=
    (hb.comp measurable_snd).mul ((hU'.comp (measurable_fst.mul (hg.comp measurable_snd))).pow_const 2)
  have inner : ∀ x, ∫⁻ y in D, b x * U' (y * g x) ^ 2 ∂μ = b x * ∫⁻ y in D, U y ^ 2 ∂μ := fun x => by
    have hmx : Measurable fun y => U' (y * g x) ^ 2 := (hU'.comp (measurable_mul_const (g x))).pow_const 2
    rw [lintegral_const_mul _ hmx]
    congr 1
    rw [← setLIntegral_mul_right_of_invariant hD (f := fun a => U a ^ 2) (fun γ hγ a => by simp only [hper γ hγ a]) (g x)]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [(measurePreserving_mul_right μ (g x)).quasiMeasurePreserving.ae e] with y hy
    simp [hy]
  calc ∫⁻ y in D, (∫⁻ x, b x * U (y * g x) ∂l) ^ 2 ∂μ
      ≤ ∫⁻ y in D, (∫⁻ x, b x ∂l) * ∫⁻ x, b x * U' (y * g x) ^ 2 ∂l ∂μ :=
        lintegral_mono_ae (ae_restrict_of_ae step1)
    _ = (∫⁻ x, b x ∂l) * ∫⁻ y in D, ∫⁻ x, b x * U' (y * g x) ^ 2 ∂l ∂μ :=
        lintegral_const_mul _ hj.lintegral_prod_right'
    _ = (∫⁻ x, b x ∂l) * ∫⁻ x, ∫⁻ y in D, b x * U' (y * g x) ^ 2 ∂μ ∂l := by
        rw [lintegral_lintegral_swap hj.aemeasurable]
    _ = (∫⁻ x, b x ∂l) ^ 2 * ∫⁻ y in D, U y ^ 2 ∂μ := by
        simp only [inner]
        rw [lintegral_mul_const _ hb, pow_two, mul_assoc]
theorem pt_bd {g : X → H} {A : X → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)} {b : X → ℝ≥0∞}
    {Cw : ℝ≥0} {w : H → ℝ} (h : IntegralOperatorBounds l g A b Cw w) (hw : ∀ y, 0 ≤ w y) (G : H → EuclideanSpace ℂ (Fin r)) (y : H)
    (x : X) : ‖w y‖ₑ * ‖A x (G (y * g x))‖ₑ ≤ Cw * (b x * ‖w (y * g x) • G (y * g x)‖ₑ) := by
  by_cases h0 : A x = 0
  · simp [h0]
  have h1 : ‖w y‖ₑ ≤ Cw * ‖w (y * g x)‖ₑ := by
    rw [Real.enorm_of_nonneg (hw _), Real.enorm_of_nonneg (hw _), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (h.wr x h0 y)
  have h2 : ‖A x (G (y * g x))‖ₑ ≤ b x * ‖G (y * g x)‖ₑ := by
    refine le_trans ?_ (mul_le_mul_left (h.bd x) _)
    simp only [enorm_eq_nnnorm]
    exact_mod_cast (A x).le_opNNNorm _
  rw [enorm_smul]
  calc ‖w y‖ₑ * ‖A x (G (y * g x))‖ₑ ≤ (Cw * ‖w (y * g x)‖ₑ) * (b x * ‖G (y * g x)‖ₑ) := by gcongr
    _ = _ := by ring
theorem to_enorm {g : X → H} {A : X → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)} {b : X → ℝ≥0∞}
    {Cw : ℝ≥0} {w : H → ℝ} (h : IntegralOperatorBounds l g A b Cw w) (hw : ∀ y, 0 ≤ w y) (G : H → EuclideanSpace ℂ (Fin r)) (y : H) :
    ‖w y • TranslationIntegralOperator l g A G y‖ₑ ≤ Cw * ∫⁻ x, b x * ‖w (y * g x) • G (y * g x)‖ₑ ∂l := by
  rw [enorm_smul, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  calc ‖w y‖ₑ * ‖TranslationIntegralOperator l g A G y‖ₑ ≤ ‖w y‖ₑ * ∫⁻ x, ‖A x (G (y * g x))‖ₑ ∂l := by
        gcongr; exact enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ x, ‖w y‖ₑ * ‖A x (G (y * g x))‖ₑ ∂l := (lintegral_const_mul' _ _ enorm_ne_top).symm
    _ ≤ _ := lintegral_mono fun x => pt_bd h hw G y x
theorem to_sq (hD : IsFundamentalDomain Γ D μ) {g : X → H}
    {A : X → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)} {b : X → ℝ≥0∞}
    {Cw : ℝ≥0} {w : H → ℝ} (h : IntegralOperatorBounds l g A b Cw w) (hw : ∀ y, 0 ≤ w y) (hwm : Measurable w)
    (hwp : ∀ γ ∈ Γ, ∀ a, w (γ * a) = w a) {G : H → EuclideanSpace ℂ (Fin r)}
    (hG : AEStronglyMeasurable G μ) (hp : ∀ γ ∈ Γ, ∀ a, G (γ * a) = G a) :
    ∫⁻ y in D, ‖w y • TranslationIntegralOperator l g A G y‖ₑ ^ 2 ∂μ ≤
      (Cw * ∫⁻ x, b x ∂l) ^ 2 * ∫⁻ y in D, ‖w y • G y‖ₑ ^ 2 ∂μ := by
  have hU : AEMeasurable (fun z => ‖w z • G z‖ₑ) μ :=
    (hwm.aestronglyMeasurable.smul hG).enorm
  have := sq_bd (l := l) hD h.gm h.bm hU (fun γ hγ a => by simp only [hwp γ hγ, hp γ hγ])
  calc ∫⁻ y in D, ‖w y • TranslationIntegralOperator l g A G y‖ₑ ^ 2 ∂μ
      ≤ ∫⁻ y in D, (Cw * ∫⁻ x, b x * ‖w (y * g x) • G (y * g x)‖ₑ ∂l) ^ 2 ∂μ :=
        lintegral_mono fun y => by gcongr; exact to_enorm h hw G y
    _ = (Cw : ℝ≥0∞) ^ 2 * ∫⁻ y in D, (∫⁻ x, b x * ‖w (y * g x) • G (y * g x)‖ₑ ∂l) ^ 2 ∂μ := by
        simp only [mul_pow]
        exact lintegral_const_mul' _ _ (by simp)
    _ ≤ (Cw : ℝ≥0∞) ^ 2 * ((∫⁻ x, b x ∂l) ^ 2 * ∫⁻ y in D, ‖w y • G y‖ₑ ^ 2 ∂μ) := by gcongr
    _ = _ := by rw [mul_pow, mul_assoc]
theorem aestronglyMeasurable_translationIntegralOperator {g : X → H} {A : X → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)} {b : X → ℝ≥0∞}
    {Cw : ℝ≥0} {w : H → ℝ} (h : IntegralOperatorBounds l g A b Cw w) {G : H → EuclideanSpace ℂ (Fin r)}
    (hG : AEStronglyMeasurable G μ) : AEStronglyMeasurable (TranslationIntegralOperator l g A G) μ := by
  have h1 : AEStronglyMeasurable (fun p : H × X => A p.2 (G (p.1 * g p.2))) (μ.prod l) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂
      (h.Am.comp_measurable measurable_snd).aestronglyMeasurable
      (hG.comp_quasiMeasurePreserving (quasiMeasurePreserving_mul_measurable h.gm))
  exact h1.integral_prod_right'
end E6
end S
end TwistedTraceFormula
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace PeriodicExtensionCongruence
open E4 E5 E6
variable {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] {Γ : Subgroup H} [Countable Γ]
  {μ : Measure H} [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {D : Set H}
  {X : Type} [MeasurableSpace X] {l : Measure X} [SFinite l] {r : ℕ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
theorem ae_per (hD : IsFundamentalDomain Γ D μ) {p : H → Prop} (hp : ∀ᵐ y ∂μ.restrict D, p y) :
    ∀ᵐ a ∂μ, ∃ γ : Γ, (γ : H) * a ∈ D ∧ p ((γ : H) * a) ∧ ∀ f : H → F, per Γ D f a = f ((γ : H) * a) := by
  have h1 := (ae_restrict_iff'₀ hD.nullMeasurableSet).1 hp
  have h2 : ∀ᵐ a ∂μ, ∀ γ : Γ, (γ : H) * a ∈ D → p ((γ : H) * a) :=
    ae_all_iff.2 fun γ => (measurePreserving_mul_left μ (γ : H)).quasiMeasurePreserving.ae h1
  filter_upwards [ae_one hD, h2] with a ⟨γ, h, hu⟩ h2
  exact ⟨γ, h, h2 γ h, fun f => per_of h hu⟩
theorem per_lin (hD : IsFundamentalDomain Γ D μ) {f₁ f₂ f₃ : H → F} (c : ℂ)
    (h : ∀ᵐ y ∂μ.restrict D, f₃ y = c • f₁ y + f₂ y) :
    ∀ᵐ a ∂μ, per Γ D f₃ a = c • per Γ D f₁ a + per Γ D f₂ a := by
  filter_upwards [ae_per (F := F) hD h] with a ⟨γ, _, hp, hf⟩
  rw [hf, hf, hf, hp]
theorem per_congr (hD : IsFundamentalDomain Γ D μ) {f f' : H → F} (h : f =ᵐ[μ.restrict D] f') :
    per Γ D f =ᵐ[μ] per Γ D f' := by
  filter_upwards [ae_per (F := F) hD h] with a ⟨γ, _, hp, hf⟩
  rw [hf, hf, hp]
theorem to_congr {g : X → H} (hg : Measurable g)
    {A : X → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)} {G G' : H → EuclideanSpace ℂ (Fin r)}
    (h : G =ᵐ[μ] G') : ∀ᵐ y ∂μ, TranslationIntegralOperator l g A G y = TranslationIntegralOperator l g A G' y := by
  filter_upwards [Measure.ae_ae_of_ae_prod ((quasiMeasurePreserving_mul_measurable (l := l) hg).ae h)] with y hy
  exact integral_congr_ae (hy.mono fun x hx => by simp only [hx])
theorem to_int (hD : IsFundamentalDomain Γ D μ) {g : X → H}
    {A : X → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)} {b : X → ℝ≥0∞}
    {Cw : ℝ≥0} {w : H → ℝ} (h : IntegralOperatorBounds l g A b Cw w) (hw : ∀ y, 0 < w y) (hwm : Measurable w)
    (hwp : ∀ γ ∈ Γ, ∀ a, w (γ * a) = w a) {G : H → EuclideanSpace ℂ (Fin r)}
    (hG : AEStronglyMeasurable G μ) (hp : ∀ γ ∈ Γ, ∀ a, G (γ * a) = G a)
    (hfin : ∫⁻ y in D, ‖w y • G y‖ₑ ^ 2 ∂μ ≠ ⊤) :
    ∀ᵐ y ∂μ.restrict D, Integrable (fun x => A x (G (y * g x))) l := by
  have hU : AEMeasurable (fun z => ‖w z • G z‖ₑ) μ := (hwm.aestronglyMeasurable.smul hG).enorm
  have hsq := sq_bd (l := l) hD h.gm h.bm hU (fun γ hγ a => by simp only [hwp γ hγ, hp γ hγ])
  set U' := hU.mk _ with hU'd
  have hU' : Measurable U' := hU.measurable_mk
  have e : (fun z => ‖w z • G z‖ₑ) =ᵐ[μ] U' := hU.ae_eq_mk
  have e2 : ∀ᵐ y ∂μ, ∀ᵐ x ∂l, ‖w (y * g x) • G (y * g x)‖ₑ = U' (y * g x) :=
    Measure.ae_ae_of_ae_prod ((quasiMeasurePreserving_mul_measurable h.gm).ae e)
  have e3 : ∀ᵐ y ∂μ, ∫⁻ x, b x * ‖w (y * g x) • G (y * g x)‖ₑ ∂l = ∫⁻ x, b x * U' (y * g x) ∂l := by
    filter_upwards [e2] with y hy
    exact lintegral_congr_ae (hy.mono fun x hx => by simp only [hx])
  have hm : Measurable fun y => (∫⁻ x, b x * U' (y * g x) ∂l) ^ 2 :=
    (Measurable.lintegral_prod_right' (f := fun p : H × X => b p.2 * U' (p.1 * g p.2))
      ((h.bm.comp measurable_snd).mul (hU'.comp (measurable_fst.mul (h.gm.comp measurable_snd))))).pow_const 2
  have hfin2 : ∫⁻ y in D, (∫⁻ x, b x * U' (y * g x) ∂l) ^ 2 ∂μ ≠ ⊤ := by
    have : ∫⁻ y in D, (∫⁻ x, b x * U' (y * g x) ∂l) ^ 2 ∂μ =
        ∫⁻ y in D, (∫⁻ x, b x * ‖w (y * g x) • G (y * g x)‖ₑ ∂l) ^ 2 ∂μ :=
      lintegral_congr_ae (ae_restrict_of_ae (e3.mono fun y hy => by simp only [hy]))
    rw [this]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top h.bi) hfin) hsq
  have h1 : AEStronglyMeasurable (fun p : H × X => A p.2 (G (p.1 * g p.2))) (μ.prod l) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂
      (h.Am.comp_measurable measurable_snd).aestronglyMeasurable
      (hG.comp_quasiMeasurePreserving (quasiMeasurePreserving_mul_measurable h.gm))
  filter_upwards [ae_lt_top hm hfin2, ae_restrict_of_ae e3, ae_restrict_of_ae h1.prodMk_left] with y hy1 hy2 hy3
  refine ⟨hy3, ?_⟩
  have hL : ∫⁻ x, b x * ‖w (y * g x) • G (y * g x)‖ₑ ∂l ≠ ⊤ := by
    rw [hy2]
    intro htop
    rw [htop] at hy1
    simp at hy1
  have hwy : ‖w y‖ₑ ≠ 0 := by simpa using (hw y).ne'
  have hle : ‖w y‖ₑ * ∫⁻ x, ‖A x (G (y * g x))‖ₑ ∂l ≤
      Cw * ∫⁻ x, b x * ‖w (y * g x) • G (y * g x)‖ₑ ∂l := by
    rw [← lintegral_const_mul' _ _ enorm_ne_top, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact lintegral_mono fun x => pt_bd h (fun y => (hw y).le) G y x
  have hne : ‖w y‖ₑ * ∫⁻ x, ‖A x (G (y * g x))‖ₑ ∂l ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hL) hle
  have : ∫⁻ x, ‖A x (G (y * g x))‖ₑ ∂l ≠ ⊤ := fun ht => hne (by rw [ht, ENNReal.mul_top hwy])
  exact lt_top_iff_ne_top.2 this
end PeriodicExtensionCongruence
end S
end TwistedTraceFormula
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace E8
open E4 E5 E6 PeriodicExtensionCongruence
variable {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] {Γ : Subgroup H} [Countable Γ]
  {μ : Measure H} [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {D : Set H}
  {X : Type} [MeasurableSpace X] {l : Measure X} [SFinite l] {r : ℕ}
def gu (Γ : Subgroup H) (D : Set H) (w : H → ℝ) (u : H → EuclideanSpace ℂ (Fin r)) (a : H) :
    EuclideanSpace ℂ (Fin r) := (w a)⁻¹ • per Γ D u a
theorem sq2 {ν : Measure H} (f : H → EuclideanSpace ℂ (Fin r)) (hf : AEStronglyMeasurable f ν) : ∫⁻ y, ‖f y‖ₑ ^ 2 ∂ν = eLpNorm f 2 ν ^ 2 := by
  have := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := ν) (p := 2) (by norm_num) hf
  simpa [ENNReal.rpow_two] using this.symm
section
variable (hD : IsFundamentalDomain Γ D μ) {g : X → H}
    {A : X → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)} {b : X → ℝ≥0∞}
    {Cw : ℝ≥0} {w : H → ℝ} (h : IntegralOperatorBounds l g A b Cw w) (hw : ∀ y, 0 < w y) (hwm : Measurable w)
    (hwp : ∀ γ ∈ Γ, ∀ a, w (γ * a) = w a)
include hD hw hwm hwp
theorem aestronglyMeasurable_gu {u : H → EuclideanSpace ℂ (Fin r)} (hu : AEStronglyMeasurable u (μ.restrict D)) :
    AEStronglyMeasurable (gu Γ D w u) μ :=
  hwm.inv.aestronglyMeasurable.smul (aestronglyMeasurable_periodicExtension hD hu)
theorem gu_mul_left_of_mem (u : H → EuclideanSpace ℂ (Fin r)) : ∀ γ ∈ Γ, ∀ a, gu Γ D w u (γ * a) = gu Γ D w u a :=
  fun γ hγ a => by simp only [gu, hwp γ hγ, per_inv u hγ]
theorem smul_gu_ae_eq (u : H → EuclideanSpace ℂ (Fin r)) : ∀ᵐ y ∂μ.restrict D, w y • gu Γ D w u y = u y := by
  filter_upwards [per_ae hD u] with y hy
  rw [gu, hy, smul_inv_smul₀ (hw y).ne']
theorem lintegral_smul_gu_eq_eLpNorm_sq (u : Lp (EuclideanSpace ℂ (Fin r)) 2 (μ.restrict D)) :
    ∫⁻ y in D, ‖w y • gu Γ D w u y‖ₑ ^ 2 ∂μ = eLpNorm u 2 (μ.restrict D) ^ 2 := by
  rw [← sq2 _ (Lp.aestronglyMeasurable u)]
  exact lintegral_congr_ae ((smul_gu_ae_eq hD hw hwm hwp (u : H → EuclideanSpace ℂ (Fin r))).mono fun y hy => by simp only [hy])
include h
theorem mem_w (u : Lp (EuclideanSpace ℂ (Fin r)) 2 (μ.restrict D)) :
    eLpNorm (fun y => w y • TranslationIntegralOperator l g A (gu Γ D w u) y) 2 (μ.restrict D) ≤
        (Cw * ∫⁻ x, b x ∂l) * eLpNorm u 2 (μ.restrict D) ∧
    MemLp (fun y => w y • TranslationIntegralOperator l g A (gu Γ D w u) y) 2 (μ.restrict D) := by
  have hs := to_sq hD h (fun y => (hw y).le) hwm hwp (aestronglyMeasurable_gu hD hw hwm hwp (Lp.aestronglyMeasurable u))
    (gu_mul_left_of_mem hD hw hwm hwp _)
  have hm : AEStronglyMeasurable (fun y => w y • TranslationIntegralOperator l g A (gu Γ D w u) y) (μ.restrict D) :=
    (hwm.aestronglyMeasurable.smul (aestronglyMeasurable_translationIntegralOperator h (aestronglyMeasurable_gu hD hw hwm hwp
      (Lp.aestronglyMeasurable u)))).mono_measure Measure.restrict_le_self
  rw [lintegral_smul_gu_eq_eLpNorm_sq hD hw hwm hwp, sq2 (ν := μ.restrict D) (fun y => w y • TranslationIntegralOperator l g A (gu Γ D w u) y) hm, ← mul_pow] at hs
  have hle := (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hs
  refine ⟨hle, memLp_iff.2 (lt_of_le_of_lt hle ?_)⟩
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.2 h.bi)) (Lp.eLpNorm_lt_top u)
theorem lin_w (c : ℂ) (u v : Lp (EuclideanSpace ℂ (Fin r)) 2 (μ.restrict D)) :
    ∀ᵐ y ∂μ.restrict D, w y • TranslationIntegralOperator l g A (gu Γ D w (c • u + v : Lp _ 2 _)) y =
      c • (w y • TranslationIntegralOperator l g A (gu Γ D w u) y) + w y • TranslationIntegralOperator l g A (gu Γ D w v) y := by
  have e1 : gu Γ D w (c • u + v : Lp _ 2 _) =ᵐ[μ] fun a => c • gu Γ D w u a + gu Γ D w v a := by
    have e0 : ∀ᵐ y ∂μ.restrict D, (c • u + v : Lp (EuclideanSpace ℂ (Fin r)) 2 (μ.restrict D)) y = c • u y + v y := by
      filter_upwards [Lp.coeFn_add (c • u) v, Lp.coeFn_smul c u] with y h1 h2
      rw [h1, Pi.add_apply, h2, Pi.smul_apply]
    filter_upwards [per_lin hD c e0] with a ha
    simp only [gu, ha, smul_add]
    rw [smul_comm]
  have fin : ∀ z : Lp (EuclideanSpace ℂ (Fin r)) 2 (μ.restrict D), ∫⁻ y in D, ‖w y • gu Γ D w z y‖ₑ ^ 2 ∂μ ≠ ⊤ :=
    fun z => by
      rw [lintegral_smul_gu_eq_eLpNorm_sq hD hw hwm hwp]
      exact ENNReal.pow_ne_top (Lp.eLpNorm_ne_top z)
  have i1 := to_int hD h hw hwm hwp (aestronglyMeasurable_gu hD hw hwm hwp (Lp.aestronglyMeasurable u)) (gu_mul_left_of_mem hD hw hwm hwp _) (fin u)
  have i2 := to_int hD h hw hwm hwp (aestronglyMeasurable_gu hD hw hwm hwp (Lp.aestronglyMeasurable v)) (gu_mul_left_of_mem hD hw hwm hwp _) (fin v)
  filter_upwards [ae_restrict_of_ae (to_congr (l := l) (A := A) h.gm e1), i1, i2] with y hy h1 h2
  rw [hy]
  have : TranslationIntegralOperator l g A (fun a => c • gu Γ D w u a + gu Γ D w v a) y =
      c • TranslationIntegralOperator l g A (gu Γ D w u) y + TranslationIntegralOperator l g A (gu Γ D w v) y := by
    simp only [TranslationIntegralOperator, map_add, map_smul]
    refine (integral_add (f := fun x => c • A x (gu Γ D w u (y * g x))) (h1.smul c) h2).trans ?_
    rw [integral_smul]
  rw [this, smul_add, smul_comm]
theorem exists_B : ∃ B : Lp (EuclideanSpace ℂ (Fin r)) 2 (μ.restrict D) →L[ℂ] Lp (EuclideanSpace ℂ (Fin r)) 2 (μ.restrict D),
    ∀ u, (B u : H → EuclideanSpace ℂ (Fin r)) =ᵐ[μ.restrict D] fun y => w y • TranslationIntegralOperator l g A (gu Γ D w u) y := by
  set T : Lp (EuclideanSpace ℂ (Fin r)) 2 (μ.restrict D) → Lp (EuclideanSpace ℂ (Fin r)) 2 (μ.restrict D) :=
    fun u => (mem_w hD h hw hwm hwp u).2.toLp _ with hT
  have hTa : ∀ u, (T u : H → EuclideanSpace ℂ (Fin r)) =ᵐ[μ.restrict D] fun y => w y • TranslationIntegralOperator l g A (gu Γ D w u) y :=
    fun u => (mem_w hD h hw hwm hwp u).2.coeFn_toLp
  have hlin : ∀ (c : ℂ) u v, T (c • u + v) = c • T u + T v := by
    intro c u v
    refine Lp.ext ?_
    filter_upwards [hTa (c • u + v), lin_w hD h hw hwm hwp c u v, Lp.coeFn_add (c • T u) (T v),
      Lp.coeFn_smul c (T u), hTa u, hTa v] with y h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, Pi.add_apply, h4, Pi.smul_apply, h5, h6]
  have h0 : T 0 = 0 := by
    have := hlin 1 0 0
    simpa using this
  let L : Lp (EuclideanSpace ℂ (Fin r)) 2 (μ.restrict D) →ₗ[ℂ] Lp (EuclideanSpace ℂ (Fin r)) 2 (μ.restrict D) :=
    { toFun := T
      map_add' := fun u v => by simpa using hlin 1 u v
      map_smul' := fun c u => by simpa [h0] using hlin c u 0 }
  refine ⟨L.mkContinuous ((Cw * ∫⁻ x, b x ∂l).toReal) fun u => ?_, fun u => hTa u⟩
  show ‖T u‖ ≤ _
  rw [hT, Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top h.bi) (Lp.eLpNorm_ne_top u))
    (mem_w hD h hw hwm hwp u).1
end
end E8
end S
end TwistedTraceFormula
end
end
