import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.ConvolutionAction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Minkowski
import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.Main
import Gln.GaussianModel.AllRanks.CuspForms.LinearSubstitution

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open RamanujanBound.Change.Constant (Levi Rad levi radical blocks)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
variable {E : Type} [Field E] [NumberField E] {r r' n : ℕ}

namespace InvariantWeightNorm
open ActionOperators
open scoped RamanujanBound.Change.Constant

def Inv (F : Levi r r' E → ℂ) : Prop := ∀ γ δ (m : Levi r r' E), F (global γ * m.1, global δ * m.2) = F m

theorem Inv.point {F : Levi r r' E → ℂ} (h : Inv F) (m : Levi r r' E) : F (Spectral.point m.1, Spectral.point m.2) = F m := h _ _ m

theorem continuous_wt (j : ℝ) : Continuous (wt j : GA r E → ℂ) :=
  Complex.continuous_ofReal.comp ((Spectral.tentFunction₈ 1).continuous.comp (continuous_detPos.sub continuous_const))

theorem norm_wt (j : ℝ) (g : GA r E) : ‖wt j g‖ = max (1 - |detPos g - j|) 0 := by
  rw [wt, Complex.norm_real]; exact Real.norm_of_nonneg (le_max_right _ _)

theorem norm_wt_le (j : ℝ) (g : GA r E) : ‖wt j g‖ ≤ 1 := by
  rw [norm_wt]; exact max_le (by linarith [abs_nonneg (detPos g - j)]) zero_le_one

theorem wt_left {x : GA r E} (h : detPos x = 0) (j : ℝ) (g : GA r E) : wt j (x * g) = wt j g := by
  rw [wt, wt, detPos_mul, h, zero_add]

theorem wt_right (j : ℝ) (g x : GA r E) : wt (j + detPos x) (g * x) = wt j g := by
  rw [wt, wt, detPos_mul, add_sub_add_right_eq_sub]

theorem Inv.wt {F : Levi r r' E → ℂ} (h : Inv F) (j j' : ℝ) : Inv fun m => wt j m.1 * wt j' m.2 * F m := fun γ δ m => by
  simp only [wt_left (detPos_global _), h γ δ m]

theorem cont_wt {F : Levi r r' E → ℂ} (h : Continuous F) (j j' : ℝ) : Continuous fun m : Levi r r' E => wt j m.1 * wt j' m.2 * F m :=
  (((continuous_wt j).comp continuous_fst).mul ((continuous_wt j').comp continuous_snd)).mul h

theorem nj_mul_right {F : Levi r r' E → ℂ} (hc : Continuous F) (h : Inv F) (j j' : ℝ) (x : Levi r r' E) :
    nj j j' (fun m => F (m * x)) = nj (j + detPos x.1) (j' + detPos x.2) F := by
  unfold nj
  rw [← eLpNorm_comp_measurePreserving (cont_wt hc _ _).aestronglyMeasurable
    ((Spectral.preserving_point x.1).prod (Spectral.preserving_point x.2))]
  congr 1; ext m
  refine Eq.trans ?_ ((h.wt _ _).point (m * x)).symm
  simp only [Prod.fst_mul, Prod.snd_mul, wt_right]

variable {f : GA (r + r') E → ℂ}

theorem global_levi (γ : GL (Fin r) E) (δ : GL (Fin r') E) : levi (global γ, global δ) = global (levi (γ, δ)) :=
  (Constant.map_levi (γ, δ) (algebraMap E (Adele E))).symm

theorem detPos_radical (t : Rad r r' E) : detPos (radical t) = 0 := by
  rw [detPos, Constant.det_radical]; exact pos_one

theorem inv_res (hf : IsParabolicAutomorphicFunction f) (g : GA (r + r') E) : Inv fun m : Levi r r' E => f (levi m * g) := fun γ δ m => by
  dsimp only
  rw [← hf.2.2 γ δ (levi m * g), ← mul_assoc, ← map_mul]; rfl

theorem cont_res (hf : IsParabolicAutomorphicFunction f) (g : GA (r + r') E) : Continuous fun m : Levi r r' E => f (levi m * g) :=
  hf.1.1.comp (Constant.continuous_levi.mul continuous_const)

theorem leviNorm_le_parabolicNorm (f : GA (r + r') E → ℂ) (g : GA (r + r') E) : nj 0 0 (fun m : Levi r r' E => f (levi m * g)) ≤ nP f :=
  le_iSup (fun g => nj 0 0 fun m : Levi r r' E => f (levi m * g)) g

theorem nP_lt_top (hf : IsParabolicAutomorphicFunction f) : nP f < ⊤ := by
  obtain ⟨C, hC⟩ := hf.1.2
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  have hm : MemLp ((boundedDeterminantSet₂ r E 1 ×ˢ boundedDeterminantSet₂ r' E 1).indicator fun _ : Levi r r' E => C) 2 ((vol r E).prod (vol r' E)) := by
    refine memLp_indicator_const _ (isClosed_boundedDeterminantSet₂.measurableSet.prod isClosed_boundedDeterminantSet₂.measurableSet) _ (Or.inr ?_)
    rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top (vol_slab_lt_top 1) (vol_slab_lt_top 1)).ne
  refine (iSup_le fun g => ?_).trans_lt hm.eLpNorm_lt_top
  refine eLpNorm_mono_real (cont_wt (cont_res hf g) 0 0).aestronglyMeasurable fun m => ?_
  rw [norm_mul, norm_mul]
  by_cases h : m ∈ boundedDeterminantSet₂ r E 1 ×ˢ boundedDeterminantSet₂ r' E 1
  · rw [Set.indicator_of_mem h]
    calc _ ≤ 1 * 1 * C := by gcongr; exacts [norm_wt_le _ _, norm_wt_le _ _, hC _]
      _ = C := by ring
  · rw [Set.indicator_of_notMem h]
    rw [Set.mem_prod, mem_boundedDeterminantSet_iff, mem_boundedDeterminantSet_iff, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · rw [norm_wt 0 m.1, sub_zero, max_eq_right (by linarith), zero_mul, zero_mul]
    · rw [norm_wt 0 m.2, sub_zero, max_eq_right (by linarith), mul_zero, zero_mul]

theorem exists_detPos (hr : 1 ≤ r) (j : ℝ) : ∃ x : GA r E, detPos x = j := by
  refine ⟨scale (-j / (r * Module.finrank ℚ E)), ?_⟩
  have h1 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h2 : (Module.finrank ℚ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (degree_ne_zero E)
  rw [detPos_scale]; field_simp

theorem nj_levi_mul_le_nP (hr : 1 ≤ r) (hr' : 1 ≤ r') (hf : IsParabolicAutomorphicFunction f) (κ : GA (r + r') E) (j j' : ℝ) :
    nj j j' (fun m : Levi r r' E => f (levi m * κ)) ≤ nP f := by
  obtain ⟨x, rfl⟩ := exists_detPos (E := E) hr j
  obtain ⟨y, rfl⟩ := exists_detPos (E := E) hr' j'
  have := nj_mul_right (cont_res hf κ) (inv_res hf κ) 0 0 (x, y)
  rw [zero_add, zero_add] at this
  rw [← this]
  simp only [map_mul, mul_assoc]
  exact leviNorm_le_parabolicNorm f _

theorem nP_eq_iSup_nj (hr : 1 ≤ r) (hr' : 1 ≤ r') (hf : IsParabolicAutomorphicFunction f) {Ω : Set (GA (r + r') E)} (hΩ : IsIwasawa Ω) :
    nP f = ⨆ κ ∈ Ω, ⨆ j, ⨆ j', nj j j' fun m : Levi r r' E => f (levi m * κ) := by
  refine le_antisymm (iSup_le fun g => ?_) (iSup₂_le fun κ _ => iSup₂_le (nj_levi_mul_le_nP hr hr' hf κ))
  obtain ⟨x, t, κ, hκ, rfl⟩ := hΩ.2.2.1 g
  refine le_iSup₂_of_le κ hκ (le_iSup₂_of_le (0 + detPos x.1) (0 + detPos x.2) (le_of_eq ?_))
  rw [← nj_mul_right (cont_res hf κ) (inv_res hf κ)]
  congr 1; ext m
  rw [← mul_assoc, ← mul_assoc, ← map_mul, Constant.levi_radical, mul_assoc, hf.2.1]

theorem parabolicAutomorphic_act (hf : IsParabolicAutomorphicFunction f) {k : GA (r + r') E → ℂ} (hk : Integrable k .haar) : IsParabolicAutomorphicFunction (act k f) :=
  ⟨isBoundedContinuous_act hk hf.1, fun t g => by simp only [act, mul_assoc, hf.2.1], fun γ δ g => by simp only [act, mul_assoc, hf.2.2]⟩

theorem nP_act_le (hf : IsParabolicAutomorphicFunction f) {k : GA (r + r') E → ℂ} (hk : Integrable k .haar) :
    nP (act k f) ≤ (∫⁻ x, ‖k x‖ₑ ∂.haar) * nP f := by
  refine iSup_le fun g => ?_
  have hc : Continuous fun p : GA (r + r') E × Levi r r' E => wt 0 p.2.1 * wt 0 p.2.2 * f (levi p.2 * (g * p.1)) :=
    (((continuous_wt 0).comp continuous_snd.fst).mul ((continuous_wt 0).comp continuous_snd.snd)).mul
      (hf.1.1.comp ((Constant.continuous_levi.comp continuous_snd).mul (continuous_const.mul continuous_fst)))
  have := MinkowskiIntegralInequality.eLpNorm_integral_le (μ := (vol r E).prod (vol r' E)) (ν := Measure.haar)
    (F := fun z (m : Levi r r' E) => k z * (wt 0 m.1 * wt 0 m.2 * f (levi m * (g * z)))) (hk.1.comp_fst.mul hc.aestronglyMeasurable)
  refine le_trans (le_of_eq ?_) (this.trans ?_)
  · unfold nj act
    congr 1; ext m
    rw [← integral_const_mul]
    congr 1; ext z; rw [mul_assoc (levi m)]; ring
  · rw [← lintegral_mul_const'' _ hk.1.enorm]
    refine lintegral_mono fun z => le_trans (le_of_eq ?_) (mul_le_mul_right (leviNorm_le_parabolicNorm f (g * z)) _)
    rw [nj, ← eLpNorm_const_smul]; rfl

theorem boundedContinuous_wt {f : GA r E → ℂ} (hf : Bc f) (j : ℝ) : Bc (wt j * f) :=
  ⟨(continuous_wt j).mul hf.1, hf.2.imp fun C hC g => by
    rw [Pi.mul_apply, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (norm_wt_le _ _)).trans (hC g)⟩

theorem parabolicAutomorphic_weight_mul (hf : IsParabolicAutomorphicFunction f) (j : ℝ) : IsParabolicAutomorphicFunction (wt j * f) :=
  ⟨boundedContinuous_wt hf.1 j, fun t g => by simp only [Pi.mul_apply, hf.2.1, wt_left (detPos_radical t)],
    fun γ δ g => by simp only [Pi.mul_apply, hf.2.2]; rw [global_levi, wt_left (detPos_global _)]⟩

theorem nP_wt_mul_le (hf : IsParabolicAutomorphicFunction f) (j : ℝ) : nP (wt j * f) ≤ nP f := by
  refine iSup_mono fun g => eLpNorm_mono (cont_wt (cont_res (parabolicAutomorphic_weight_mul hf j) g) 0 0).aestronglyMeasurable fun m => ?_
  simp only [Pi.mul_apply, norm_mul]
  gcongr
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_wt_le _ _)

theorem exists_nbhd : ∃ V : Set (GA r E), IsCompact V ∧ Measure.haar V ≠ 0 ∧ ∀ x ∈ V, 1 ≤ 2 * ‖wt 0 x‖ := by
  have : {x : GA r E | |detPos x| < 1 / 2} ∈ 𝓝 1 :=
    continuous_detPos.abs.continuousAt.eventually_lt_const (by simp [detPos_one])
  obtain ⟨V, h1, h2, h3⟩ := local_compact_nhds this
  refine ⟨V, h3, (Measure.measure_pos_of_mem_nhds _ h1).ne', fun x hx => ?_⟩
  have : |detPos x| < 1 / 2 := h2 hx
  rw [norm_wt, sub_zero]; linarith [le_max_left (1 - |detPos x|) 0]

theorem local_bound {V : Set (GA r E)} {V' : Set (GA r' E)} (hV : IsCompact V) (hV' : IsCompact V') : ∃ B ≠ (⊤ : ℝ≥0∞),
    ∀ G : Levi r r' E → ℂ, Continuous G → Inv G →
      ∫⁻ m, ‖G m‖ₑ ∂(Measure.haar.restrict V).prod (Measure.haar.restrict V') ≤ B * eLpNorm G 2 ((vol r E).prod (vol r' E)) := by
  obtain ⟨N, hN⟩ := Spectral.map_point_le hV
  obtain ⟨N', hN'⟩ := Spectral.map_point_le hV'
  set μ := ((Measure.haar : Measure (GA r E)).restrict V).prod ((Measure.haar : Measure (GA r' E)).restrict V') with hμ
  have hfin : μ Set.univ ≠ ⊤ := by
    rw [hμ, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    exact (ENNReal.mul_lt_top hV.measure_lt_top hV'.measure_lt_top).ne
  have hm : Measurable (Prod.map (Spectral.point : GA r E → _) (Spectral.point : GA r' E → _)) :=
    Spectral.measurable_point.prodMap Spectral.measurable_point
  have hle : μ.map (Prod.map Spectral.point Spectral.point) ≤ ((N : ℝ≥0∞) * N') • (vol r E).prod (vol r' E) := by
    rw [hμ, ← Measure.map_prod_map _ _ Spectral.measurable_point Spectral.measurable_point, mul_smul,
      ← Measure.prod_smul_right, ← Measure.prod_smul_left]
    exact Measure.prod_mono hN hN'
  refine ⟨μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) * ((N : ℝ≥0∞) * N') ^ (1 / 2 : ℝ≥0∞).toReal,
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (ENNReal.mul_ne_top (by simp) (by simp))), fun G hc hG => ?_⟩
  rw [← eLpNorm_one_eq_lintegral_enorm hc.aestronglyMeasurable, mul_assoc, mul_comm]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := 2) (by norm_num) hc.aestronglyMeasurable).trans ?_
  gcongr
  have e : G = G ∘ Prod.map Spectral.point Spectral.point := funext fun m => (hG.point m).symm
  calc eLpNorm G 2 μ = eLpNorm G 2 (μ.map (Prod.map Spectral.point Spectral.point)) := by
        rw [eLpNorm_map_measure hc.aestronglyMeasurable hm.aemeasurable, ← e]
    _ ≤ _ := eLpNorm_le_of_measure_le_smul hle

theorem compact_bound {Ω : Set (GA (r + r') E)} (hΩ : IsCompact Ω) :
    ∃ C : NNReal, ∀ f, IsParabolicAutomorphicFunction f → ∫⁻ g in Ω, ‖f g‖ₑ ∂.haar ≤ C * nP f := by
  obtain ⟨V, hV, h0, hw⟩ := exists_nbhd (r := r) (E := E)
  obtain ⟨V', hV', h0', hw'⟩ := exists_nbhd (r := r') (E := E)
  obtain ⟨B, hB, H⟩ := local_bound hV hV'
  set μ := ((Measure.haar : Measure (GA r E)).restrict V).prod ((Measure.haar : Measure (GA r' E)).restrict V') with hμ
  have hu : μ Set.univ = Measure.haar V * Measure.haar V' := by
    rw [hμ, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
  have hu0 : μ Set.univ ≠ 0 := hu ▸ mul_ne_zero h0 h0'
  have hu1 : μ Set.univ ≠ ⊤ := hu ▸ (ENNReal.mul_lt_top hV.measure_lt_top hV'.measure_lt_top).ne
  have hae : ∀ᵐ m ∂μ, m ∈ V ×ˢ V' := by
    rw [hμ, Measure.prod_restrict]; exact ae_restrict_mem (hV.measurableSet.prod hV'.measurableSet)
  obtain ⟨Ω', hΩ', hs⟩ : ∃ Ω' : Set (GA (r + r') E), IsCompact Ω' ∧ ∀ m ∈ V ×ˢ V', ∀ g, levi m * g ∈ Ω → g ∈ Ω' :=
    ⟨_, ((hV.prod hV').image Constant.continuous_levi).inv.mul hΩ, fun m hm g hg =>
      ⟨(levi m)⁻¹, Set.inv_mem_inv.2 ⟨m, hm, rfl⟩, _, hg, inv_mul_cancel_left _ _⟩⟩
  have hC : (μ Set.univ)⁻¹ * (4 * B * Measure.haar Ω') ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hu0) (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hB) hΩ'.measure_lt_top.ne)
  refine ⟨((μ Set.univ)⁻¹ * (4 * B * Measure.haar Ω')).toNNReal, fun f hf => ?_⟩
  rw [ENNReal.coe_toNNReal hC, mul_assoc, ← ENNReal.mul_le_iff_le_inv hu0 hu1, mul_comm, ← lintegral_const]
  have hc : Measurable fun p : Levi r r' E × GA (r + r') E => ‖f (levi p.1 * p.2)‖ₑ :=
    (hf.1.1.comp ((Constant.continuous_levi.comp continuous_fst).mul continuous_snd)).measurable.enorm
  calc _ ≤ ∫⁻ m, ∫⁻ g in Ω', ‖f (levi m * g)‖ₑ ∂.haar ∂μ := by
        refine lintegral_mono_ae (hae.mono fun m hm => ?_)
        rw [← lintegral_indicator hΩ.measurableSet, ← lintegral_indicator hΩ'.measurableSet,
          ← lintegral_mul_left_eq_self _ (levi m : GA (r + r') E)]
        refine lintegral_mono fun g => ?_
        by_cases hg : levi m * g ∈ Ω
        · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (hs m hm g hg)]
        · rw [Set.indicator_of_notMem hg]; exact bot_le
    _ = ∫⁻ g in Ω', ∫⁻ m, ‖f (levi m * g)‖ₑ ∂μ ∂.haar := lintegral_lintegral_swap hc.aemeasurable
    _ ≤ ∫⁻ g in Ω', 4 * B * nP f ∂.haar := by
        refine lintegral_mono fun g => ?_
        have h1 := (H _ (cont_wt (cont_res hf g) 0 0) ((inv_res hf g).wt 0 0)).trans (mul_le_mul_right (leviNorm_le_parabolicNorm f g) B)
        refine le_trans ?_ ((mul_le_mul_right h1 4).trans_eq (mul_assoc _ _ _).symm)
        rw [← lintegral_const_mul' _ _ (by simp)]
        refine lintegral_mono_ae (hae.mono fun m hm => ?_)
        have e4 : (4 : ℝ≥0∞) = ‖(4 : ℂ)‖ₑ := by rw [← ofReal_norm_eq_enorm, Complex.norm_ofNat, ENNReal.ofReal_ofNat]
        rw [e4, ← enorm_mul, enorm_le_iff_norm_le, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
        have := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le (hw _ hm.1) (hw' _ hm.2)) (norm_nonneg (f (levi m * g)))
        linarith
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]; ring

theorem isBoundedContinuous_constantTerm {f : GA n E → ℂ} (hf : Bc f) (j : ℕ) : Bc (Spectral.constant j f) := by
  obtain ⟨hc, C, hC⟩ := hf
  refine ⟨continuous_of_dominated (bound := fun _ => C)
    (fun g => (hc.comp (continuous_unipotent.mul continuous_const)).aestronglyMeasurable) (fun g => .of_forall fun x => hC _)
    (integrable_const C) (.of_forall fun x => hc.comp (continuous_const.mul continuous_id)), C, fun g => ?_⟩
  simpa [Spectral.constant] using norm_integral_le_of_norm_le_const (μ := box n E) (f := fun x => f (unipotent j x * g)) (.of_forall fun x => hC _)

theorem radical_inj {x y : Rad r r' E} (h : radical x = radical y) : x = y := by
  have := congrArg Units.val h
  rw [Constant.coe_radical, Constant.coe_radical, Constant.blocks_inj] at this
  ext1 p
  exact congrFun (congrFun this.2.1 p.1) p.2

theorem smul_rat (γ : GL (Fin r) E) (δ : GL (Fin r') E) (v : Fin r × Fin r' → E) :
    ((global γ, global δ) : Levi r r' E) • (rat v : Rad r r' E) = rat ((γ, δ) • v) := by
  refine radical_inj (mul_right_cancel (b := levi (global γ, global δ)) ?_)
  rw [← Constant.levi_radical, global_levi, ← Constant.global_radical, ← Constant.global_radical, ← map_mul, ← map_mul,
    Constant.levi_radical]

theorem parabolicAutomorphic_constantTerm (hf : Aut f) : IsParabolicAutomorphicFunction (Spectral.constant r f) := by
  have e (g) : Spectral.constant r f g = Constant.const f g := Constant.integral_box hf.1.1.measurable g
  refine ⟨isBoundedContinuous_constantTerm hf.1 r, fun t g => by rw [e, e, Constant.const_radical hf.2], fun γ δ g => ?_⟩
  set m : Levi r r' E := (global γ, global δ) with hm
  have hp : MeasurePreserving (Homeomorph.smul (α := Rad r r' E) m).toMeasurableEquiv volume volume :=
    ⟨(Homeomorph.smul (α := Rad r r' E) m).toMeasurableEquiv.measurable, by
      have := Constant.map_levi_smul m
      rw [hm, Constant.rho_global, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_smul] at this
      exact this⟩
  have := integral_cell_equiv _ hp (MulAction.toPerm (γ, δ)) (fun v x => by
      show m • (rat v + x : Rad r r' E) = rat ((γ, δ) • v) + m • x
      rw [smul_add, hm, smul_rat]) (f := fun x => f (radical x * (levi m * g))) fun v x => by
    rw [Constant.radical_add, ← Constant.global_radical, mul_assoc, hf.2]
  rw [e, e, Constant.const, Constant.const, ← this]
  congr 1; ext x
  show f (radical (m • x) * (levi m * g)) = _
  rw [← mul_assoc, ← Constant.levi_radical, hm, global_levi, mul_assoc, hf.2]

theorem constant_wt (f : GA n E → ℂ) (i : ℕ) (j : ℝ) : Spectral.constant i (wt j * f) = wt j * Spectral.constant i f := by
  ext g
  simp only [Spectral.constant, Pi.mul_apply, wt_left (Spectral.detPos_unipotent _), integral_const_mul]

theorem constant_act {f k : GA n E → ℂ} (hf : Bc f) (hk : Integrable k .haar) (i : ℕ) :
    Spectral.constant i (act k f) = act k (Spectral.constant i f) := by
  ext g
  obtain ⟨hc, C, hC⟩ := hf
  have hi : Integrable (fun p : (Fin n → Fin n → Adele E) × GA n E => k p.2 * f (unipotent i p.1 * (g * p.2))) ((box n E).prod .haar) :=
    (hk.comp_snd _).mul_bdd (c := C)
      (hc.comp ((continuous_unipotent.comp continuous_fst).mul (continuous_const.mul continuous_snd))).aestronglyMeasurable
      (.of_forall fun _ => hC _)
  simp only [Spectral.constant, act, mul_assoc, ← integral_const_mul]
  exact integral_integral_swap (f := fun x y => k y * f (unipotent i x * (g * y))) hi

end InvariantWeightNorm
open InvariantWeightNorm in
theorem s_norm : St_norm E := fun _ hr _ hr' =>
  ⟨fun _ hf => ⟨nP_lt_top hf, fun _ => nP_eq_iSup_nj hr hr' hf, fun _ hk => ⟨parabolicAutomorphic_act hf hk, nP_act_le hf hk⟩, fun j => ⟨parabolicAutomorphic_weight_mul hf j, nP_wt_mul_le hf j⟩⟩,
    fun _ => compact_bound, fun f hf => ⟨parabolicAutomorphic_constantTerm hf, constant_wt f _, fun _ hk => constant_act hf.1 hk _⟩⟩

end GeneralLinearForms.Arcs
