import Gln.GaussianModel.AllRanks.Ball.Gap.Characters
import Gln.GaussianModel.AllRanks.Ball.Radii

noncomputable section
namespace Grand.Ball.Gap
open MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false

variable {G Q : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [T2Space Q] {π : G →+ Q} {m : Measure G} {F E : G → ℝ}

theorem haarOn_map {H : AddSubgroup G} (c : IsClosed (H : Set G)) (ν : Measure H) [ν.IsAddHaarMeasure] : IsHaarOn H (ν.map Subtype.val) := by
  have e : MeasurableEmbedding (Subtype.val : H → G) := c.isClosedEmbedding_subtypeVal.measurableEmbedding
  refine ⟨c, ⟨fun K k => ?_⟩, (Measure.map_ne_zero_iff e.measurable.aemeasurable).2 (NeZero.ne ν), e.ae_map_iff.2 (.of_forall (·.2)), fun u h => ?_⟩
  · rw [e.map_apply]; exact (c.isClosedEmbedding_subtypeVal.isCompact_preimage k).measure_lt_top (μ := ν)
  · conv_rhs => rw [← map_add_left_eq_self ν ⟨u, h⟩, Measure.map_map e.measurable (by fun_prop)]
    exact Measure.map_map (by fun_prop) e.measurable

open Classical in
def push (π : G →+ Q) (m : Measure G) (F : G → ℝ) (y : Q) : ℝ := if h : ∃ z, π z = y then ∫ w, F (h.choose + w) ∂m else 0

theorem push_out {y} (h : ¬∃ z, π z = y) : push π m F y = 0 := by simp only [push, h, dite_false]
theorem push_nonneg (p : ∀ z, 0 ≤ F z) (y) : 0 ≤ push π m F y := by unfold push; split_ifs; exacts [integral_nonneg fun _ => p _, le_rfl]
theorem push_smul (c : NNReal) (y) : push π (c • m) F y = c * push π m F y := by unfold push; split_ifs <;> simp [NNReal.smul_def]

def Bounded (m : Measure G) (F : G → ℝ) : Prop := ∃ C, 0 ≤ C ∧ ∀ z, Integrable (fun w => F (z + w)) m ∧ ∫ w, ‖F (z + w)‖ ∂m ≤ C

theorem swap_compact [MeasurableSpace Q] [BorelSpace Q] (μ : Measure G) (ν : Measure Q) [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    {f : Q → ℝ} {p : G → Q} (a : Continuous F) (b : HasCompactSupport F) (c : Continuous f) (d : HasCompactSupport f) (e : Continuous p) :
    ∫ z, F z * ∫ y, f (p z + y) ∂ν ∂μ = ∫ y, ∫ z, F z * f (p z + y) ∂μ ∂ν := by
  simp only [← integral_const_mul]
  refine integral_integral_swap_of_hasCompactSupport (by fun_prop) (.intro (K := (fun x : G × Q => (x.1, x.2 - p x.1)) '' tsupport F ×ˢ tsupport f)
    ((IsCompact.prod b d).image (by fun_prop)) fun ⟨z, y⟩ => not_imp_comm.1 fun n => ?_)
  exact ⟨(z, p z + y), ⟨subset_tsupport _ (left_ne_zero_of_mul n), subset_tsupport _ (right_ne_zero_of_mul n)⟩, by simp⟩

section
variable (h : IsHaarOn π.ker m)
include h

theorem push_apply (z) : push π m F (π z) = ∫ w, F (z + w) ∂m := by
  have e : ∃ x, π x = π z := ⟨z, rfl⟩
  conv_rhs => rw [← h.map_add (e.choose - z) (by simp [e.choose_spec]), (measurableEmbedding_addLeft _).integral_map]
  simp [push, ← add_assoc]

theorem ae_fibre (z) : ∀ᵐ w ∂m, π (z + w) = π z := h.ae_mem.mono fun w h => by simpa using h

theorem push_ne_zero {y} (n : push π m F y ≠ 0) : ∃ z, F z ≠ 0 ∧ π z = y := by
  obtain ⟨z, rfl⟩ := not_imp_comm.1 push_out n
  rw [push_apply h] at n
  obtain ⟨w, e⟩ := ((frequently_ae_ne_zero_of_integral_ne_zero n).and_eventually (ae_fibre h z)).exists
  exact ⟨_, e⟩

theorem Bounded.push_le (b : Bounded m E) : ∃ C, ∀ F y, ∀ a ≥ 0, (∀ z, π z = y → |F z| ≤ a * |E z|) → |push π m F y| ≤ a * C := by
  obtain ⟨C, p, b⟩ := b
  refine ⟨C, fun F y a q l => ?_⟩
  obtain ⟨z, rfl⟩ | n := em (∃ z, π z = y)
  · rw [push_apply h]
    refine (norm_integral_le_of_norm_le (G := ℝ) ((b z).1.norm.const_mul a) ((ae_fibre h z).mono fun w e => l _ e)).trans ?_
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (b z).2 q
  · rw [push_out n, abs_zero]; positivity

theorem bounded_of_le (μ : Measure G) [μ.IsAddHaarMeasure] (c : Continuous F) (d : Continuous E) (i : Integrable E μ)
    (l : ∀ᶠ v in 𝓝 0, ∀ z, ‖F (z + v)‖ ≤ ‖E z‖) : Bounded m F := by
  have := h.finite
  obtain ⟨K, u, s, k⟩ := local_compact_nhds l
  have k' := (k.prod k).image continuous_sub
  generalize e : (fun p : G × G => p.1 - p.2) '' K ×ˢ K = K' at k'
  have a (z) : m ((z + ·) ⁻¹' K) ≤ m K' := by
    by_cases n : m ((z + ·) ⁻¹' K) = 0
    · simp [n]
    obtain ⟨w, a, b⟩ := ((frequently_ae_iff.2 n).and_eventually h.ae_mem).exists
    conv_lhs => rw [← h.map_add w b, (measurableEmbedding_addLeft _).map_apply]
    exact measure_mono fun x m => e ▸ ⟨(z + (w + x), z + w), ⟨m, a⟩, by simp⟩
  have ind : Measurable (K.indicator (1 : G → ENNReal)) := measurable_one.indicator k.measurableSet
  have pos := (μ.measure_pos_of_mem_nhds u).ne'
  have b (z) : ∫⁻ w, ‖F (z + w)‖ₑ ∂m ≤ (∫⁻ x, ‖E x‖ₑ ∂μ) * m K' / μ K := (ENNReal.le_div_iff_mul_le (.inl pos) (.inl k.measure_ne_top)).2 <| calc
    _ = ∫⁻ w, ∫⁻ x, ‖F (z + w)‖ₑ * K.indicator 1 (z + w - x) ∂μ ∂m := by
      simp only [lintegral_const_mul' _ _ enorm_ne_top, lintegral_sub_left_eq_self (K.indicator 1), lintegral_indicator_one k.measurableSet,
        lintegral_mul_const' _ _ k.measure_ne_top]
    _ ≤ ∫⁻ w, ∫⁻ x, ‖E x‖ₑ * K.indicator 1 (z + w - x) ∂μ ∂m := lintegral_mono fun w => lintegral_mono fun x => by
      by_cases m : z + w - x ∈ K
      · simpa [m, enorm_le_iff_norm_le] using s m x
      · simp [m]
    _ ≤ _ := by
      rw [lintegral_lintegral_swap (by fun_prop), ← lintegral_mul_const' _ _ k'.measure_ne_top]
      refine lintegral_mono fun x => ?_
      grw [lintegral_const_mul' _ _ enorm_ne_top, ← a (z - x), ← lintegral_indicator_one (k.measurableSet.preimage (by fun_prop))]
      simp only [add_sub_right_comm]; rfl
  have fin := ENNReal.div_ne_top (ENNReal.mul_ne_top i.2.ne (k'.measure_ne_top (μ := m))) pos
  exact ⟨_, ENNReal.toReal_nonneg, fun z => ⟨⟨by fun_prop, (b z).trans_lt fin.lt_top⟩,
    (integral_norm_eq_lintegral_enorm (by fun_prop)).trans_le (ENNReal.toReal_mono fin (b z))⟩⟩

variable (o : IsOpenMap π)
include o

theorem continuous_push (c : Continuous fun z => ∫ w, F (z + w) ∂m) : Continuous (push π m F) := continuous_iff_continuousAt.2 fun y => by
  obtain ⟨z, rfl⟩ | n := em (∃ z, π z = y)
  · exact Tendsto.mono_left (tendsto_map' (by simpa only [Function.comp_def, push_apply h] using c.tendsto z)) (o.nhds_le z)
  · exact EventuallyEq.continuousAt (mem_of_superset ((π.range.isClosed_of_isOpen o.isOpen_range).compl_mem_nhds n) fun _ => push_out)

theorem continuous_push_of_le (c : Continuous F) (b : Bounded m E) (l : ∀ᶠ v in 𝓝 0, ∀ z, ‖F (z + v)‖ ≤ ‖E z‖) : Continuous (push π m F) :=
  continuous_push h o <| continuous_iff_continuousAt.2 fun z => continuousAt_of_dominated (.of_forall fun _ => by fun_prop)
    ((((continuous_sub_right z).tendsto' z 0 (sub_self z)).eventually l).mono fun x h => .of_forall fun w => by convert h (z + w) using 3; abel)
    (b.choose_spec.2 z).1.norm (.of_forall fun _ => by fun_prop)

theorem push_compact (p : Continuous π) (c : Continuous F) (k : HasCompactSupport F) : Continuous (push π m F) ∧ HasCompactSupport (push π m F) := by
  have := h.finite
  refine ⟨continuous_push h o ?_, .intro (k.image p) fun y => not_imp_comm.1 fun n => image_mono (subset_tsupport F) (push_ne_zero h n)⟩
  simpa [Function.comp_def] using (continuous_integral_apply_neg_add (μ := m) (c.comp continuous_neg) (k.comp_homeomorph (.neg G))).comp continuous_neg

end

variable [MeasurableSpace Q] [BorelSpace Q] (μ : Measure G) (ρ : Measure Q) [μ.IsAddHaarMeasure] [ρ.IsAddHaarMeasure] (p : Continuous π) (o : IsOpenMap π)
include p o

theorem exists_weil : ∃ ν : Measure π.ker, ν.IsAddHaarMeasure ∧
    ∀ F, Continuous F → HasCompactSupport F → ∫ y, push π (ν.map Subtype.val) F y ∂ρ = ∫ z, F z ∂μ := by
  have cl : IsClosed (π.ker : Set G) := isClosed_singleton.preimage p
  have : LocallyCompactSpace π.ker := cl.locallyCompactSpace
  have h := haarOn_map cl .addHaar
  generalize e : (Measure.addHaar (G := π.ker)).map Subtype.val = m at h
  have := h.finite
  obtain ⟨k, c, pos, one, -⟩ := exists_bump (x := (0 : G)) univ_mem
  have a {F E} (a : Continuous F) (b : HasCompactSupport F) (c : Continuous E) (d : HasCompactSupport E) :
      (∫ z, F z ∂μ) * ∫ y, push π m E y ∂ρ = ∫ y, push π m (fun x => ∫ z, F z * E (x - z) ∂μ) y ∂ρ := by
    have := swap_compact μ ρ a b (push_compact h o p c d).1 (push_compact h o p c d).2 p.fun_neg
    simp only [integral_add_left_eq_self, integral_mul_const] at this
    rw [this]; congr 1; ext y
    obtain ⟨x, rfl⟩ | n := em (∃ z, π z = y)
    · simp only [← map_neg, ← map_add, push_apply h]
      rw [swap_compact μ m a b c d (by fun_prop)]; simp only [add_assoc]; simp only [neg_add_eq_sub]
    · have (z : G) : push π m E (-π z + y) = 0 := push_out fun ⟨x, e⟩ => n ⟨z + x, by simp [e]⟩
      simp [this, push_out n]
  have x : 0 < ∫ z, k z ∂μ := k.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) c pos (by simp [one])
  have y : 0 < ∫ y, push π m k y ∂ρ := by
    obtain ⟨u, v⟩ := push_compact h o p k.continuous c
    refine u.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := π 0) v (push_nonneg pos) (ne_of_gt ?_)
    rw [push_apply h, ← e, integral_map (by fun_prop) (by fun_prop)]
    simpa using (k.continuous.comp continuous_subtype_val).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := Measure.addHaar (G := π.ker)) (x := 0)
      (c.comp_isClosedEmbedding cl.isClosedEmbedding_subtypeVal) (fun _ => pos _) (by simp [one])
  obtain ⟨r, er⟩ : ∃ r : NNReal, r = (∫ z, k z ∂μ) / ∫ y, push π m k y ∂ρ := ⟨⟨_, (div_pos x y).le⟩, rfl⟩
  refine ⟨r • .addHaar, .nnreal_smul _ (NNReal.coe_ne_zero.1 (er ▸ (div_pos x y).ne')), fun F u v => ?_⟩
  rw [Measure.map_smul _ measurable_subtype_coe.aemeasurable]
  simp only [e, push_smul, integral_const_mul]
  rw [er, div_mul_eq_mul_div, div_eq_iff y.ne', a k.continuous c u v, a u v k.continuous c]
  congr! 4 with y x
  rw [← integral_sub_left_eq_self _ μ x]; simp [mul_comm]

theorem weil (h : IsHaarOn π.ker m) (w : ∀ F, Continuous F → HasCompactSupport F → ∫ y, push π m F y ∂ρ = ∫ z, F z ∂μ) (c : Continuous F) (b : Bounded m F)
    {g : C(Q, ℝ)} (k : HasCompactSupport g) (i : Integrable (fun z => g (π z) * F z) μ) : ∫ y, g y * push π m F y ∂ρ = ∫ z, g (π z) * F z ∂μ := by
  choose χ one _ cpt le using fun k => exists_continuous_one_zero_of_isCompact (isCompact_compactCovering G k) isClosed_empty (by simp)
  have le (k z) (a : ℝ) : ‖χ k z * a‖ ≤ ‖a‖ := by rw [norm_mul, Real.norm_of_nonneg (le k z).1]; exact mul_le_of_le_one_left (norm_nonneg _) (le k z).2
  have lim (z) (a : ℝ) : Tendsto (fun k => χ k z * a) atTop (𝓝 a) := (exists_mem_compactCovering z).elim fun k m =>
    tendsto_atTop_of_eventually_const (i₀ := k) fun i l => by simp [one i (compactCovering_subset G l m)]
  obtain ⟨C, bd⟩ := b.push_le h
  have con (k) : Continuous fun z => χ k z * (g (π z) * F z) := by fun_prop
  refine tendsto_nhds_unique (Tendsto.congr (fun k => w _ (con k) (cpt k).mul_right) ?_)
    (tendsto_integral_of_dominated_convergence _ (fun k => (con k).aestronglyMeasurable) i.norm (fun k => .of_forall fun z => le k z _) (.of_forall fun z => lim z _))
  refine tendsto_integral_of_dominated_convergence _ (fun k => (push_compact h o p (con k) (cpt k).mul_right).1.aestronglyMeasurable)
    ((g.continuous.integrable_of_hasCompactSupport k).norm.mul_const C)
    (fun k => .of_forall fun y => bd _ y _ (norm_nonneg _) fun z e => (le k z _).trans (by simp [e])) (.of_forall fun y => ?_)
  obtain ⟨z, rfl⟩ | n := em (∃ z, π z = y)
  · simp only [push_apply h, ← integral_const_mul]
    exact tendsto_integral_of_dominated_convergence _ (fun k => by fun_prop) ((b.choose_spec.2 z).1.const_mul (g (π z))).norm
      (fun k => (ae_fibre h z).mono fun w e => e ▸ le k _ _) ((ae_fibre h z).mono fun w e => e ▸ lim _ _)
  · simp [push_out n]

end Grand.Ball.Gap
