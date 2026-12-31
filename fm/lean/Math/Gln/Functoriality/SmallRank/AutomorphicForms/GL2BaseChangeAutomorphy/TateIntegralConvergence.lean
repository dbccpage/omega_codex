import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.SchwartzBruhatPureTensors
import Gln.ForMathlib.Compatibility.MemLp
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.TateIntegralConvergence
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
variable {K : Type} [Field K] [NumberField K]
abbrev InfiniteAndFinsetPlaces (T : Finset (Pl K)) := (RP K ⊕ CP K) ⊕ {w // w ∈ T}
variable {T : Finset (Pl K)}
def lv (T : Finset (Pl K)) : InfiniteAndFinsetPlaces T → IdeleGroup₃ K → ℝ
  | .inl (.inl w), x => |(x.1.1 w : ℝ)|
  | .inl (.inr w), x => ‖(x.1.2 w : ℂ)‖
  | .inr w, x => ‖ev w.1 x.2.val‖
def rr (T : Finset (Pl K)) : InfiniteAndFinsetPlaces T → ℝ
  | .inl _ => 2
  | .inr w => SymplecticTransfer.qv w.1
def pp (T : Finset (Pl K)) : InfiniteAndFinsetPlaces T → IdeleGroup₃ K
  | .inl (.inl w) => ((Pi.mulSingle w (Units.mk0 2 two_ne_zero), 1), 1)
  | .inl (.inr w) => ((1, Pi.mulSingle w (Units.mk0 2 two_ne_zero)), 1)
  | .inr w => localIdeleEmbedding₂ w.1 (SymplecticTransfer.unif w.1)⁻¹
theorem localAbs_mul (v : InfiniteAndFinsetPlaces T) (x y : IdeleGroup₃ K) : lv T v (x * y) = lv T v x * lv T v y := by
  rcases v with (w | w) | w
  · simp [lv, abs_mul]
  · simp [lv]
  · simp [lv]
theorem localAbs_one (v : InfiniteAndFinsetPlaces T) : lv T v (1 : IdeleGroup₃ K) = 1 := by
  rcases v with (w | w) | w <;> simp [lv]
theorem localAbs_pos₂ (v : InfiniteAndFinsetPlaces T) (x : IdeleGroup₃ K) : 0 < lv T v x := by
  rcases v with (w | w) | w
  · simp [lv]
  · simp [lv]
  · have := nrm_mul_inv x.2 w.1
    refine lt_of_le_of_ne (norm_nonneg _) fun e => ?_
    simp only [lv] at e
    rw [← e, zero_mul] at this; exact zero_ne_one this
theorem continuous_localAbs (v : InfiniteAndFinsetPlaces T) : Continuous (lv T v : IdeleGroup₃ K → ℝ) := by
  rcases v with (w | w) | w
  · exact (Units.continuous_val.comp ((continuous_apply w).comp continuous_fst.fst)).abs
  · exact (Units.continuous_val.comp ((continuous_apply w).comp continuous_fst.snd)).norm
  · exact ((ev_cont w.1).comp (Units.continuous_val.comp continuous_snd)).norm
def lvMonoidHom (v : InfiniteAndFinsetPlaces T) : IdeleGroup₃ K →* ℝ := ⟨⟨lv T v, localAbs_one v⟩, localAbs_mul v⟩
theorem localAbs_inv (v : InfiniteAndFinsetPlaces T) (x : IdeleGroup₃ K) : lv T v x⁻¹ = (lv T v x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← localAbs_mul, inv_mul_cancel, localAbs_one]
theorem localAbs_zpow (v : InfiniteAndFinsetPlaces T) (x : IdeleGroup₃ K) (n : ℤ) : lv T v (x ^ n) = lv T v x ^ n :=
  map_zpow' (lvMonoidHom v) (fun a => localAbs_inv v a) x n
theorem one_lt_rr (v : InfiniteAndFinsetPlaces T) : 1 < rr T v := by
  rcases v with w | w
  · simp [rr]
  · exact SymplecticTransfer.one_lt_residueCard₇ w.1
theorem eval_localIdele_of_ne₂ (v w : Pl K) (x : (Fv K v)ˣ) (h : w ≠ v) : ev w (localIdeleEmbedding₂ v x).2.val = 1 := by
  show ev w (upd v 1 x.val) = 1
  rw [ev_update_ne h, map_one]
theorem eval_localIdele_self₂ (v : Pl K) (x : (Fv K v)ˣ) : ev v (localIdeleEmbedding₂ v x).2.val = x.val := ev_update_self v 1 x.val
theorem lv_pp_self_eq_rr (v : InfiniteAndFinsetPlaces T) : lv T v (pp T v) = rr T v := by
  rcases v with (w | w) | w
  · simp [lv, pp, rr]
  · simp [lv, pp, rr]
  · simp only [lv, pp, rr, eval_localIdele_self₂, Units.val_inv_eq_inv_val, norm_inv, SymplecticTransfer.norm_unif, inv_inv]
theorem lv_pp_eq_one_of_ne {u v : InfiniteAndFinsetPlaces T} (h : u ≠ v) : lv T u (pp T v) = 1 := by
  rcases v with (w | w) | w <;> rcases u with (w' | w') | w'
  · have : w' ≠ w := fun e => h (by rw [e])
    simp [lv, pp, this]
  · simp [lv, pp]
  · simp [lv, pp]
  · simp [lv, pp]
  · have : w' ≠ w := fun e => h (by rw [e])
    simp [lv, pp, this]
  · simp [lv, pp]
  · simp [lv, pp, localIdeleEmbedding₂]
  · simp [lv, pp, localIdeleEmbedding₂]
  · have : w'.1 ≠ w.1 := fun e => h (by rw [Subtype.ext e])
    simp [lv, pp, eval_localIdele_of_ne₂ _ _ _ this]
theorem mul_mem_idelesUnitOutside {x y : IdeleGroup₃ K} (hx : x ∈ IdelesUnitOutside T) (hy : y ∈ IdelesUnitOutside T) : x * y ∈ IdelesUnitOutside T := fun w hw => by
  have := hx w hw
  have := hy w hw
  simp_all
theorem inv_mem_idelesUnitOutside {x : IdeleGroup₃ K} (hx : x ∈ IdelesUnitOutside T) : x⁻¹ ∈ IdelesUnitOutside T := fun w hw => by
  have := nrm_mul_inv x.2 w
  rw [hx w hw, one_mul] at this; exact this
theorem one_mem_idelesUnitOutside : (1 : IdeleGroup₃ K) ∈ IdelesUnitOutside T := fun w hw => by simp
def UTs (T : Finset (Pl K)) : Subgroup (IdeleGroup₃ K) where
  carrier := IdelesUnitOutside T
  mul_mem' := mul_mem_idelesUnitOutside
  one_mem' := one_mem_idelesUnitOutside
  inv_mem' := inv_mem_idelesUnitOutside
theorem pp_mem_UT (v : InfiniteAndFinsetPlaces T) : pp T v ∈ IdelesUnitOutside T := fun w hw => by
  rcases v with (u | u) | u
  · simp [pp]
  · simp [pp]
  · have : w ≠ u.1 := fun e => hw (e ▸ u.2)
    simp [pp, eval_localIdele_of_ne₂ _ _ _ this]
theorem isClosed_UT : IsClosed (IdelesUnitOutside T : Set (IdeleGroup₃ K)) := by
  have : (IdelesUnitOutside T : Set (IdeleGroup₃ K)) = ⋂ w, ⋂ (_ : w ∉ T), {x | ‖ev w x.2.val‖ = 1} := by ext; simp [IdelesUnitOutside]
  rw [this]
  exact isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_eq
    ((ev_cont w).comp (Units.continuous_val.comp continuous_snd)).norm continuous_const
def ShellsOutside (T : Finset (Pl K)) (P : Finset (InfiniteAndFinsetPlaces T)) : Set (IdeleGroup₃ K) := {x | x ∈ IdelesUnitOutside T ∧ ∀ v, v ∉ P → 1 ≤ lv T v x ∧ lv T v x < rr T v}
theorem measurableSet_Qs (P : Finset (InfiniteAndFinsetPlaces T)) : MeasurableSet (ShellsOutside T P) := by
  have : ShellsOutside T P = IdelesUnitOutside T ∩ ⋂ v, ⋂ (_ : v ∉ P), ({x | 1 ≤ lv T v x} ∩ {x | lv T v x < rr T v}) := by
    ext x; simp only [ShellsOutside, mem_inter_iff, mem_iInter, mem_setOf_eq]
  rw [this]
  refine isClosed_UT.measurableSet.inter (MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ => ?_)
  exact (isClosed_le continuous_const (continuous_localAbs v)).measurableSet.inter
    (isOpen_lt (continuous_localAbs v) continuous_const).measurableSet
theorem ind (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] (w : InfiniteAndFinsetPlaces T → ℝ → ℝ≥0∞) (b : InfiniteAndFinsetPlaces T → ℤ → ℝ≥0∞) (hw : ∀ v, Measurable (w v))
    (hb : ∀ v n t, t ∈ Ico (rr T v ^ n) (rr T v ^ (n + 1)) → w v t ≤ b v n) (P : Finset (InfiniteAndFinsetPlaces T)) :
    ∫⁻ x in ShellsOutside T P, ∏ u ∈ P, w u (lv T u x) ∂m ≤ m (ShellsOutside T ∅) * ∏ u ∈ P, ∑' n, b u n := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert v P hv ih =>
    set W : IdeleGroup₃ K → ℝ≥0∞ := fun x => ∏ u ∈ P, w u (lv T u x) with hW
    have Wm : Measurable W := Finset.measurable_prod _ fun u _ => (hw u).comp (continuous_localAbs u).measurable
    set f : IdeleGroup₃ K → ℝ≥0∞ := fun x => w v (lv T v x) * W x with hf
    have fm : Measurable f := ((hw v).comp (continuous_localAbs v).measurable).mul Wm
    let C : ℤ → Set (IdeleGroup₃ K) := fun n => {x | pp T v ^ (-n) * x ∈ ShellsOutside T P}
    have Cm : ∀ n, MeasurableSet (C n) := fun n => (measurableSet_Qs P).preimage (measurable_const_mul _)
    have cov : ShellsOutside T (insert v P) ⊆ ⋃ n, C n := fun x hx => by
      have p := localAbs_pos₂ v x
      obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow p (one_lt_rr v)
      have r0 : 0 < rr T v := by linarith [one_lt_rr v]
      have ln : lv T v (pp T v ^ (-n) * x) = (rr T v ^ n)⁻¹ * lv T v x := by
        rw [localAbs_mul, localAbs_zpow, lv_pp_self_eq_rr, _root_.zpow_neg]
      refine mem_iUnion.2 ⟨n, mul_mem_idelesUnitOutside ((UTs T).zpow_mem (pp_mem_UT v) (-n)) hx.1, fun u hu => ?_⟩
      by_cases e : u = v
      · subst e
        rw [ln]
        have q : 0 < rr T u ^ n := zpow_pos r0 n
        constructor
        · rw [inv_mul_eq_div, le_div_iff₀ q]; linarith
        · rw [inv_mul_eq_div, div_lt_iff₀ q, mul_comm, ← zpow_add_one₀ r0.ne']; exact h2
      · have k : lv T u (pp T v ^ (-n) * x) = lv T u x := by rw [localAbs_mul, localAbs_zpow, lv_pp_eq_one_of_ne e, _root_.one_zpow, one_mul]
        rw [k]
        exact hx.2 u fun c => hu (by simpa [e] using c)
    have piece : ∀ n, ∫⁻ x in C n, f x ∂m ≤ b v n * ∫⁻ x in ShellsOutside T P, W x ∂m := fun n => by
      rw [← lintegral_indicator (Cm n), ← lintegral_mul_left_eq_self _ (pp T v ^ n), ← lintegral_indicator (measurableSet_Qs P),
        ← lintegral_const_mul _ (Wm.indicator (measurableSet_Qs P))]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ ShellsOutside T P
      · have hc : pp T v ^ n * x ∈ C n := by
          show pp T v ^ (-n) * (pp T v ^ n * x) ∈ ShellsOutside T P
          rw [← mul_assoc, ← _root_.zpow_add]; simpa using hx
        rw [indicator_of_mem hc, indicator_of_mem hx]
        have e1 : lv T v (pp T v ^ n * x) = rr T v ^ n * lv T v x := by rw [localAbs_mul, localAbs_zpow, lv_pp_self_eq_rr]
        have e2 : W (pp T v ^ n * x) = W x := Finset.prod_congr rfl fun u hu => by
          have : u ≠ v := fun e => hv (e ▸ hu)
          rw [localAbs_mul, localAbs_zpow, lv_pp_eq_one_of_ne this, _root_.one_zpow, one_mul]
        have r0 : 0 < rr T v := by linarith [one_lt_rr v]
        have q : 0 < rr T v ^ n := zpow_pos r0 n
        have hx2 := hx.2 v hv
        simp only [hf, e1, e2]
        refine mul_le_mul_left (hb v n _ ⟨?_, ?_⟩) _
        · nlinarith [hx2.1]
        · rw [zpow_add_one₀ r0.ne']; exact mul_lt_mul_of_pos_left hx2.2 q
      · have hc : pp T v ^ n * x ∉ C n := fun c => hx (by
          have : pp T v ^ (-n) * (pp T v ^ n * x) ∈ ShellsOutside T P := c
          rw [← mul_assoc, ← _root_.zpow_add, neg_add_cancel, zpow_zero, one_mul] at this; exact this)
        rw [indicator_of_notMem hc]; exact zero_le
    calc ∫⁻ x in ShellsOutside T (insert v P), ∏ u ∈ insert v P, w u (lv T u x) ∂m
        = ∫⁻ x in ShellsOutside T (insert v P), f x ∂m := by simp only [Finset.prod_insert hv, hf, hW]
      _ ≤ ∫⁻ x in ⋃ n, C n, f x ∂m := lintegral_mono_set cov
      _ ≤ ∑' n, ∫⁻ x in C n, f x ∂m := lintegral_iUnion_le _ _
      _ ≤ ∑' n, b v n * ∫⁻ x in ShellsOutside T P, W x ∂m := ENNReal.tsum_le_tsum piece
      _ = (∑' n, b v n) * ∫⁻ x in ShellsOutside T P, W x ∂m := ENNReal.tsum_mul_right
      _ ≤ (∑' n, b v n) * (m (ShellsOutside T ∅) * ∏ u ∈ P, ∑' n, b u n) := by gcongr
      _ = m (ShellsOutside T ∅) * ∏ u ∈ insert v P, ∑' n, b u n := by rw [Finset.prod_insert hv]; ring
end CyclicBaseChange.E.TateIntegralConvergence
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.TateIntegralConvergence
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
variable {K : Type} [Field K] [NumberField K] {T : Finset (Pl K)}
theorem isCompact_unit_shell (𝕜 : Type) [NormedField 𝕜] [ProperSpace 𝕜] : IsCompact {x : 𝕜ˣ | 1 ≤ ‖x.val‖ ∧ ‖x.val‖ ≤ 2} := by
  rw [(Units.isEmbedding_val₀ (G₀ := 𝕜)).isCompact_iff]
  have : (Units.val '' {x : 𝕜ˣ | 1 ≤ ‖x.val‖ ∧ ‖x.val‖ ≤ 2}) = {z : 𝕜 | 1 ≤ ‖z‖} ∩ Metric.closedBall 0 2 := by
    ext z; constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, by simpa using h2⟩
    · rintro ⟨h1, h2⟩
      have h1' : 1 ≤ ‖z‖ := h1
      have z0 : z ≠ 0 := fun e => by simp [e] at h1'; linarith
      exact ⟨Units.mk0 z z0, ⟨h1, by simpa using h2⟩, rfl⟩
  rw [this]
  exact (isCompact_closedBall 0 2).inter_left (isClosed_le continuous_const continuous_norm)
theorem measure_shellsOutside_empty_lt_top (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] : m (ShellsOutside T ∅) < ∞ := by
  have hc : IsCompact (((univ.pi fun _ : RP K => {x : ℝˣ | 1 ≤ ‖x.val‖ ∧ ‖x.val‖ ≤ 2}) ×ˢ
      (univ.pi fun _ : CP K => {x : ℂˣ | 1 ≤ ‖x.val‖ ∧ ‖x.val‖ ≤ 2})) ×ˢ (IntegralFiniteAdeleUnits K : Set (FiniteAdeles₄ K)ˣ)) :=
    ((isCompact_univ_pi fun _ => isCompact_unit_shell ℝ).prod (isCompact_univ_pi fun _ => isCompact_unit_shell ℂ)).prod isCompact_UO
  refine (measure_mono fun x hx => ?_).trans_lt hc.measure_lt_top
  refine ⟨⟨fun w _ => ?_, fun w _ => ?_⟩, mem_integralFiniteAdeleUnits_iff.2 fun v => ?_⟩
  · have := hx.2 (.inl (.inl w)) (by simp)
    exact ⟨this.1, this.2.le⟩
  · have := hx.2 (.inl (.inr w)) (by simp)
    exact ⟨this.1, this.2.le⟩
  · by_cases hv : v ∈ T
    · have := hx.2 (.inr ⟨v, hv⟩) (by simp)
      have h1 : 1 ≤ ‖ev v x.2.val‖ := this.1
      have h2 : ‖ev v x.2.val‖ < SymplecticTransfer.qv v := this.2
      obtain ⟨k, u, hu, e⟩ := SymplecticTransfer.exists_unif_zpow (Units.map (ev v).toMonoidHom x.2)
      have e' : ev v x.2.val = ((SymplecticTransfer.unif v ^ k * u : (Fv K v)ˣ) : Fv K v) := congrArg Units.val e
      have q1 := SymplecticTransfer.one_lt_residueCard₇ v
      have q0 : 0 < SymplecticTransfer.qv v := by linarith
      have en : ‖ev v x.2.val‖ = SymplecticTransfer.qv v ^ (-k) := by
        rw [e', Units.val_mul, norm_mul, hu, mul_one, SymplecticTransfer.norm_unif_zpow]
      rw [en] at h1 h2 ⊢
      have a1 : 0 ≤ -k := by
        by_contra c
        have := zpow_lt_one_of_neg₀ q1 (not_le.1 c)
        linarith
      have a2 : -k < 1 := by
        by_contra c
        have := zpow_le_zpow_right₀ q1.le (not_lt.1 c)
        rw [zpow_one] at this; linarith
      have : -k = 0 := by omega
      rw [this, zpow_zero]
    · exact hx.1 v hv
theorem Qs_univ_eq_UT : ShellsOutside T Finset.univ = IdelesUnitOutside T := by ext x; simp [ShellsOutside]
def wf (C ρ t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (C * min (t ^ ρ) t⁻¹)
def bf (C ρ r : ℝ) (n : ℤ) : ℝ := C * min ((r ^ (n + 1)) ^ ρ) (r ^ n)⁻¹
theorem wf_meas (C ρ : ℝ) : Measurable (wf C ρ) :=
  ENNReal.measurable_ofReal.comp (((measurable_id.pow_const ρ).min measurable_inv).const_mul C)
theorem wf_le {C ρ r : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hr : 1 < r) (n : ℤ) {t : ℝ} (h : t ∈ Ico (r ^ n) (r ^ (n + 1))) :
    wf C ρ t ≤ ENNReal.ofReal (bf C ρ r n) := by
  have r0 : 0 < r := by linarith
  have p : 0 < r ^ n := zpow_pos r0 n
  have t0 : 0 < t := p.trans_le h.1
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_min ?_ ?_) hC)
  · exact Real.rpow_le_rpow t0.le h.2.le hρ
  · exact inv_anti₀ p h.1
theorem bf_nonneg_of_one_lt {C ρ r : ℝ} (hC : 0 ≤ C) (hr : 1 < r) (n : ℤ) : 0 ≤ bf C ρ r n := by
  have r0 : 0 < r := by linarith
  exact mul_nonneg hC (le_min (Real.rpow_nonneg (zpow_pos r0 _).le _) (inv_nonneg.2 (zpow_pos r0 _).le))
theorem summable_shellBound {C ρ r : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) (hr : 1 < r) : Summable (bf C ρ r) := by
  have r0 : 0 < r := by linarith
  refine Summable.of_nat_of_neg ?_ ?_
  · refine Summable.of_nonneg_of_le (fun n => bf_nonneg_of_one_lt hC hr _) (fun n => ?_)
      ((summable_geometric_of_lt_one (inv_nonneg.2 r0.le) (inv_lt_one_of_one_lt₀ hr)).mul_left C)
    refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) hC
    simp
  · have q : r ^ (-ρ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hr (by linarith)
    refine Summable.of_nonneg_of_le (fun n => bf_nonneg_of_one_lt hC hr _) (fun n => ?_)
      ((summable_geometric_of_lt_one (Real.rpow_nonneg r0.le _) q).mul_left (C * r ^ ρ))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (le_of_eq ?_)) hC
    rw [← Real.rpow_intCast, ← Real.rpow_mul r0.le, ← Real.rpow_natCast, ← Real.rpow_mul r0.le, ← Real.rpow_add r0]
    congr 1
    push_cast; ring
theorem arch_w {X t ρ k : ℝ} (hX : 0 ≤ X) (t0 : 0 < t) (h : t ≤ X) (hρ : 0 ≤ ρ) (hk : ρ + 1 ≤ k) :
    (1 + X) ^ (-k) * t ^ ρ ≤ 1 * min (t ^ ρ) t⁻¹ := by
  have x1 : 1 ≤ 1 + X := by linarith
  have x0 : 0 < 1 + X := by linarith
  have tr : 0 < t ^ ρ := Real.rpow_pos_of_pos t0 _
  rw [one_mul]
  refine le_min ?_ ?_
  · have : (1 + X) ^ (-k) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos x1 (by linarith)
    nlinarith
  · rw [Real.rpow_neg x0.le, ← div_eq_inv_mul, div_le_iff₀ (Real.rpow_pos_of_pos x0 _), inv_mul_eq_div, le_div_iff₀ t0]
    have e : t ^ ρ * t = t ^ (ρ + 1) := by rw [Real.rpow_add t0, Real.rpow_one]
    rw [e]
    exact (Real.rpow_le_rpow t0.le (by linarith) (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le x1 hk)
theorem fin_w {t σ R C : ℝ} (t0 : 0 < t) (h : t ≤ R) (hσ : 0 < σ) (h1 : 1 ≤ C) (h2 : R ^ (σ + 1) ≤ C) :
    t ^ σ ≤ C * min (t ^ σ) t⁻¹ := by
  have tr : 0 < t ^ σ := Real.rpow_pos_of_pos t0 _
  rcases min_cases (t ^ σ) t⁻¹ with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
  · nlinarith
  · rw [← div_eq_mul_inv, le_div_iff₀ t0]
    have e2 : t ^ σ * t = t ^ (σ + 1) := by rw [Real.rpow_add t0, Real.rpow_one]
    rw [e2]
    exact (Real.rpow_le_rpow t0.le h (by linarith)).trans h2
def ρρ (T : Finset (Pl K)) (σ : ℝ) : InfiniteAndFinsetPlaces T → ℝ
  | .inl (.inl _) => σ
  | .inl (.inr _) => 2 * σ
  | .inr _ => σ
def ShellConstant (T : Finset (Pl K)) (N : ℕ) (σ : ℝ) : InfiniteAndFinsetPlaces T → ℝ
  | .inl _ => 1
  | .inr w => max 1 ((‖ev w.1 (N : FiniteAdeles₄ K)‖⁻¹) ^ (σ + 1))
theorem Cc_nn (N : ℕ) (σ : ℝ) (v : InfiniteAndFinsetPlaces T) : 0 ≤ ShellConstant T N σ v := by
  rcases v with w | w
  · simp [ShellConstant]
  · exact zero_le_one.trans (le_max_left _ _)
theorem ρρ_pos {σ : ℝ} (h : 0 < σ) (v : InfiniteAndFinsetPlaces T) : 0 < ρρ T σ v := by
  rcases v with (w | w) | w <;> simp [ρρ, h]
def TateIntegralMajorant (N : ℕ) (σ κ : ℝ) (x : IdeleGroup₃ K) : ℝ :=
  (1 + ‖(ideleToAdele x).1‖) ^ (-κ) * (if (N : FiniteAdeles₄ K) * x.2.val ∈ IntegralFiniteAdeles₃ K then 1 else 0) * abI x ^ σ
theorem Gf_nonneg (N : ℕ) (σ κ : ℝ) (x : IdeleGroup₃ K) : 0 ≤ TateIntegralMajorant N σ κ x := by
  have : 0 ≤ abI x ^ σ := Real.rpow_nonneg (ideleNorm_pos₂ x).le _
  have h2 : 0 ≤ (1 + ‖(ideleToAdele x).1‖) ^ (-κ) := Real.rpow_nonneg (by positivity) _
  unfold TateIntegralMajorant; split_ifs <;> positivity
def κ0 (K : Type) [Field K] [NumberField K] (σ : ℝ) : ℝ := (2 * σ + 1) * (Fintype.card (RP K) + Fintype.card (CP K))
theorem κ0_nn {σ : ℝ} (h : 0 < σ) : 0 ≤ κ0 K σ := by unfold κ0; positivity
theorem ideleNorm_eq_prod_localAbs {x : IdeleGroup₃ K} (hx : x ∈ IdelesUnitOutside T) : abI x = (∏ w : RP K, lv T (.inl (.inl w)) x) * (∏ w : CP K, lv T (.inl (.inr w)) x ^ 2) *
    ∏ w : {w // w ∈ T}, lv T (.inr w) x := by
  rw [abI]
  congr 1
  rw [finprod_eq_prod_of_mulSupport_subset (s := T) _ fun v hv => by
    by_contra c
    exact hv (hx v c)]
  exact (Finset.prod_coe_sort T fun v => ‖ev v x.2.val‖).symm
theorem majorant_le_prod_shellConstant {N : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ) {x : IdeleGroup₃ K} (hx : x ∈ IdelesUnitOutside T) :
    TateIntegralMajorant N σ (κ0 K σ) x ≤ ∏ v, ShellConstant T N σ v * min (lv T v x ^ ρρ T σ v) (lv T v x)⁻¹ := by
  have nn : ∀ v, 0 ≤ ShellConstant T N σ v * min (lv T v x ^ ρρ T σ v) (lv T v x)⁻¹ := fun v =>
    mul_nonneg (Cc_nn N σ v) (le_min (Real.rpow_nonneg (localAbs_pos₂ v x).le _) (inv_nonneg.2 (localAbs_pos₂ v x).le))
  by_cases c : (N : FiniteAdeles₄ K) * x.2.val ∈ IntegralFiniteAdeles₃ K
  swap
  · simp only [TateIntegralMajorant, if_neg c, mul_zero, zero_mul]
    exact Finset.prod_nonneg fun v _ => nn v
  set X := ‖(ideleToAdele x).1‖ with hX
  have X0 : 0 ≤ X := norm_nonneg _
  have x0 : 0 < 1 + X := by linarith
  set e := (1 + X) ^ (-(2 * σ + 1)) with he
  have e0 : 0 ≤ e := Real.rpow_nonneg x0.le _
  have hR : ∀ w : RP K, lv T (.inl (.inl w)) x ≤ X := fun w =>
    (norm_le_pi_norm (ideleToAdele x).1.1 w).trans (norm_fst_le (ideleToAdele x).1)
  have hC : ∀ w : CP K, lv T (.inl (.inr w)) x ≤ X := fun w =>
    (norm_le_pi_norm (ideleToAdele x).1.2 w).trans (norm_snd_le (ideleToAdele x).1)
  have hT : ∀ w : {w // w ∈ T}, lv T (.inr w) x ≤ ‖ev w.1 (N : FiniteAdeles₄ K)‖⁻¹ := fun w => by
    have h := mem_integralFiniteAdeles.1 c w.1
    rw [map_mul, norm_mul] at h
    have n0 : ev w.1 (N : FiniteAdeles₄ K) ≠ 0 := by
      rw [map_natCast]; exact_mod_cast hN.ne'
    have n1 : 0 < ‖ev w.1 (N : FiniteAdeles₄ K)‖ := norm_pos_iff.2 n0
    rw [le_inv_comm₀ (localAbs_pos₂ _ x) n1, ← one_div, le_div_iff₀ (localAbs_pos₂ _ x)]
    exact h
  have P1 : ∏ w : RP K, (e * lv T (.inl (.inl w)) x ^ σ) ≤ ∏ w : RP K, ShellConstant T N σ (.inl (.inl w)) * min (lv T (.inl (.inl w)) x ^ ρρ T σ (.inl (.inl w))) (lv T (.inl (.inl w)) x)⁻¹ :=
    Finset.prod_le_prod₀ (fun w _ => mul_nonneg e0 (Real.rpow_nonneg (localAbs_pos₂ _ x).le _))
      fun w _ => arch_w X0 (localAbs_pos₂ _ x) (hR w) hσ.le (by linarith)
  have P2 : ∏ w : CP K, (e * lv T (.inl (.inr w)) x ^ (2 * σ)) ≤ ∏ w : CP K, ShellConstant T N σ (.inl (.inr w)) * min (lv T (.inl (.inr w)) x ^ ρρ T σ (.inl (.inr w))) (lv T (.inl (.inr w)) x)⁻¹ :=
    Finset.prod_le_prod₀ (fun w _ => mul_nonneg e0 (Real.rpow_nonneg (localAbs_pos₂ _ x).le _))
      fun w _ => arch_w X0 (localAbs_pos₂ _ x) (hC w) (by linarith) le_rfl
  have P3 : ∏ w : {w // w ∈ T}, lv T (.inr w) x ^ σ ≤ ∏ w : {w // w ∈ T}, ShellConstant T N σ (.inr w) * min (lv T (.inr w) x ^ ρρ T σ (.inr w)) (lv T (.inr w) x)⁻¹ :=
    Finset.prod_le_prod₀ (fun w _ => Real.rpow_nonneg (localAbs_pos₂ _ x).le _)
      fun w _ => fin_w (localAbs_pos₂ _ x) (hT w) hσ (le_max_left _ _) (le_max_right _ _)
  have hG : TateIntegralMajorant N σ (κ0 K σ) x = (∏ w : RP K, (e * lv T (.inl (.inl w)) x ^ σ)) * (∏ w : CP K, (e * lv T (.inl (.inr w)) x ^ (2 * σ))) *
      ∏ w : {w // w ∈ T}, lv T (.inr w) x ^ σ := by
    simp only [TateIntegralMajorant, if_pos c, mul_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    have e1 : (1 + X) ^ (-κ0 K σ) = e ^ Fintype.card (RP K) * e ^ Fintype.card (CP K) := by
      rw [he, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul x0.le, ← Real.rpow_mul x0.le, ← Real.rpow_add x0, κ0]
      congr 1; ring
    have e2 : abI x ^ σ = (∏ w : RP K, lv T (.inl (.inl w)) x ^ σ) * (∏ w : CP K, lv T (.inl (.inr w)) x ^ (2 * σ)) *
        ∏ w : {w // w ∈ T}, lv T (.inr w) x ^ σ := by
      have a1 : ∀ w : CP K, lv T (.inl (.inr w)) x ^ (2 * σ) = (lv T (.inl (.inr w)) x ^ 2) ^ σ := fun w => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (localAbs_pos₂ _ x).le]; norm_num
      simp only [a1]
      have a0 : ∀ v, 0 ≤ lv T v x := fun v => (localAbs_pos₂ v x).le
      have A0 : 0 ≤ ∏ w : RP K, lv T (.inl (.inl w)) x := Finset.prod_nonneg fun w _ => a0 _
      have B0 : 0 ≤ ∏ w : CP K, lv T (.inl (.inr w)) x ^ 2 := Finset.prod_nonneg fun w _ => pow_nonneg (a0 _) 2
      have C0 : 0 ≤ ∏ w : {w // w ∈ T}, lv T (.inr w) x := Finset.prod_nonneg fun w _ => a0 _
      rw [ideleNorm_eq_prod_localAbs hx, Real.mul_rpow (mul_nonneg A0 B0) C0, Real.mul_rpow A0 B0, Real.finsetProd_rpow _ _ (fun w _ => a0 _),
        Real.finsetProd_rpow _ _ (fun w _ => pow_nonneg (a0 _) 2), Real.finsetProd_rpow _ _ (fun w _ => a0 _)]
    rw [e1, e2]; ring
  rw [hG, Fintype.prod_sum_type, Fintype.prod_sum_type]
  have n1 : 0 ≤ ∏ w : RP K, (e * lv T (.inl (.inl w)) x ^ σ) := Finset.prod_nonneg fun w _ => mul_nonneg e0 (Real.rpow_nonneg (localAbs_pos₂ _ x).le _)
  have n2 : 0 ≤ ∏ w : CP K, (e * lv T (.inl (.inr w)) x ^ (2 * σ)) := Finset.prod_nonneg fun w _ => mul_nonneg e0 (Real.rpow_nonneg (localAbs_pos₂ _ x).le _)
  have n3 : 0 ≤ ∏ w : {w // w ∈ T}, lv T (.inr w) x ^ σ := Finset.prod_nonneg fun w _ => Real.rpow_nonneg (localAbs_pos₂ _ x).le _
  exact mul_le_mul (mul_le_mul P1 P2 n2 (n1.trans P1)) P3 n3 (mul_nonneg (n1.trans P1) (n2.trans P2))
end CyclicBaseChange.E.TateIntegralConvergence
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.TateIntegralConvergence
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Lev Bd RapidDecayWithFourier)
variable {K : Type} [Field K] [NumberField K] {T : Finset (Pl K)}
theorem lintegral_majorant_idelesUnitOutside_lt_top (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] (T : Finset (Pl K)) {N : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ) :
    ∫⁻ x in IdelesUnitOutside T, ENNReal.ofReal (TateIntegralMajorant N σ (κ0 K σ) x) ∂m < ∞ := by
  have h := ind m (fun v => wf (ShellConstant T N σ v) (ρρ T σ v)) (fun v n => ENNReal.ofReal (bf (ShellConstant T N σ v) (ρρ T σ v) (rr T v) n))
    (fun v => wf_meas _ _) (fun v n t ht => wf_le (Cc_nn N σ v) (ρρ_pos hσ v).le (one_lt_rr v) n ht) Finset.univ
  rw [Qs_univ_eq_UT] at h
  refine (setLIntegral_mono' isClosed_UT.measurableSet fun x hx => ?_).trans_lt (h.trans_lt
    (ENNReal.mul_lt_top (measure_shellsOutside_empty_lt_top m) (ENNReal.prod_lt_top fun v _ =>
      ((summable_shellBound (Cc_nn N σ v) (ρρ_pos hσ v) (one_lt_rr v)).tsum_ofReal_ne_top).lt_top)))
  show _ ≤ ∏ u, ENNReal.ofReal (ShellConstant T N σ u * min (lv T u x ^ ρρ T σ u) (lv T u x)⁻¹)
  rw [← ENNReal.ofReal_prod_of_nonneg fun v _ => mul_nonneg (Cc_nn N σ v)
    (le_min (Real.rpow_nonneg (localAbs_pos₂ v x).le _) (inv_nonneg.2 (localAbs_pos₂ v x).le))]
  exact ENNReal.ofReal_le_ofReal (majorant_le_prod_shellConstant hN hσ hx)
theorem measurable_Gf (N : ℕ) (σ κ : ℝ) : Measurable (TateIntegralMajorant N σ κ : IdeleGroup₃ K → ℝ) := by
  have c1 : Continuous fun x : IdeleGroup₃ K => (1 + ‖(ideleToAdele x).1‖) ^ (-κ) := by
    refine Continuous.rpow_const (by have := LocalHarmonicAnalysis.FlathNumberField.continuous_vI (K := K); fun_prop) fun x => Or.inl (by positivity)
  have c2 : Continuous fun x : IdeleGroup₃ K => abI x ^ σ :=
    continuous_ideleNorm₃.rpow_const fun x => Or.inl (ideleNorm_pos₂ x).ne'
  have o : MeasurableSet {x : IdeleGroup₃ K | (N : FiniteAdeles₄ K) * x.2.val ∈ IntegralFiniteAdeles₃ K} :=
    (isOpen_integralFiniteAdeles₄.preimage ((Units.continuous_val.comp continuous_snd).const_mul _)).measurableSet
  exact (c1.measurable.mul (Measurable.ite o measurable_const measurable_const)).mul c2.measurable
theorem integrable_Gf_restrict_UT (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] (T : Finset (Pl K)) {N : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (TateIntegralMajorant N σ (κ0 K σ)) (m.restrict (IdelesUnitOutside T)) :=
  ⟨(measurable_Gf _ _ _).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall (Gf_nonneg _ _ _))).2 (lintegral_majorant_idelesUnitOutside_lt_top m T hN hσ)⟩
theorem continuous_of_isAdelicSchwartzBruhat {Φ : V2 K → ℂ} (h : IsAdelicSchwartzBruhat Φ) : Continuous Φ := (Sch.fs h).sb.1.1
theorem pair_cont : Continuous fun x : IdeleGroup₃ K × IdeleGroup₃ K => (![ideleToAdele x.1, ideleToAdele x.2] : V2 K) := by
  have := LocalHarmonicAnalysis.FlathNumberField.continuous_vI (K := K)
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact this.comp continuous_fst
  · exact this.comp continuous_snd
theorem Phi_le {Φ : V2 K → ℂ} {N : ℕ} {κ C : ℝ} (hκ : 0 ≤ κ) (hb : Bd N (2 * κ) C Φ) (σ : ℝ) (x y : IdeleGroup₃ K) :
    ‖Φ ![ideleToAdele x, ideleToAdele y]‖ * abI (x * y) ^ σ ≤ C * (TateIntegralMajorant N σ κ x * TateIntegralMajorant N σ κ y) := by
  have C0 : 0 ≤ C := RankinSelbergTheory.Bd.nonneg hb
  have hp := hb ![ideleToAdele x, ideleToAdele y]
  by_cases z : Φ ![ideleToAdele x, ideleToAdele y] = 0
  · simp only [z, norm_zero, zero_mul]
    exact mul_nonneg C0 (mul_nonneg (Gf_nonneg _ _ _ _) (Gf_nonneg _ _ _ _))
  have lev := hp.2 z
  have l0 : (N : FiniteAdeles₄ K) * x.2.val ∈ IntegralFiniteAdeles₃ K := lev 0
  have l1 : (N : FiniteAdeles₄ K) * y.2.val ∈ IntegralFiniteAdeles₃ K := lev 1
  simp only [TateIntegralMajorant, if_pos l0, if_pos l1, mul_one]
  set M := ‖inf (![ideleToAdele x, ideleToAdele y] : V2 K)‖ with hM
  have M0 : 0 ≤ M := norm_nonneg _
  have hX : ‖(ideleToAdele x).1‖ ≤ M := norm_le_pi_norm (inf (![ideleToAdele x, ideleToAdele y] : V2 K)) 0
  have hY : ‖(ideleToAdele y).1‖ ≤ M := norm_le_pi_norm (inf (![ideleToAdele x, ideleToAdele y] : V2 K)) 1
  have m0 : 0 < 1 + M := by linarith
  have x0 : 0 < 1 + ‖(ideleToAdele x).1‖ := by positivity
  have y0 : 0 < 1 + ‖(ideleToAdele y).1‖ := by positivity
  have a1 : (1 + M) ^ (-κ) ≤ (1 + ‖(ideleToAdele x).1‖) ^ (-κ) :=
    Real.rpow_le_rpow_of_nonpos x0 (by linarith) (by linarith)
  have a2 : (1 + M) ^ (-κ) ≤ (1 + ‖(ideleToAdele y).1‖) ^ (-κ) :=
    Real.rpow_le_rpow_of_nonpos y0 (by linarith) (by linarith)
  have e1 : (1 + M) ^ (-(2 * κ)) = (1 + M) ^ (-κ) * (1 + M) ^ (-κ) := by
    rw [← Real.rpow_add m0]; congr 1; ring
  have p1 : 0 ≤ (1 + M) ^ (-κ) := Real.rpow_nonneg m0.le _
  have b1 : ‖Φ ![ideleToAdele x, ideleToAdele y]‖ ≤ C * ((1 + ‖(ideleToAdele x).1‖) ^ (-κ) * (1 + ‖(ideleToAdele y).1‖) ^ (-κ)) := by
    refine hp.1.trans (mul_le_mul_of_nonneg_left ?_ C0)
    rw [e1]
    exact mul_le_mul a1 a2 p1 (p1.trans a1)
  have px : 0 ≤ abI x ^ σ := Real.rpow_nonneg (ideleNorm_pos₂ x).le _
  have py : 0 ≤ abI y ^ σ := Real.rpow_nonneg (ideleNorm_pos₂ y).le _
  rw [ideleNorm_mul₃, Real.mul_rpow (ideleNorm_pos₂ x).le (ideleNorm_pos₂ y).le]
  calc _ ≤ C * ((1 + ‖(ideleToAdele x).1‖) ^ (-κ) * (1 + ‖(ideleToAdele y).1‖) ^ (-κ)) * (abI x ^ σ * abI y ^ σ) :=
        mul_le_mul_of_nonneg_right b1 (mul_nonneg px py)
    _ = _ := by ring
theorem continuous_ideleNorm_mul : Continuous fun x : IdeleGroup₃ K × IdeleGroup₃ K => abI (x.1 * x.2) :=
  continuous_ideleNorm₃.comp (continuous_fst.mul continuous_snd)
theorem integrable_norm_mul_ideleNorm_rpow (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] (T : Finset (Pl K)) {Φ : V2 K → ℂ} (hΦ : IsAdelicSchwartzBruhat Φ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun x : IdeleGroup₃ K × IdeleGroup₃ K => ‖Φ ![ideleToAdele x.1, ideleToAdele x.2]‖ * abI (x.1 * x.2) ^ σ) ((m.restrict (IdelesUnitOutside T)).prod (m.restrict (IdelesUnitOutside T))) := by
  obtain ⟨N, N0, hk⟩ := (Sch.fs hΦ).sb.bd
  obtain ⟨C, hC, -⟩ := hk (2 * κ0 K σ)
  have G := (integrable_Gf_restrict_UT m T N0 hσ).mul_prod (integrable_Gf_restrict_UT m T N0 hσ)
  refine (G.const_mul C).mono' ?_ (.of_forall fun x => ?_)
  · exact (((continuous_of_isAdelicSchwartzBruhat hΦ).comp pair_cont).norm.mul (continuous_ideleNorm_mul.rpow_const fun x => Or.inl (ideleNorm_pos₂ _).ne')).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (ideleNorm_pos₂ _).le _))]
    exact Phi_le (κ0_nn hσ) hC σ x.1 x.2
end CyclicBaseChange.E.TateIntegralConvergence
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.LocalFactorPoleOrder
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector inf fin pureTensor₃)
open RankinSelbergTheory.D (FiniteSchwartzBruhat small)
open TateIntegralConvergence
variable {K : Type} [Field K] [NumberField K]
def PrincipalCongruenceSet (M : ℕ) : Set (FiniteAdeles₄ K) := {y | ∀ w, ‖ev w y - 1‖ ≤ ‖toV (F := K) w (M : K)‖}
theorem nat_le (M : ℕ) (w : Pl K) : ‖toV (F := K) w (M : K)‖ ≤ 1 := by
  simpa using SymplecticTransfer.norm_toCompletion_integer_le_one (v := w) (M : 𝓞 K)
theorem toV_ne {M : ℕ} (h : 0 < M) (w : Pl K) : ‖toV (F := K) w (M : K)‖ ≠ 0 := by
  rw [norm_ne_zero_iff, map_ne_zero]; exact_mod_cast h.ne'
theorem mem_principalCongruenceSet_iff {M : ℕ} (h : 0 < M) (y : FiniteAdeles₄ K) : y ∈ (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K)) ↔ algebraMap K (FiniteAdeles₄ K) (M : K)⁻¹ * (y - 1) ∈ IntegralFiniteAdeles₃ K := by
  rw [mem_integralFiniteAdeles]
  refine forall_congr' fun w => ?_
  rw [map_mul, ev_alg, map_sub, map_one, norm_mul, map_inv₀, norm_inv, inv_mul_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (toV_ne h w).symm), mul_one]
theorem isOpen_principalCongruenceSet {M : ℕ} (h : 0 < M) : IsOpen (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K)) := by
  have : (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K)) = (fun y => algebraMap K (FiniteAdeles₄ K) (M : K)⁻¹ * (y - 1)) ⁻¹' (IntegralFiniteAdeles₃ K : Set (FiniteAdeles₄ K)) := Set.ext (mem_principalCongruenceSet_iff h)
  rw [this]
  exact isOpen_integralFiniteAdeles₄.preimage (by fun_prop)
theorem nat_mul_inv {M : ℕ} (h : 0 < M) : (M : FiniteAdeles₄ K) * algebraMap K (FiniteAdeles₄ K) (M : K)⁻¹ = 1 := by
  rw [← map_natCast (algebraMap K (FiniteAdeles₄ K)), ← map_mul, mul_inv_cancel₀ (by exact_mod_cast h.ne'), map_one]
theorem principalCongruenceSet_eq_image {M : ℕ} (h : 0 < M) : (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K)) = (fun c => 1 + (M : FiniteAdeles₄ K) * c) '' (IntegralFiniteAdeles₃ K : Set (FiniteAdeles₄ K)) := by
  ext y
  constructor
  · intro hy
    refine ⟨_, (mem_principalCongruenceSet_iff h y).1 hy, ?_⟩
    show 1 + (M : FiniteAdeles₄ K) * (algebraMap K (FiniteAdeles₄ K) (M : K)⁻¹ * (y - 1)) = y
    rw [← mul_assoc, nat_mul_inv h]; ring
  · rintro ⟨c, hc, rfl⟩
    refine (mem_principalCongruenceSet_iff h _).2 ?_
    have : algebraMap K (FiniteAdeles₄ K) (M : K)⁻¹ * (1 + (M : FiniteAdeles₄ K) * c - 1) = c := by
      rw [add_sub_cancel_left, ← mul_assoc, mul_comm (algebraMap K (FiniteAdeles₄ K) _), nat_mul_inv h, one_mul]
    rwa [this]
theorem isCompact_Om {M : ℕ} (h : 0 < M) : IsCompact (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K)) := by
  rw [principalCongruenceSet_eq_image h]; exact isCompact_integralFiniteAdeles₄.image (by fun_prop)
theorem one_mem_principalCongruenceSet (M : ℕ) : (1 : FiniteAdeles₄ K) ∈ (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K)) := fun w => by simp
theorem norm_eval_le_one_of_mem_principalCongruenceSet {M : ℕ} {y : FiniteAdeles₄ K} (h : y ∈ (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K))) (w : Pl K) : ‖ev w y‖ ≤ 1 := by
  have := SymplecticTransfer.norm_add_le_of_le_local ((h w).trans (nat_le M w)) (show ‖(1 : Fv K w)‖ ≤ 1 by simp)
  simpa using this
theorem exists_nat (w : Pl K) : ∃ n : ℕ, 0 < n ∧ ‖toV (F := K) w (n : K)‖ < 1 := by
  refine ⟨Ideal.absNorm w.asIdeal, Nat.pos_of_ne_zero fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e), ?_⟩
  have := (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := w) ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 K)).2 (Ideal.absNorm_mem _)
  simpa using this
theorem nat_mul_lt {a b : ℕ} {w : Pl K} (h : ‖toV (F := K) w (a : K)‖ < 1) : ‖toV (F := K) w ((a * b : ℕ) : K)‖ < 1 := by
  rw [Nat.cast_mul, map_mul, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (nat_le b w)) h
abbrev InfiniteUnits (K : Type) [Field K] [NumberField K] := (RP K → ℝˣ) × (CP K → ℂˣ)
def iot (x : InfiniteUnits K) : ArchimedeanCompletionProduct K := (fun w => (x.1 w).val, fun w => (x.2 w).val)
theorem isInducing_infiniteUnits_inclusion : IsInducing (iot : InfiniteUnits K → ArchimedeanCompletionProduct K) := by
  have h1 : IsInducing (Units.val : ℝˣ → ℝ) := Units.isEmbedding_val₀.isInducing
  have h2 : IsInducing (Units.val : ℂˣ → ℂ) := Units.isEmbedding_val₀.isInducing
  exact (IsInducing.piMap fun _ => h1).prodMap (IsInducing.piMap fun _ => h2)
theorem exists_level_places_radius_of_mem_nhds_one {O : Set (IdeleGroup₃ K)} (hO : O ∈ 𝓝 (1 : IdeleGroup₃ K)) (T₁ : Finset (Pl K)) : ∃ (M : ℕ) (T : Finset (Pl K)) (ρ : ℝ), 0 < M ∧ 0 < ρ ∧ T₁ ⊆ T ∧
    (∀ w ∈ T, ‖toV (F := K) w (M : K)‖ < 1) ∧ (∀ w ∉ T, ‖toV (F := K) w (M : K)‖ = 1) ∧
    ∀ x : IdeleGroup₃ K, x ∈ IdelesUnitOutside T → ‖(ideleToAdele x).1 - 1‖ < ρ → (ideleToAdele x).2 ∈ (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K)) → x ∈ O := by
  obtain ⟨O₁, h₁, O₂, h₂, hsub⟩ := mem_nhds_prod_iff.1 hO
  rw [show (1 : InfiniteUnits K) = 1 from rfl, isInducing_infiniteUnits_inclusion.nhds_eq_comap] at h₁
  obtain ⟨N, hN, hNs⟩ := Filter.mem_comap.1 h₁
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.mem_nhds_iff.1 hN
  rw [(Units.isEmbedding_embedProduct (M := FiniteAdeles₄ K)).isInducing.nhds_eq_comap] at h₂
  obtain ⟨t, ht, hts⟩ := Filter.mem_comap.1 h₂
  obtain ⟨t₁, a₁, t₂, a₂, hp⟩ := mem_nhds_prod_iff.1 ht
  have a₂' : MulOpposite.op ⁻¹' t₂ ∈ 𝓝 (1 : FiniteAdeles₄ K) := MulOpposite.continuous_op.continuousAt.preimage_mem_nhds a₂
  have hU := inter_mem a₁ a₂'
  have hV : (fun z : FiniteAdeles₄ K => 1 + z) ⁻¹' (t₁ ∩ MulOpposite.op ⁻¹' t₂) ∈ 𝓝 (0 : FiniteAdeles₄ K) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨M₀, M₀0, hM₀⟩ := small hV
  choose n n0 hn using exists_nat (K := K)
  set Nn : ℕ := ∏ w ∈ T₁, n w with hNn
  have N0 : 0 < Nn := Finset.prod_pos fun w _ => n0 w
  set M := M₀ * Nn with hM
  have M0 : 0 < M := Nat.mul_pos M₀0 N0
  have hf := Filter.eventually_cofinite.1 (unit_cof (K := K) (c := (M : K)) (by exact_mod_cast M0.ne'))
  refine ⟨M, hf.toFinset ∪ T₁, ρ, M0, ρ0, Finset.subset_union_right, fun w hw => ?_, fun w hw => ?_, fun x hx h1 h2 => ?_⟩
  · rcases Finset.mem_union.1 hw with h | h
    · have := hf.mem_toFinset.1 h
      exact lt_of_le_of_ne (nat_le M w) this
    · obtain ⟨d, hd⟩ : n w ∣ Nn := Finset.dvd_prod_of_mem n h
      have e : M = n w * (d * M₀) := by rw [hM, hd]; ring
      rw [e]
      exact nat_mul_lt (hn w)
  · by_contra c
    exact hw (Finset.mem_union_left _ (hf.mem_toFinset.2 c))
  · have mm : ∀ c ∈ IntegralFiniteAdeles₃ K, 1 + (M : FiniteAdeles₄ K) * c ∈ t₁ ∩ MulOpposite.op ⁻¹' t₂ := fun c hc => by
      have := hM₀ ((Nn : FiniteAdeles₄ K) * c) (mul_mem (natCast_mem _ _) hc)
      simpa only [mem_preimage, hM, Nat.cast_mul, mul_assoc] using this
    have h2' := h2
    rw [principalCongruenceSet_eq_image M0] at h2'
    obtain ⟨c, hc, hy⟩ := h2'
    have hy' : 1 + (M : FiniteAdeles₄ K) * c = x.2.val := hy
    have n1 : ∀ w, ‖ev w x.2.val‖ = 1 := fun w => by
      by_cases hw : w ∈ hf.toFinset ∪ T₁
      · have b1 : ‖ev w x.2.val - 1‖ < 1 := lt_of_le_of_lt (h2 w) (by
          rcases Finset.mem_union.1 hw with h | h
          · exact lt_of_le_of_ne (nat_le M w) (hf.mem_toFinset.1 h)
          · obtain ⟨d, hd⟩ : n w ∣ Nn := Finset.dvd_prod_of_mem n h
            have e : M = n w * (d * M₀) := by rw [hM, hd]; ring
            rw [e]
            exact nat_mul_lt (hn w))
        refine le_antisymm (norm_eval_le_one_of_mem_principalCongruenceSet h2 w) (not_lt.1 fun l => ?_)
        have := SymplecticTransfer.norm_add_lt_of_lt_local l (show ‖-(ev w x.2.val - 1)‖ < 1 by rw [norm_neg]; exact b1)
        simp at this
      · exact hx w hw
    have vy : ∀ w, ev w x.2.val * ev w (x.2⁻¹).val = 1 := fun w => by
      rw [← map_mul, Units.mul_inv, map_one]
    have n2 : ∀ w, ‖ev w (x.2⁻¹).val‖ = 1 := fun w => by
      have h3 : ‖ev w x.2.val * ev w (x.2⁻¹).val‖ = ‖(1 : Fv K w)‖ := by rw [vy w]
      rwa [norm_mul, n1 w, one_mul, norm_one] at h3
    have hc' : -(c * (x.2⁻¹).val) ∈ IntegralFiniteAdeles₃ K := neg_mem (mul_mem hc fun w => (n2 w).le)
    have e' : 1 + (M : FiniteAdeles₄ K) * -(c * (x.2⁻¹).val) = (x.2⁻¹).val := by
      have := Units.mul_inv x.2
      rw [← hy'] at this
      linear_combination -this
    have p1 := (mm c hc).1
    have p2 := (mm _ hc').2
    rw [hy'] at p1
    rw [e'] at p2
    have hx2 : x.2 ∈ O₂ := hts (hp ⟨p1, p2⟩)
    have hx1 : x.1 ∈ O₁ := hNs (hρ (by rw [Metric.mem_ball, dist_eq_norm]; exact h1))
    exact hsub ⟨hx1, hx2⟩
def congruenceIndicatorPair (M : ℕ) (y : Fin 2 → FiniteAdeles₄ K) : ℂ := if y 0 ∈ (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K)) ∧ y 1 ∈ (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K)) then 1 else 0
theorem finiteSchwartzBruhat_bF {M : ℕ} (h : 0 < M) : FiniteSchwartzBruhat (congruenceIndicatorPair (K := K) M) := by
  have cl : IsClosed (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K)) := (isCompact_Om h).isClosed
  have c0 : Continuous fun y : Fin 2 → FiniteAdeles₄ K => y 0 := continuous_apply 0
  have c1 : Continuous fun y : Fin 2 → FiniteAdeles₄ K => y 1 := continuous_apply 1
  have op : IsOpen {y : Fin 2 → FiniteAdeles₄ K | y 0 ∈ (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K)) ∧ y 1 ∈ (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K))} :=
    ((isOpen_principalCongruenceSet h).preimage c0).inter ((isOpen_principalCongruenceSet h).preimage c1)
  have cl' : IsClosed {y : Fin 2 → FiniteAdeles₄ K | y 0 ∈ (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K)) ∧ y 1 ∈ (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K))} :=
    (cl.preimage c0).inter (cl.preimage c1)
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, ?_⟩
  · by_cases c : y 0 ∈ (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K)) ∧ y 1 ∈ (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K))
    · filter_upwards [op.mem_nhds c] with z hz
      simp only [congruenceIndicatorPair, if_pos c]; exact if_pos hz
    · filter_upwards [cl'.isOpen_compl.mem_nhds c] with z hz
      simp only [congruenceIndicatorPair, if_neg c]; exact if_neg hz
  · refine HasCompactSupport.intro (K := Set.univ.pi fun _ : Fin 2 => (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K))) (isCompact_univ_pi fun _ => isCompact_Om h) fun y hy => ?_
    refine if_neg fun c => hy fun i _ => ?_
    fin_cases i
    exacts [c.1, c.2]
theorem re_pos {a b : ℂ} (ha : ‖a‖ = 1) (h1 : ‖a - 1‖ < 1 / 2) (h2 : ‖b - 1‖ < 1 / 2) : 0 < (a * b).re := by
  have e : a * b - 1 = a * (b - 1) + (a - 1) := by ring
  have n : ‖a * b - 1‖ < 1 := by
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, ha, one_mul]; linarith
  have r := Complex.abs_re_le_norm (a * b - 1)
  have := (abs_le.1 r).1
  simp only [Complex.sub_re, Complex.one_re] at this
  linarith
theorem character_spherical_outside_level {M : ℕ} {T : Finset (Pl K)} (eq1 : ∀ w ∉ T, ‖toV (F := K) w (M : K)‖ = 1) {y z : FiniteAdeles₄ K} (e : ∀ w ∈ T, ev w y = ev w z)
    (hz : ∀ w ∉ T, ‖ev w z‖ ≤ 1) (h : y ∈ (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K))) : z ∈ (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K)) := fun w => by
  by_cases hw : w ∈ T
  · rw [← e w hw]; exact h w
  · rw [eq1 w hw, sub_eq_add_neg]
    exact SymplecticTransfer.norm_add_le_of_le_local (hz w hw) (by simp)
theorem nvZ (m : Measure (IdeleGroup₃ K)) [hm : m.IsHaarMeasure] (α β : IdeleGroup₃ K →* ℂˣ) (cα : Continuous α) (cβ : Continuous β)
    (uα : ∀ a, ‖(α a : ℂ)‖ = 1) (uβ : ∀ a, ‖(β a : ℂ)‖ = 1) (T₀ : Finset (Pl K)) :
    ∃ (Φ : V2 K → ℂ) (T : Finset (Pl K)), IsAdelicSchwartzBruhat Φ ∧ T₀ ⊆ T ∧ IsSphericalOutside T Φ ∧ DoubleTateIntegral (IdelesUnitOutside T) m α β Φ 2 ≠ 0 := by
  let O : Set (IdeleGroup₃ K) := {x | ‖(α x : ℂ) - 1‖ < 1 / 2 ∧ ‖(β x : ℂ) - 1‖ < 1 / 2}
  have ca : Continuous fun x => (α x : ℂ) := Units.continuous_val.comp cα
  have cb : Continuous fun x => (β x : ℂ) := Units.continuous_val.comp cβ
  have hO : O ∈ 𝓝 (1 : IdeleGroup₃ K) := IsOpen.mem_nhds
    ((isOpen_lt (ca.sub continuous_const).norm continuous_const).inter (isOpen_lt (cb.sub continuous_const).norm continuous_const))
    (by simp [O])
  obtain ⟨Tψ, hψ⟩ := exists_finset_addChar_unramified (K := K)
  obtain ⟨M, T, ρ, M0, ρ0, hT, lt1, eq1, key⟩ := exists_level_places_radius_of_mem_nhds_one hO (T₀ ∪ Tψ)
  let c : ArchimedeanRowVector K (Fin 2) := fun _ => 1
  let bp : ContDiffBump c := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  let g : ArchimedeanRowVector K (Fin 2) → ℂ := fun x => ((bp x : ℝ) : ℂ)
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp bp.contDiff
  have hs : HasCompactSupport g := bp.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero
  let a : SchwartzMap (ArchimedeanRowVector K (Fin 2)) ℂ := hs.toSchwartzMap hg
  have ea : ∀ x, a x = ((bp x : ℝ) : ℂ) := fun x => rfl
  let Φ : V2 K → ℂ := pureTensor₃ a (congruenceIndicatorPair M)
  have sΦ : IsAdelicSchwartzBruhat Φ := isAdelicSchwartzBruhat_tensor₂ a (finiteSchwartzBruhat_bF M0)
  refine ⟨Φ, T, sΦ, Finset.subset_union_left.trans hT, ⟨fun w hw x => hψ w (fun c => hw (hT (Finset.mem_union_right _ c))) x, fun p hp w hw => ?_, fun p q e1 e2 e3 => ?_⟩, ?_⟩
  · have b0 : congruenceIndicatorPair M (fin p) ≠ 0 := right_ne_zero_of_mul hp
    have b1 : fin p 0 ∈ (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K)) ∧ fin p 1 ∈ (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K)) := by
      by_contra c; exact b0 (if_neg c)
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    fin_cases i
    exacts [norm_eval_le_one_of_mem_principalCongruenceSet b1.1 w, norm_eval_le_one_of_mem_principalCongruenceSet b1.2 w]
  · have om : ∀ i, fin p i ∈ (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K)) ↔ fin q i ∈ (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K)) := fun i =>
      ⟨character_spherical_outside_level eq1 (fun w hw => congrFun (e2 w hw) i) (fun w hw => (norm_le_pi_norm _ i).trans (e3 w hw).2),
       character_spherical_outside_level eq1 (fun w hw => (congrFun (e2 w hw) i).symm) (fun w hw => (norm_le_pi_norm _ i).trans (e3 w hw).1)⟩
    show a (inf p) * congruenceIndicatorPair M (fin p) = a (inf q) * congruenceIndicatorPair M (fin q)
    rw [e1]
    simp only [congruenceIndicatorPair, om]
  · set U : Set (IdeleGroup₃ K) := IdelesUnitOutside T with hU
    have mU : MeasurableSet U := isClosed_UT.measurableSet
    let F : IdeleGroup₃ K × IdeleGroup₃ K → ℂ := fun x => Φ ![ideleToAdele x.1, ideleToAdele x.2] * (α x.1 * β x.2 * (abI (x.1 * x.2) : ℂ) ^ (2 : ℂ))
    have cpw : ∀ r : ℝ, (r : ℂ) ^ (2 : ℂ) = ((r ^ 2 : ℝ) : ℂ) := fun r => by
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl
    have cF : Continuous F := by
      have e : F = fun x => Φ ![ideleToAdele x.1, ideleToAdele x.2] * (α x.1 * β x.2 * ((abI (x.1 * x.2) ^ 2 : ℝ) : ℂ)) := funext fun x => by
        simp only [F, cpw]
      rw [e]
      exact ((continuous_of_isAdelicSchwartzBruhat sΦ).comp pair_cont).mul (((ca.comp continuous_fst).mul (cb.comp continuous_snd)).mul
        (Complex.continuous_ofReal.comp (continuous_ideleNorm_mul.pow 2)))
    have nF : ∀ x, ‖F x‖ = ‖Φ ![ideleToAdele x.1, ideleToAdele x.2]‖ * abI (x.1 * x.2) ^ (2 : ℝ) := fun x => by
      simp only [F, cpw, norm_mul, uα, uβ, one_mul, Complex.norm_real, Real.rpow_two]
      rw [Real.norm_of_nonneg (by positivity)]
    have hint : Integrable F ((m.restrict U).prod (m.restrict U)) :=
      (integrable_norm_mul_ideleNorm_rpow m T sΦ two_pos).mono' cF.aestronglyMeasurable (.of_forall fun x => (nF x).le)
    have ez : DoubleTateIntegral U m α β Φ 2 = ∫ x, F x ∂(m.restrict U).prod (m.restrict U) := (integral_prod F hint).symm
    have pos : ∀ x : IdeleGroup₃ K × IdeleGroup₃ K, x.1 ∈ U → x.2 ∈ U → 0 ≤ (F x).re ∧ (congruenceIndicatorPair M (fin ![ideleToAdele x.1, ideleToAdele x.2]) ≠ 0 →
        bp (inf ![ideleToAdele x.1, ideleToAdele x.2]) ≠ 0 → 0 < (F x).re) := fun x h1 h2 => by
      set z := inf ![ideleToAdele x.1, ideleToAdele x.2] with hz
      set y := fin ![ideleToAdele x.1, ideleToAdele x.2] with hy
      have eF : F x = (a z * congruenceIndicatorPair M y) * (α x.1 * β x.2 * (abI (x.1 * x.2) : ℂ) ^ (2 : ℂ)) := rfl
      by_cases hb : congruenceIndicatorPair M y = 0
      · rw [eF, hb]; simp [hb]
      by_cases hr : bp z = 0
      · rw [eF, ea, hr]; simp [hr]
      have c2 : y 0 ∈ (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K)) ∧ y 1 ∈ (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K)) := by
        by_contra c; exact hb (if_neg c)
      have hb1 : congruenceIndicatorPair M y = 1 := if_pos c2
      have hlt : 0 < bp z := lt_of_le_of_ne bp.nonneg (Ne.symm hr)
      have mem : z ∈ Metric.ball c ρ := by
        have : z ∈ Function.support bp := hr
        rw [bp.support_eq] at this; exact this
      have nz : ∀ i, ‖z i - 1‖ < ρ := fun i => by
        have := norm_le_pi_norm (z - c) i
        rw [Metric.mem_ball, dist_eq_norm] at mem
        exact this.trans_lt mem
      have o1 : x.1 ∈ O := key x.1 h1 (nz 0) c2.1
      have o2 : x.2 ∈ O := key x.2 h2 (nz 1) c2.2
      have p := re_pos (uα x.1) o1.1 o2.2
      have eq : (F x).re = bp z * abI (x.1 * x.2) ^ 2 * ((α x.1 : ℂ) * (β x.2 : ℂ)).re := by
        rw [eF, hb1, ea, cpw, mul_one]
        rw [show ((bp z : ℝ) : ℂ) * ((α x.1 : ℂ) * (β x.2 : ℂ) * ((abI (x.1 * x.2) ^ 2 : ℝ) : ℂ)) =
          ((bp z * abI (x.1 * x.2) ^ 2 : ℝ) : ℂ) * ((α x.1 : ℂ) * (β x.2 : ℂ)) by push_cast; ring, Complex.re_ofReal_mul]
      have ab := ideleNorm_pos₂ (x.1 * x.2)
      have q : 0 < (F x).re := by rw [eq]; positivity
      exact ⟨q.le, fun _ _ => q⟩
    have nn : 0 ≤ᵐ[(m.restrict U).prod (m.restrict U)] fun x => (F x).re := by
      rw [Measure.prod_restrict]
      exact (ae_restrict_iff' (mU.prod mU)).2 (.of_forall fun x hx => (pos x hx.1 hx.2).1)
    let R : Set (IdeleGroup₃ K) := {x | ‖(ideleToAdele x).1 - 1‖ < ρ ∧ (ideleToAdele x).2 ∈ (PrincipalCongruenceSet M : Set (FiniteAdeles₄ K)) ∧ (x.2⁻¹).val ∈ IntegralFiniteAdeles₃ K}
    have cv1 : Continuous fun x : IdeleGroup₃ K => (ideleToAdele x).1 := continuous_fst.comp LocalHarmonicAnalysis.FlathNumberField.continuous_vI
    have cv2 : Continuous fun x : IdeleGroup₃ K => (ideleToAdele x).2 := continuous_snd.comp LocalHarmonicAnalysis.FlathNumberField.continuous_vI
    have cv3 : Continuous fun x : IdeleGroup₃ K => (x.2⁻¹).val := Units.continuous_val.comp (continuous_inv.comp continuous_snd)
    have oR : IsOpen R := (isOpen_lt (cv1.sub continuous_const).norm continuous_const).inter
      (((isOpen_principalCongruenceSet M0).preimage cv2).inter (isOpen_integralFiniteAdeles₄.preimage cv3))
    have one : (1 : IdeleGroup₃ K) ∈ R := ⟨by simpa using ρ0, one_mem_principalCongruenceSet M, by simpa using one_mem (IntegralFiniteAdeles₃ K)⟩
    have RU : R ⊆ U := fun x hx w hw => by
      have b1 := norm_eval_le_one_of_mem_principalCongruenceSet hx.2.1 w
      have b2 : ‖ev w (x.2⁻¹).val‖ ≤ 1 := hx.2.2 w
      have h3 : ‖ev w x.2.val * ev w (x.2⁻¹).val‖ = ‖(1 : Fv K w)‖ := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [norm_mul, norm_one] at h3
      have b1' : ‖ev w x.2.val‖ ≤ 1 := b1
      have n0 := norm_nonneg (ev w x.2.val)
      nlinarith
    have mR : 0 < m R := oR.measure_pos m ⟨1, one⟩
    have mrR : (m.restrict U) R = m R := by
      rw [Measure.restrict_apply oR.measurableSet, inter_eq_left.2 RU]
    have sup : R ×ˢ R ⊆ Function.support fun x => (F x).re := fun x hx => by
      have b : congruenceIndicatorPair M (fin ![ideleToAdele x.1, ideleToAdele x.2]) ≠ 0 := by
        have : congruenceIndicatorPair M (fin ![ideleToAdele x.1, ideleToAdele x.2]) = 1 := if_pos ⟨hx.1.2.1, hx.2.2.1⟩
        rw [this]; exact one_ne_zero
      have cc : bp (inf ![ideleToAdele x.1, ideleToAdele x.2]) ≠ 0 := by
        have m1 : inf ![ideleToAdele x.1, ideleToAdele x.2] ∈ Metric.ball c bp.rOut := by
          rw [Metric.mem_ball, dist_eq_norm]
          refine (pi_norm_lt_iff ρ0).2 fun i => ?_
          fin_cases i
          exacts [hx.1.1, hx.2.1]
        exact (bp.pos_of_mem_ball m1).ne'
      exact ((pos x (RU hx.1) (RU hx.2)).2 b cc).ne'
    have hpos : 0 < ((m.restrict U).prod (m.restrict U)) (Function.support fun x => (F x).re) := by
      refine lt_of_lt_of_le ?_ (measure_mono sup)
      rw [Measure.prod_prod, mrR]
      exact ENNReal.mul_pos mR.ne' mR.ne'
    have ip : 0 < ∫ x, (F x).re ∂(m.restrict U).prod (m.restrict U) :=
      (integral_pos_iff_support_of_nonneg_ae nn hint.re).2 hpos
    have ir : ∫ x, (F x).re ∂(m.restrict U).prod (m.restrict U) = (∫ x, F x ∂(m.restrict U).prod (m.restrict U)).re := integral_re hint
    intro h0
    rw [ez] at h0
    rw [ir, h0] at ip
    simp at ip
end CyclicBaseChange.E.LocalFactorPoleOrder
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.TateIntegralConvergence
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
section abs
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {c : X → ℂ} {l : X → ℝ}
theorem exp_mid {σ a b l : ℝ} (h1 : a ≤ σ) (h2 : σ ≤ b) : Real.exp (σ * l) ≤ Real.exp (a * l) + Real.exp (b * l) := by
  rcases le_total 0 l with h | h
  · have : σ * l ≤ b * l := mul_le_mul_of_nonneg_right h2 h
    linarith [Real.exp_le_exp.2 this, Real.exp_pos (a * l)]
  · have : σ * l ≤ a * l := by nlinarith
    linarith [Real.exp_le_exp.2 this, Real.exp_pos (b * l)]
theorem log_mid {σ a b l δ : ℝ} (h1 : a ≤ σ) (h2 : σ ≤ b) (hδ : 0 < δ) :
    |l| * Real.exp (σ * l) ≤ δ⁻¹ * (Real.exp ((a - δ) * l) + Real.exp ((b + δ) * l)) := by
  have e := fun u : ℝ => (show u ≤ Real.exp u by linarith [Real.add_one_le_exp u])
  rw [inv_mul_eq_div, le_div_iff₀ hδ]
  rcases le_total 0 l with h | h
  · have k1 : Real.exp (σ * l) ≤ Real.exp (b * l) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h2 h)
    have k2 : δ * l ≤ Real.exp (δ * l) := e _
    have k3 : Real.exp ((b + δ) * l) = Real.exp (b * l) * Real.exp (δ * l) := by rw [← Real.exp_add]; congr 1; ring
    rw [abs_of_nonneg h, k3]
    have p := Real.exp_pos (b * l)
    have p2 := Real.exp_pos ((a - δ) * l)
    have q := mul_le_mul_of_nonneg_left k1 (mul_nonneg hδ.le h)
    have r := mul_le_mul_of_nonneg_left k2 p.le
    linarith
  · have k1 : Real.exp (σ * l) ≤ Real.exp (a * l) := Real.exp_le_exp.2 (by nlinarith)
    have k2 : δ * -l ≤ Real.exp (δ * -l) := e _
    have k3 : Real.exp ((a - δ) * l) = Real.exp (a * l) * Real.exp (δ * -l) := by rw [← Real.exp_add]; congr 1; ring
    rw [abs_of_nonpos h, k3]
    have p := Real.exp_pos (a * l)
    have p2 := Real.exp_pos ((b + δ) * l)
    have q := mul_le_mul_of_nonneg_left k1 (mul_nonneg hδ.le (neg_nonneg.2 h))
    have r := mul_le_mul_of_nonneg_left k2 p.le
    linarith
theorem norm_exp_mul_ofReal (s : ℂ) (l : ℝ) : ‖Complex.exp (s * l)‖ = Real.exp (s.re * l) := by
  rw [Complex.norm_exp]; simp
theorem holo_meas (hc : AEStronglyMeasurable c μ) (hl : Measurable l) (s : ℂ) :
    AEStronglyMeasurable (fun p => c p * Complex.exp (s * l p)) μ :=
  hc.mul (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hl).const_mul s)).aestronglyMeasurable
theorem holo_int (hc : AEStronglyMeasurable c μ) (hl : Measurable l) (hi : ∀ σ : ℝ, 0 < σ → Integrable (fun p => ‖c p‖ * Real.exp (σ * l p)) μ)
    {s : ℂ} (hs : 0 < s.re) : Integrable (fun p => c p * Complex.exp (s * l p)) μ :=
  (hi _ hs).mono' (holo_meas hc hl s) (.of_forall fun p => by rw [norm_mul, norm_exp_mul_ofReal])
theorem holo (hc : AEStronglyMeasurable c μ) (hl : Measurable l) (hi : ∀ σ : ℝ, 0 < σ → Integrable (fun p => ‖c p‖ * Real.exp (σ * l p)) μ) :
    DifferentiableOn ℂ (fun s : ℂ => ∫ p, c p * Complex.exp (s * l p) ∂μ) {s | 0 < s.re} := fun s0 h0 => by
  have h0' : 0 < s0.re := h0
  set a := s0.re / 2 with ha
  have a0 : 0 < a := by positivity
  set b := s0.re + a with hb
  set δ := a / 2 with hδ
  have δ0 : 0 < δ := by positivity
  have hd : ∀ s ∈ Metric.ball s0 a, a ≤ s.re ∧ s.re ≤ b := fun s hs => by
    have h1 : |(s - s0).re| < a := (Complex.abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using hs)
    rw [Complex.sub_re, abs_lt] at h1
    constructor <;> linarith [h1.1, h1.2]
  have hint := ((hi (a - δ) (by simp only [hδ]; linarith)).add (hi (b + δ) (by linarith))).const_mul δ⁻¹
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun (s : ℂ) p => c p * Complex.exp (s * l p))
    (F' := fun (s : ℂ) p => c p * (Complex.exp (s * l p) * l p)) (x₀ := s0) (s := Metric.ball s0 a)
    (bound := fun p => δ⁻¹ * (‖c p‖ * Real.exp ((a - δ) * l p) + ‖c p‖ * Real.exp ((b + δ) * l p)))
    (Metric.ball_mem_nhds _ (by positivity)) (.of_forall fun s => holo_meas hc hl s) (holo_int hc hl hi h0)
    (hc.mul (((Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hl).const_mul s0)).mul
      (Complex.measurable_ofReal.comp hl)).aestronglyMeasurable))
    (.of_forall fun p s hs => by
      obtain ⟨h1, h2⟩ := hd s hs
      have := log_mid (l := l p) h1 h2 δ0
      rw [norm_mul, norm_mul, norm_exp_mul_ofReal, Complex.norm_real, Real.norm_eq_abs]
      calc ‖c p‖ * (Real.exp (s.re * l p) * |l p|) = ‖c p‖ * (|l p| * Real.exp (s.re * l p)) := by ring
        _ ≤ ‖c p‖ * (δ⁻¹ * (Real.exp ((a - δ) * l p) + Real.exp ((b + δ) * l p))) :=
          mul_le_mul_of_nonneg_left this (norm_nonneg _)
        _ = _ := by ring) hint
    (.of_forall fun p s hs => (((hasDerivAt_id s).mul_const (l p : ℂ)).cexp.const_mul (c p)).congr_deriv (by simp))
  exact key.2.differentiableAt.differentiableWithinAt
theorem holo_bd (hc : AEStronglyMeasurable c μ) (hl : Measurable l) (hi : ∀ σ : ℝ, 0 < σ → Integrable (fun p => ‖c p‖ * Real.exp (σ * l p)) μ)
    (a b : ℝ) (ha : 0 < a) : ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖∫ p, c p * Complex.exp (s * l p) ∂μ‖ ≤ C := by
  have hb : 0 < max a b := ha.trans_le (le_max_left _ _)
  refine ⟨∫ p, (‖c p‖ * Real.exp (a * l p) + ‖c p‖ * Real.exp (max a b * l p)) ∂μ, fun s h1 h2 => ?_⟩
  refine norm_integral_le_of_norm_le ((hi a ha).add (hi _ hb)) (.of_forall fun p => ?_)
  rw [norm_mul, norm_exp_mul_ofReal, ← mul_add]
  exact mul_le_mul_of_nonneg_left (exp_mid h1 (h2.trans (le_max_right _ _))) (norm_nonneg _)
end abs
variable {K : Type} [Field K] [NumberField K] {T : Finset (Pl K)}
def fz (α β : IdeleGroup₃ K →* ℂˣ) (Φ : V2 K → ℂ) (s : ℂ) (p : IdeleGroup₃ K × IdeleGroup₃ K) : ℂ :=
  Φ ![ideleToAdele p.1, ideleToAdele p.2] * (α p.1 * β p.2 * (abI (p.1 * p.2) : ℂ) ^ s)
def cz (α β : IdeleGroup₃ K →* ℂˣ) (Φ : V2 K → ℂ) (p : IdeleGroup₃ K × IdeleGroup₃ K) : ℂ := Φ ![ideleToAdele p.1, ideleToAdele p.2] * (α p.1 * β p.2)
def lz (p : IdeleGroup₃ K × IdeleGroup₃ K) : ℝ := Real.log (abI (p.1 * p.2))
theorem fz_eq (α β : IdeleGroup₃ K →* ℂˣ) (Φ : V2 K → ℂ) (s : ℂ) (p : IdeleGroup₃ K × IdeleGroup₃ K) : fz α β Φ s p = cz α β Φ p * Complex.exp (s * lz p) := by
  have h : (abI (p.1 * p.2) : ℂ) ≠ 0 := by exact_mod_cast (ideleNorm_pos₂ _).ne'
  rw [fz, cz, Complex.cpow_def_of_ne_zero h, lz, Complex.ofReal_log (ideleNorm_pos₂ _).le, mul_comm s]
  ring
theorem continuous_twistedSchwartz {α β : IdeleGroup₃ K →* ℂˣ} (hα : Continuous α) (hβ : Continuous β) {Φ : V2 K → ℂ} (hΦ : IsAdelicSchwartzBruhat Φ) : Continuous (cz α β Φ) :=
  ((continuous_of_isAdelicSchwartzBruhat hΦ).comp pair_cont).mul ((Units.continuous_val.comp (hα.comp continuous_fst)).mul
    (Units.continuous_val.comp (hβ.comp continuous_snd)))
theorem measurable_lz : Measurable (lz : IdeleGroup₃ K × IdeleGroup₃ K → ℝ) := Real.measurable_log.comp continuous_ideleNorm_mul.measurable
theorem norm_twistedSchwartz {α β : IdeleGroup₃ K →* ℂˣ} (ua : ∀ a, ‖(α a : ℂ)‖ = 1) (ub : ∀ a, ‖(β a : ℂ)‖ = 1) (Φ : V2 K → ℂ) (p : IdeleGroup₃ K × IdeleGroup₃ K) :
    ‖cz α β Φ p‖ = ‖Φ ![ideleToAdele p.1, ideleToAdele p.2]‖ := by
  rw [cz, norm_mul, norm_mul, ua, ub]; simp
theorem exp_mul_logIdeleNorm_eq_rpow (σ : ℝ) (p : IdeleGroup₃ K × IdeleGroup₃ K) : Real.exp (σ * lz p) = abI (p.1 * p.2) ^ σ := by
  rw [Real.rpow_def_of_pos (ideleNorm_pos₂ _), lz, mul_comm]
theorem integrable_norm_twistedSchwartz_mul_exp (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] (T : Finset (Pl K)) {α β : IdeleGroup₃ K →* ℂˣ} (ua : ∀ a, ‖(α a : ℂ)‖ = 1) (ub : ∀ a, ‖(β a : ℂ)‖ = 1)
    {Φ : V2 K → ℂ} (hΦ : IsAdelicSchwartzBruhat Φ) (σ : ℝ) (hσ : 0 < σ) :
    Integrable (fun p => ‖cz α β Φ p‖ * Real.exp (σ * lz p)) ((m.restrict (IdelesUnitOutside T)).prod (m.restrict (IdelesUnitOutside T))) :=
  (integrable_norm_mul_ideleNorm_rpow m T hΦ hσ).congr (.of_forall fun p => by simp only [norm_twistedSchwartz ua ub, exp_mul_logIdeleNorm_eq_rpow])
theorem doubleTateIntegral_eq_integral_prod (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] {U : Set (IdeleGroup₃ K)} {α β : IdeleGroup₃ K →* ℂˣ} {Φ : V2 K → ℂ} {s : ℂ}
    (h : Integrable (fz α β Φ s) ((m.restrict U).prod (m.restrict U))) :
    DoubleTateIntegral U m α β Φ s = ∫ p, fz α β Φ s p ∂(m.restrict U).prod (m.restrict U) :=
  (integral_prod _ h).symm
theorem fz_int (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] (T : Finset (Pl K)) {α β : IdeleGroup₃ K →* ℂˣ} (hα : Continuous α) (hβ : Continuous β)
    (ua : ∀ a, ‖(α a : ℂ)‖ = 1) (ub : ∀ a, ‖(β a : ℂ)‖ = 1) {Φ : V2 K → ℂ} (hΦ : IsAdelicSchwartzBruhat Φ) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fz α β Φ s) ((m.restrict (IdelesUnitOutside T)).prod (m.restrict (IdelesUnitOutside T))) := by
  have := holo_int (continuous_twistedSchwartz hα hβ hΦ).aestronglyMeasurable measurable_lz (integrable_norm_twistedSchwartz_mul_exp m T ua ub hΦ) hs
  exact this.congr (.of_forall fun p => (fz_eq α β Φ s p).symm)
theorem differentiableOn_doubleTateIntegral (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] (T : Finset (Pl K)) {α β : IdeleGroup₃ K →* ℂˣ} (hα : Continuous α) (hβ : Continuous β)
    (ua : ∀ a, ‖(α a : ℂ)‖ = 1) (ub : ∀ a, ‖(β a : ℂ)‖ = 1) {Φ : V2 K → ℂ} (hΦ : IsAdelicSchwartzBruhat Φ) :
    DifferentiableOn ℂ (DoubleTateIntegral (IdelesUnitOutside T) m α β Φ) {s | 0 < s.re} := by
  refine (holo (continuous_twistedSchwartz hα hβ hΦ).aestronglyMeasurable measurable_lz (integrable_norm_twistedSchwartz_mul_exp m T ua ub hΦ)).congr fun s hs => ?_
  rw [doubleTateIntegral_eq_integral_prod m (fz_int m T hα hβ ua ub hΦ hs)]
  exact integral_congr_ae (.of_forall fun p => fz_eq α β Φ s p)
theorem doubleTateIntegral_bounded_on_strip (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] (T : Finset (Pl K)) {α β : IdeleGroup₃ K →* ℂˣ} (hα : Continuous α) (hβ : Continuous β)
    (ua : ∀ a, ‖(α a : ℂ)‖ = 1) (ub : ∀ a, ‖(β a : ℂ)‖ = 1) {Φ : V2 K → ℂ} (hΦ : IsAdelicSchwartzBruhat Φ) (a b : ℝ) (ha : 0 < a) :
    ∃ c, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖DoubleTateIntegral (IdelesUnitOutside T) m α β Φ s‖ ≤ c := by
  obtain ⟨C, hC⟩ := holo_bd (continuous_twistedSchwartz hα hβ hΦ).aestronglyMeasurable measurable_lz (integrable_norm_twistedSchwartz_mul_exp m T ua ub hΦ) a b ha
  refine ⟨C, fun s h1 h2 => ?_⟩
  rw [doubleTateIntegral_eq_integral_prod m (fz_int m T hα hβ ua ub hΦ (ha.trans_le h1)), integral_congr_ae (.of_forall fun p => fz_eq α β Φ s p)]
  exact hC s h1 h2
end CyclicBaseChange.E.TateIntegralConvergence
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.TateIntegralConvergence
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Lev Bd RapidDecayWithFourier)
variable {K : Type} [Field K] [NumberField K] {T : Finset (Pl K)}
theorem norm_localComponent_pair_le_one_iff (v : Pl K) (a b : AdeleRingProduct K) : ‖cv v (![a, b] : V2 K)‖ ≤ 1 ↔ ‖ev v a.2‖ ≤ 1 ∧ ‖ev v b.2‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_two]; rfl
theorem sph_eq {Φ : V2 K → ℂ} (h : IsSphericalOutside T Φ) {p q : V2 K} (e1 : inf p = inf q) (e2 : ∀ w ∈ T, cv w p = cv w q)
    (e3 : ∀ v ∉ T, ‖cv v p‖ ≤ 1 ↔ ‖cv v q‖ ≤ 1) : Φ p = Φ q := by
  by_cases c : ∀ v ∉ T, ‖cv v p‖ ≤ 1
  · exact h.2.2 p q e1 e2 fun v hv => ⟨c v hv, (e3 v hv).1 (c v hv)⟩
  · push_neg at c
    obtain ⟨v, hv, n⟩ := c
    have a : Φ p = 0 := by
      by_contra z
      exact absurd (h.2.1 p z v hv) (not_le.2 n)
    have b : Φ q = 0 := by
      by_contra z
      exact absurd ((e3 v hv).2 (h.2.1 q z v hv)) (not_le.2 n)
    rw [a, b]
theorem shift1 {Φ : V2 K → ℂ} (h : IsSphericalOutside T Φ) {t x : IdeleGroup₃ K} (y : IdeleGroup₃ K) (h1 : t.1 = 1) (h2 : ∀ v ∈ T, ev v t.2.val = 1)
    (h3 : ∀ v, ‖ev v t.2.val‖ ≤ 1) (hx : x ∈ IdelesUnitOutside T) : Φ ![ideleToAdele (t * x), ideleToAdele y] = Φ ![ideleToAdele x, ideleToAdele y] := by
  have hinf : (ideleToAdele (t * x)).1 = (ideleToAdele x).1 := by
    show (ideleToAdele (((t.1 * x.1, t.2 * x.2)) : IdeleGroup₃ K)).1 = _
    rw [h1, one_mul]; rfl
  have hv : ∀ v, ev v (ideleToAdele (t * x)).2 = ev v t.2.val * ev v (ideleToAdele x).2 := fun v => by
    show ev v ((t.2 * x.2 : (FiniteAdeles₄ K)ˣ) : FiniteAdeles₄ K) = _
    rw [Units.val_mul, map_mul]; rfl
  refine sph_eq h (funext fun i => ?_) (fun w hw => funext fun i => ?_) fun v hv' => ?_
  · fin_cases i
    · exact hinf
    · rfl
  · fin_cases i
    · show ev w (ideleToAdele (t * x)).2 = ev w (ideleToAdele x).2
      rw [hv, h2 w hw, one_mul]
    · rfl
  · rw [norm_localComponent_pair_le_one_iff, norm_localComponent_pair_le_one_iff, hv]
    have a : ‖ev v (ideleToAdele x).2‖ = 1 := hx v hv'
    rw [norm_mul, a, mul_one]
    exact ⟨fun k => ⟨le_rfl, k.2⟩, fun k => ⟨h3 v, k.2⟩⟩
theorem shift2 {Φ : V2 K → ℂ} (h : IsSphericalOutside T Φ) {t y : IdeleGroup₃ K} (x : IdeleGroup₃ K) (h1 : t.1 = 1) (h2 : ∀ v ∈ T, ev v t.2.val = 1)
    (h3 : ∀ v, ‖ev v t.2.val‖ ≤ 1) (hy : y ∈ IdelesUnitOutside T) : Φ ![ideleToAdele x, ideleToAdele (t * y)] = Φ ![ideleToAdele x, ideleToAdele y] := by
  have hinf : (ideleToAdele (t * y)).1 = (ideleToAdele y).1 := by
    show (ideleToAdele (((t.1 * y.1, t.2 * y.2)) : IdeleGroup₃ K)).1 = _
    rw [h1, one_mul]; rfl
  have hv : ∀ v, ev v (ideleToAdele (t * y)).2 = ev v t.2.val * ev v (ideleToAdele y).2 := fun v => by
    show ev v ((t.2 * y.2 : (FiniteAdeles₄ K)ˣ) : FiniteAdeles₄ K) = _
    rw [Units.val_mul, map_mul]; rfl
  refine sph_eq h (funext fun i => ?_) (fun w hw => funext fun i => ?_) fun v hv' => ?_
  · fin_cases i
    · rfl
    · exact hinf
  · fin_cases i
    · rfl
    · show ev w (ideleToAdele (t * y)).2 = ev w (ideleToAdele y).2
      rw [hv, h2 w hw, one_mul]
  · rw [norm_localComponent_pair_le_one_iff, norm_localComponent_pair_le_one_iff, hv]
    have a : ‖ev v (ideleToAdele y).2‖ = 1 := hy v hv'
    rw [norm_mul, a, mul_one]
    exact ⟨fun k => ⟨k.1, le_rfl⟩, fun k => ⟨k.1, h3 v⟩⟩
def pw (w : Pl K) : IdeleGroup₃ K := localIdeleEmbedding₂ w (SymplecticTransfer.unif w)
theorem uniformizerIdele_pow_fst (w : Pl K) (k : ℕ) : (pw w ^ k).1 = 1 := by
  show (pw w).1 ^ k = 1
  have : (pw w).1 = 1 := rfl
  rw [this, one_pow]
theorem eval_uniformizerIdele_pow (w v : Pl K) (k : ℕ) : ev v (pw w ^ k).2.val = (ev v (pw w).2.val) ^ k := by
  show ev v (((pw w).2 ^ k : (FiniteAdeles₄ K)ˣ) : FiniteAdeles₄ K) = _
  rw [Units.val_pow_eq_pow_val, map_pow]
theorem norm_eval_uniformizerIdele_self (w : Pl K) : ‖ev w (pw w).2.val‖ = (SymplecticTransfer.qv w)⁻¹ := by rw [pw, eval_localIdele_self₂, SymplecticTransfer.norm_unif]
theorem eval_uniformizerIdele_of_ne {w v : Pl K} (h : v ≠ w) : ev v (pw w).2.val = 1 := eval_localIdele_of_ne₂ w v _ h
theorem norm_eval_uniformizerIdele_pow_le_one (w v : Pl K) (k : ℕ) : ‖ev v (pw w ^ k).2.val‖ ≤ 1 := by
  rw [eval_uniformizerIdele_pow, norm_pow]
  refine pow_le_one₀ (norm_nonneg _) ?_
  by_cases e : v = w
  · subst e; rw [norm_eval_uniformizerIdele_self]; exact inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ v).le
  · rw [eval_uniformizerIdele_of_ne e]; simp
theorem eval_uniformizerIdele_pow_eq_one_of_notMem {w : Pl K} (hw : w ∉ T) (k : ℕ) : ∀ v ∈ T, ev v (pw w ^ k).2.val = 1 := fun v hv => by
  rw [eval_uniformizerIdele_pow, eval_uniformizerIdele_of_ne (fun e : v = w => hw (by rw [← e]; exact hv)), one_pow]
def UniformizerPowerCoset (T : Finset (Pl K)) (w : Pl K) (k : ℕ) : Set (IdeleGroup₃ K) := {x | (pw w ^ k)⁻¹ * x ∈ IdelesUnitOutside T}
theorem measurableSet_Ck (w : Pl K) (k : ℕ) : MeasurableSet (UniformizerPowerCoset T w k) :=
  isClosed_UT.measurableSet.preimage (measurable_const_mul _)
theorem norm_ev_of_mem_Ck {w : Pl K} (hw : w ∉ T) {k : ℕ} {x : IdeleGroup₃ K} (hx : x ∈ UniformizerPowerCoset T w k) : ‖ev w x.2.val‖ = (SymplecticTransfer.qv w)⁻¹ ^ k := by
  have h : ‖ev w ((pw w ^ k)⁻¹ * x).2.val‖ = 1 := hx w hw
  have e : x = pw w ^ k * ((pw w ^ k)⁻¹ * x) := by group
  rw [e]
  have : ev w (pw w ^ k * ((pw w ^ k)⁻¹ * x)).2.val = ev w (pw w ^ k).2.val * ev w ((pw w ^ k)⁻¹ * x).2.val := by
    rw [Prod.snd_mul, Units.val_mul, map_mul]
  rw [this, norm_mul, h, mul_one, eval_uniformizerIdele_pow, norm_pow, norm_eval_uniformizerIdele_self]
theorem pairwise_disjoint_Ck {w : Pl K} (hw : w ∉ T) : Pairwise (Function.onFun Disjoint (UniformizerPowerCoset T w)) := fun k l n =>
  Set.disjoint_left.2 fun x h1 h2 => n (by
    have q := SymplecticTransfer.one_lt_residueCard₇ w
    have e := (norm_ev_of_mem_Ck hw h1).symm.trans (norm_ev_of_mem_Ck hw h2)
    exact pow_right_injective₀ (inv_pos.2 (by linarith)) (by
      exact (inv_lt_one_of_one_lt₀ q).ne) e)
theorem Ck_subset_UT_insert {w : Pl K} (k : ℕ) : UniformizerPowerCoset T w k ⊆ IdelesUnitOutside (insert w T) := fun x hx v hv => by
  have hv' : v ≠ w ∧ v ∉ T := by simpa [not_or] using hv
  have h : ‖ev v ((pw w ^ k)⁻¹ * x).2.val‖ = 1 := hx v hv'.2
  have e : x = pw w ^ k * ((pw w ^ k)⁻¹ * x) := by group
  rw [e]
  have : ev v (pw w ^ k * ((pw w ^ k)⁻¹ * x)).2.val = ev v (pw w ^ k).2.val * ev v ((pw w ^ k)⁻¹ * x).2.val := by
    rw [Prod.snd_mul, Units.val_mul, map_mul]
  rw [this, norm_mul, h, mul_one, eval_uniformizerIdele_pow, eval_uniformizerIdele_of_ne hv'.1, one_pow, norm_one]
theorem exists_mem_Ck_of_norm_le_one {w : Pl K} (hw : w ∉ T) {x : IdeleGroup₃ K} (hx : x ∈ IdelesUnitOutside (insert w T)) (h : ‖ev w x.2.val‖ ≤ 1) : ∃ k, x ∈ UniformizerPowerCoset T w k := by
  obtain ⟨j, u, hu, e⟩ := SymplecticTransfer.exists_unif_zpow (Units.map (ev w).toMonoidHom x.2)
  have e' : ev w x.2.val = ((SymplecticTransfer.unif w ^ j * u : (Fv K w)ˣ) : Fv K w) := congrArg Units.val e
  have q1 := SymplecticTransfer.one_lt_residueCard₇ w
  have en : ‖ev w x.2.val‖ = SymplecticTransfer.qv w ^ (-j) := by
    rw [e', Units.val_mul, norm_mul, hu, mul_one, SymplecticTransfer.norm_unif_zpow]
  have j0 : 0 ≤ j := by
    by_contra c
    have : 1 < SymplecticTransfer.qv w ^ (-j) := one_lt_zpow₀ q1 (by omega)
    rw [en] at h; linarith
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le j0
  refine ⟨k, fun v hv => ?_⟩
  have m : ∀ (z y : IdeleGroup₃ K), ev v (z * y).2.val = ev v z.2.val * ev v y.2.val := fun z y => by
    rw [Prod.snd_mul, Units.val_mul, map_mul]
  have ik : ‖ev v (pw w ^ k)⁻¹.2.val‖ * ‖ev v (pw w ^ k).2.val‖ = 1 := by
    rw [mul_comm]; exact nrm_mul_inv (pw w ^ k).2 v
  rw [m, norm_mul]
  by_cases c : v = w
  · subst c
    have n1 : ‖ev v (pw v ^ k).2.val‖ = (SymplecticTransfer.qv v)⁻¹ ^ k := by rw [eval_uniformizerIdele_pow, norm_pow, norm_eval_uniformizerIdele_self]
    have n2 : ‖ev v x.2.val‖ = (SymplecticTransfer.qv v)⁻¹ ^ k := by
      rw [en, _root_.zpow_neg, zpow_natCast, inv_pow]
    rw [n2, ← n1, ik]
  · have : ‖ev v x.2.val‖ = 1 := hx v (by simp [c, hv])
    rw [this, mul_one]
    rw [eval_uniformizerIdele_pow, eval_uniformizerIdele_of_ne c, one_pow, norm_one, mul_one] at ik
    exact ik
end CyclicBaseChange.E.TateIntegralConvergence
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.TateIntegralConvergence
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Lev Bd RapidDecayWithFourier)
variable {K : Type} [Field K] [NumberField K] {T : Finset (Pl K)}
theorem geo (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] {w : Pl K} (hw : w ∉ T) (H : IdeleGroup₃ K → ℂ) {c : ℂ} (hc : ‖c‖ < 1)
    (hi : IntegrableOn H (IdelesUnitOutside (insert w T)) m) (hz : ∀ x ∈ IdelesUnitOutside (insert w T), 1 < ‖ev w x.2.val‖ → H x = 0)
    (hh : ∀ x ∈ IdelesUnitOutside T, ∀ k : ℕ, H (pw w ^ k * x) = c ^ k * H x) :
    ∫ x in IdelesUnitOutside (insert w T), H x ∂m = (1 - c)⁻¹ * ∫ x in IdelesUnitOutside T, H x ∂m := by
  have sub : ⋃ k, UniformizerPowerCoset T w k ⊆ IdelesUnitOutside (insert w T) := iUnion_subset Ck_subset_UT_insert
  have e1 : ∫ x in IdelesUnitOutside (insert w T), H x ∂m = ∫ x in ⋃ k, UniformizerPowerCoset T w k, H x ∂m :=
    setIntegral_eq_of_subset_of_forall_diff_eq_zero isClosed_UT.measurableSet sub fun x hx =>
      hz x hx.1 (not_le.1 fun h => hx.2 (mem_iUnion.2 (exists_mem_Ck_of_norm_le_one hw hx.1 h)))
  have piece : ∀ k, ∫ x in UniformizerPowerCoset T w k, H x ∂m = c ^ k * ∫ x in IdelesUnitOutside T, H x ∂m := fun k => by
    rw [← integral_indicator (measurableSet_Ck w k), ← integral_mul_left_eq_self _ (pw w ^ k),
      ← integral_indicator isClosed_UT.measurableSet, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ IdelesUnitOutside T
    · have : pw w ^ k * x ∈ UniformizerPowerCoset T w k := by
        show (pw w ^ k)⁻¹ * (pw w ^ k * x) ∈ IdelesUnitOutside T
        simpa using hx
      simp only [indicator_of_mem this, indicator_of_mem hx, hh x hx k]
    · have : pw w ^ k * x ∉ UniformizerPowerCoset T w k := fun h => hx (by
        have h' : (pw w ^ k)⁻¹ * (pw w ^ k * x) ∈ IdelesUnitOutside T := h
        simpa using h')
      simp only [indicator_of_notMem this, indicator_of_notMem hx, mul_zero]
  have hs := hasSum_integral_iUnion (μ := m) (fun k => measurableSet_Ck w k) (pairwise_disjoint_Ck hw) (hi.mono_set sub)
  simp only [piece] at hs
  have g := (hasSum_geometric_of_norm_lt_one hc).mul_right (∫ x in IdelesUnitOutside T, H x ∂m)
  rw [e1]; exact hs.unique g
theorem inv_pow_mul_cpow {q : ℝ} (hq : 1 < q) (s : ℂ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (((q⁻¹ ^ k * t : ℝ)) : ℂ) ^ s = ((q : ℂ) ^ (-s)) ^ k * (t : ℂ) ^ s := by
  have q0 : 0 ≤ q := by linarith
  have b : (((q⁻¹ : ℝ)) : ℂ) ^ s = (q : ℂ) ^ (-s) := by
    rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg q0]; exact Real.pi_pos.ne), Complex.cpow_neg]
  induction k with
  | zero => simp
  | succ k ih =>
    have e : q⁻¹ ^ (k + 1) * t = q⁻¹ * (q⁻¹ ^ k * t) := by ring
    rw [e, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (inv_nonneg.2 q0) (by positivity), ih, b]; ring
theorem ideleNorm_uniformizerIdele (w : Pl K) : abI (pw w) = (SymplecticTransfer.qv w)⁻¹ := by rw [pw, ideleNorm_localIdeleInclusion, SymplecticTransfer.norm_unif]
theorem fz_shift1 {Φ : V2 K → ℂ} (h : IsSphericalOutside T Φ) {w : Pl K} (hw : w ∉ T) (α β : IdeleGroup₃ K →* ℂˣ) (s : ℂ) {x : IdeleGroup₃ K} (hx : x ∈ IdelesUnitOutside T) (y : IdeleGroup₃ K) (k : ℕ) :
    fz α β Φ s (pw w ^ k * x, y) = (α (pw w) * (SymplecticTransfer.qv w : ℂ) ^ (-s)) ^ k * fz α β Φ s (x, y) := by
  simp only [fz]
  rw [shift1 h y (uniformizerIdele_pow_fst w k) (eval_uniformizerIdele_pow_eq_one_of_notMem hw k) (fun v => norm_eval_uniformizerIdele_pow_le_one w v k) hx, mul_assoc (pw w ^ k), ideleNorm_mul₃, idelicNorm_pow, ideleNorm_uniformizerIdele,
    inv_pow_mul_cpow (SymplecticTransfer.one_lt_residueCard₇ w) s k (ideleNorm_pos₂ _).le, map_mul α, map_pow α]
  push_cast; ring
theorem fz_shift2 {Φ : V2 K → ℂ} (h : IsSphericalOutside T Φ) {w : Pl K} (hw : w ∉ T) (α β : IdeleGroup₃ K →* ℂˣ) (s : ℂ) (x : IdeleGroup₃ K) {y : IdeleGroup₃ K} (hy : y ∈ IdelesUnitOutside T) (k : ℕ) :
    fz α β Φ s (x, pw w ^ k * y) = (β (pw w) * (SymplecticTransfer.qv w : ℂ) ^ (-s)) ^ k * fz α β Φ s (x, y) := by
  simp only [fz]
  rw [shift2 h x (uniformizerIdele_pow_fst w k) (eval_uniformizerIdele_pow_eq_one_of_notMem hw k) (fun v => norm_eval_uniformizerIdele_pow_le_one w v k) hy, mul_left_comm x, ideleNorm_mul₃, idelicNorm_pow, ideleNorm_uniformizerIdele,
    inv_pow_mul_cpow (SymplecticTransfer.one_lt_residueCard₇ w) s k (ideleNorm_pos₂ _).le, map_mul β, map_pow β]
  push_cast; ring
theorem tateIntegrand_eq_zero_of_one_lt_norm_fst {Φ : V2 K → ℂ} (h : IsSphericalOutside T Φ) {w : Pl K} (hw : w ∉ T) (α β : IdeleGroup₃ K →* ℂˣ) (s : ℂ) {x : IdeleGroup₃ K} (hx : 1 < ‖ev w x.2.val‖) (y : IdeleGroup₃ K) :
    fz α β Φ s (x, y) = 0 := by
  have : Φ ![ideleToAdele x, ideleToAdele y] = 0 := by
    by_contra z
    exact absurd ((norm_localComponent_pair_le_one_iff w _ _).1 (h.2.1 _ z w hw)).1 (not_le.2 hx)
  simp [fz, this]
theorem tateIntegrand_eq_zero_of_one_lt_norm_snd {Φ : V2 K → ℂ} (h : IsSphericalOutside T Φ) {w : Pl K} (hw : w ∉ T) (α β : IdeleGroup₃ K →* ℂˣ) (s : ℂ) (x : IdeleGroup₃ K) {y : IdeleGroup₃ K} (hy : 1 < ‖ev w y.2.val‖) :
    fz α β Φ s (x, y) = 0 := by
  have : Φ ![ideleToAdele x, ideleToAdele y] = 0 := by
    by_contra z
    exact absurd ((norm_localComponent_pair_le_one_iff w _ _).1 (h.2.1 _ z w hw)).2 (not_le.2 hy)
  simp [fz, this]
theorem nrm_lt {a : ℂ} {q : ℝ} (hq : 1 < q) (ha : ‖a‖ = 1) {s : ℂ} (hs : 0 < s.re) : ‖a * (q : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_mul, ha, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  exact Real.rpow_lt_one_of_one_lt_of_neg hq (by simpa using hs)
theorem UT_subset_UT_insert {w : Pl K} : IdelesUnitOutside T ⊆ (IdelesUnitOutside (insert w T) : Set (IdeleGroup₃ K)) := fun x hx v hv => hx v fun c => hv (Finset.mem_insert_of_mem c)
theorem step (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] {w : Pl K} (hw : w ∉ T) {α β : IdeleGroup₃ K →* ℂˣ} (hα : Continuous α) (hβ : Continuous β)
    (ua : ∀ a, ‖(α a : ℂ)‖ = 1) (ub : ∀ a, ‖(β a : ℂ)‖ = 1) {Φ : V2 K → ℂ} (hS : IsAdelicSchwartzBruhat Φ) (h : IsSphericalOutside T Φ) {s : ℂ} (hs : 0 < s.re) :
    DoubleTateIntegral (IdelesUnitOutside (insert w T)) m α β Φ s = DoubleTateIntegral (IdelesUnitOutside T) m α β Φ s *
      ((1 - α (localIdeleEmbedding₂ w (SymplecticTransfer.unif w)) * (SymplecticTransfer.qv w : ℂ) ^ (-s)) * (1 - β (localIdeleEmbedding₂ w (SymplecticTransfer.unif w)) * (SymplecticTransfer.qv w : ℂ) ^ (-s)))⁻¹ := by
  have q := SymplecticTransfer.one_lt_residueCard₇ w
  have I := fz_int m (insert w T) hα hβ ua ub hS hs
  set U' := IdelesUnitOutside (insert w T) with hU'
  have ae := ae_mono (Measure.restrict_mono (UT_subset_UT_insert (w := w) (T := T)) le_rfl) I.prod_right_ae
  have inner : ∀ᵐ x ∂m.restrict (IdelesUnitOutside T), ∫ y in U', fz α β Φ s (x, y) ∂m =
      (1 - β (pw w) * (SymplecticTransfer.qv w : ℂ) ^ (-s))⁻¹ * ∫ y in IdelesUnitOutside T, fz α β Φ s (x, y) ∂m := by
    filter_upwards [ae] with x hx
    exact geo m hw (fun y => fz α β Φ s (x, y)) (nrm_lt q (ub _) hs) hx (fun y _ hy => tateIntegrand_eq_zero_of_one_lt_norm_snd h hw α β s x hy)
      fun y hy k => fz_shift2 h hw α β s x hy k
  have outer := geo m hw (fun x => ∫ y in U', fz α β Φ s (x, y) ∂m) (c := α (pw w) * (SymplecticTransfer.qv w : ℂ) ^ (-s)) (nrm_lt q (ua _) hs)
    I.integral_prod_left (fun x _ hx => by
      simp only [tateIntegrand_eq_zero_of_one_lt_norm_fst h hw α β s hx]; simp)
    fun x hx k => by
      simp only [fz_shift1 h hw α β s hx _ k]
      exact integral_const_mul _ _
  have e : DoubleTateIntegral U' m α β Φ s = ∫ x in U', ∫ y in U', fz α β Φ s (x, y) ∂m ∂m := rfl
  have e' : DoubleTateIntegral (IdelesUnitOutside T) m α β Φ s = ∫ x in IdelesUnitOutside T, ∫ y in IdelesUnitOutside T, fz α β Φ s (x, y) ∂m ∂m := rfl
  rw [e, outer, integral_congr_ae inner, integral_const_mul, ← e', mul_inv]
  show _ = _ * ((1 - α (pw w) * (SymplecticTransfer.qv w : ℂ) ^ (-s))⁻¹ * (1 - β (pw w) * (SymplecticTransfer.qv w : ℂ) ^ (-s))⁻¹)
  ring
end CyclicBaseChange.E.TateIntegralConvergence
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.TateIntegralConvergence
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Lev Bd RapidDecayWithFourier)
variable {K : Type} [Field K] [NumberField K] {T : Finset (Pl K)}
theorem sph_mono {Φ : V2 K → ℂ} (h : IsSphericalOutside T Φ) {T1 : Finset (Pl K)} (hT : T ⊆ T1) : IsSphericalOutside T1 Φ :=
  ⟨fun w hw => h.1 w fun c => hw (hT c), fun p hp w hw => h.2.1 p hp w fun c => hw (hT c), fun p q e1 e2 e3 =>
    sph_eq h e1 (fun w hw => e2 w (hT hw)) fun v hv => by
      by_cases c : v ∈ T1
      · rw [e2 v c]
      · exact ⟨fun _ => (e3 v c).2, fun _ => (e3 v c).1⟩⟩
def gL (α β : IdeleGroup₃ K →* ℂˣ) (s : ℂ) (w : Pl K) : ℂ :=
  ((1 - α (localIdeleEmbedding₂ w (SymplecticTransfer.unif w)) * (SymplecticTransfer.qv w : ℂ) ^ (-s)) * (1 - β (localIdeleEmbedding₂ w (SymplecticTransfer.unif w)) * (SymplecticTransfer.qv w : ℂ) ^ (-s)))⁻¹
theorem ZU_union_eq_mul_prod (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] {α β : IdeleGroup₃ K →* ℂˣ} (hα : Continuous α) (hβ : Continuous β)
    (ua : ∀ a, ‖(α a : ℂ)‖ = 1) (ub : ∀ a, ‖(β a : ℂ)‖ = 1) {Φ : V2 K → ℂ} (hS : IsAdelicSchwartzBruhat Φ) (h : IsSphericalOutside T Φ) {s : ℂ} (hs : 0 < s.re)
    (D : Finset (Pl K)) (hD : Disjoint D T) : DoubleTateIntegral (IdelesUnitOutside (D ∪ T)) m α β Φ s = DoubleTateIntegral (IdelesUnitOutside T) m α β Φ s * ∏ w ∈ D, gL α β s w := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert w D hw ih =>
    have hD' : Disjoint D T := hD.mono_left (Finset.subset_insert _ _)
    have hwT : w ∉ T := Finset.disjoint_left.1 hD (Finset.mem_insert_self _ _)
    have hw' : w ∉ D ∪ T := by simp [hw, hwT]
    rw [Finset.insert_union, step m hw' hα hβ ua ub hS (sph_mono h Finset.subset_union_right) hs, ih hD', Finset.prod_insert hw]
    simp only [gL]; ring
theorem fz_norm {α β : IdeleGroup₃ K →* ℂˣ} (ua : ∀ a, ‖(α a : ℂ)‖ = 1) (ub : ∀ a, ‖(β a : ℂ)‖ = 1) (Φ : V2 K → ℂ) (s : ℂ) (p : IdeleGroup₃ K × IdeleGroup₃ K) :
    ‖fz α β Φ s p‖ = ‖Φ ![ideleToAdele p.1, ideleToAdele p.2]‖ * abI (p.1 * p.2) ^ s.re := by
  rw [fz_eq, norm_mul, norm_exp_mul_ofReal, norm_twistedSchwartz ua ub, exp_mul_logIdeleNorm_eq_rpow]
theorem fz_meas {α β : IdeleGroup₃ K →* ℂˣ} (hα : Continuous α) (hβ : Continuous β) {Φ : V2 K → ℂ} (hS : IsAdelicSchwartzBruhat Φ) (s : ℂ) (μ : Measure (IdeleGroup₃ K × IdeleGroup₃ K)) :
    AEStronglyMeasurable (fz α β Φ s) μ :=
  (holo_meas (continuous_twistedSchwartz hα hβ hS).aestronglyMeasurable measurable_lz s).congr (.of_forall fun p => (fz_eq α β Φ s p).symm)
def C1 (K : Type) [Field K] [NumberField K] : UnitaryIdeleCharacterPair K where
  χ₁ := 1
  χ₂ := 1
  c₁ := continuous_const
  c₂ := continuous_const
  u₁ a := by simp
  u₂ a := by simp
  rat a := by simp
  unr v x h := by simp
theorem fz_intU (ws : VoronoiSumProperties) (m : Measure (IdeleGroup₃ K)) [hm : m.IsHaarMeasure] {α β : IdeleGroup₃ K →* ℂˣ} (hα : Continuous α) (hβ : Continuous β)
    (ua : ∀ a, ‖(α a : ℂ)‖ = 1) (ub : ∀ a, ‖(β a : ℂ)‖ = 1) {Φ : V2 K → ℂ} (hS : IsAdelicSchwartzBruhat Φ) {s : ℂ} (hs : 1 < s.re) :
    Integrable (fz α β Φ s) (m.prod m) := by
  obtain ⟨N, N0, hk⟩ := (Sch.fs hS).sb.bd
  obtain ⟨k, c, h⟩ := ws K (C1 K) m N hm N0 s.re hs
  obtain ⟨C, hC, -⟩ := hk k
  have := (h Φ C (continuous_of_isAdelicSchwartzBruhat hS) hC).2.2.2.1
  exact this.mono' (fz_meas hα hβ hS s _) (.of_forall fun p => (fz_norm ua ub Φ s p).le)
theorem doubleTateIntegral_eq_setIntegral (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] {U : Set (IdeleGroup₃ K)} {α β : IdeleGroup₃ K →* ℂˣ} {Φ : V2 K → ℂ} {s : ℂ}
    (h : Integrable (fz α β Φ s) (m.prod m)) : DoubleTateIntegral U m α β Φ s = ∫ p in U ×ˢ U, fz α β Φ s p ∂m.prod m := by
  have h' : Integrable (fz α β Φ s) ((m.restrict U).prod (m.restrict U)) := by
    rw [Measure.prod_restrict]; exact h.restrict
  rw [doubleTateIntegral_eq_integral_prod m h', Measure.prod_restrict]
theorem euler (ws : VoronoiSumProperties) (m : Measure (IdeleGroup₃ K)) [hm : m.IsHaarMeasure] {α β : IdeleGroup₃ K →* ℂˣ} (hα : Continuous α) (hβ : Continuous β)
    (ua : ∀ a, ‖(α a : ℂ)‖ = 1) (ub : ∀ a, ‖(β a : ℂ)‖ = 1) {Φ : V2 K → ℂ} (hS : IsAdelicSchwartzBruhat Φ) (h : IsSphericalOutside T Φ) {s : ℂ} (hs : 1 < s.re) :
    ∃ e, e ≠ 0 ∧ HasProd (fun w : {w // w ∉ T} => ((1 - α (localIdeleEmbedding₂ w.1 (SymplecticTransfer.unif w.1)) * (SymplecticTransfer.qv w.1 : ℂ) ^ (-s)) *
      (1 - β (localIdeleEmbedding₂ w.1 (SymplecticTransfer.unif w.1)) * (SymplecticTransfer.qv w.1 : ℂ) ^ (-s)))⁻¹) e ∧ DoubleTateIntegral Set.univ m α β Φ s = DoubleTateIntegral (IdelesUnitOutside T) m α β Φ s * e := by
  have s0 : 0 < s.re := by linarith
  have sm : ∀ {γ : IdeleGroup₃ K →* ℂˣ}, (∀ a, ‖(γ a : ℂ)‖ = 1) → Summable fun w : {w // w ∉ T} => -((γ (localIdeleEmbedding₂ w.1 (SymplecticTransfer.unif w.1)) : ℂ) * (SymplecticTransfer.qv w.1 : ℂ) ^ (-s)) := fun {γ} u => by
    refine Summable.of_norm ((SymplecticTransfer.summable_residueCard_rpow_neg₂ hs).subtype (fun w => w ∉ T) |>.congr fun w => ?_)
    simp only [Function.comp]
    rw [norm_neg, norm_mul, u, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [SymplecticTransfer.one_lt_residueCard₇ w.1])]
    simp
  have l1 := Complex.summable_log_one_add_of_summable (sm ua)
  have l2 := Complex.summable_log_one_add_of_summable (sm ub)
  have hsum := (l1.neg.sub l2).hasSum.cexp
  set L := ∑' b : {w // w ∉ T}, (-Complex.log (1 + -((α (localIdeleEmbedding₂ b.1 (SymplecticTransfer.unif b.1)) : ℂ) * (SymplecticTransfer.qv b.1 : ℂ) ^ (-s))) -
    Complex.log (1 + -((β (localIdeleEmbedding₂ b.1 (SymplecticTransfer.unif b.1)) : ℂ) * (SymplecticTransfer.qv b.1 : ℂ) ^ (-s)))) with hL
  have hp : HasProd (fun w : {w // w ∉ T} => ((1 - α (localIdeleEmbedding₂ w.1 (SymplecticTransfer.unif w.1)) * (SymplecticTransfer.qv w.1 : ℂ) ^ (-s)) *
      (1 - β (localIdeleEmbedding₂ w.1 (SymplecticTransfer.unif w.1)) * (SymplecticTransfer.qv w.1 : ℂ) ^ (-s)))⁻¹) (Complex.exp L) := by
    convert hsum using 1
    funext w
    have q := SymplecticTransfer.one_lt_residueCard₇ w.1
    have a1 : 1 - (α (localIdeleEmbedding₂ w.1 (SymplecticTransfer.unif w.1)) : ℂ) * (SymplecticTransfer.qv w.1 : ℂ) ^ (-s) ≠ 0 := fun e => by
      have := nrm_lt q (ua (localIdeleEmbedding₂ w.1 (SymplecticTransfer.unif w.1))) s0
      rw [← sub_eq_zero.1 e, norm_one] at this; exact lt_irrefl _ this
    have a2 : 1 - (β (localIdeleEmbedding₂ w.1 (SymplecticTransfer.unif w.1)) : ℂ) * (SymplecticTransfer.qv w.1 : ℂ) ^ (-s) ≠ 0 := fun e => by
      have := nrm_lt q (ub (localIdeleEmbedding₂ w.1 (SymplecticTransfer.unif w.1))) s0
      rw [← sub_eq_zero.1 e, norm_one] at this; exact lt_irrefl _ this
    simp only [Function.comp]
    rw [← sub_eq_add_neg, ← sub_eq_add_neg, Complex.exp_sub, Complex.exp_neg, Complex.exp_log a1, Complex.exp_log a2, mul_inv,
      div_eq_mul_inv]
  refine ⟨Complex.exp L, Complex.exp_ne_zero _, hp, ?_⟩
  have I := fz_intU ws m hα hβ ua ub hS hs
  let Dd : Finset {w // w ∉ T} → Finset (Pl K) := fun S => S.image Subtype.val
  let A : Finset {w // w ∉ T} → Set (IdeleGroup₃ K × IdeleGroup₃ K) := fun S => IdelesUnitOutside (Dd S ∪ T) ×ˢ IdelesUnitOutside (Dd S ∪ T)
  have Am : ∀ S, MeasurableSet (A S) := fun S => isClosed_UT.measurableSet.prod isClosed_UT.measurableSet
  have anti : ∀ {T1 T2 : Finset (Pl K)}, T1 ⊆ T2 → (IdelesUnitOutside T1 : Set (IdeleGroup₃ K)) ⊆ IdelesUnitOutside T2 := fun h x hx v hv => hx v fun c => hv (h c)
  have mono : Monotone A := fun S S' hSS => by
    have := anti (Finset.union_subset_union_left (Finset.image_subset_image hSS) : Dd S ∪ T ⊆ Dd S' ∪ T)
    exact Set.prod_mono this this
  have un : ⋃ S, A S = univ := eq_univ_of_forall fun p => by
    let F : Finset (Pl K) := (finite_mulSupport_norm_ev p.1.2).toFinset ∪ (finite_mulSupport_norm_ev p.2.2).toFinset
    have key : ∀ v, v ∉ Dd (F.subtype fun w => w ∉ T) ∪ T → v ∉ F := fun v hv c => hv (by
      by_cases t : v ∈ T
      · exact Finset.mem_union_right _ t
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨⟨v, t⟩, by simpa using c, rfl⟩))
    refine mem_iUnion.2 ⟨F.subtype fun w => w ∉ T, ⟨fun v hv => ?_, fun v hv => ?_⟩⟩
    · have := key v hv
      by_contra c
      exact this (Finset.mem_union_left _ ((finite_mulSupport_norm_ev p.1.2).mem_toFinset.2 c))
    · have := key v hv
      by_contra c
      exact this (Finset.mem_union_right _ ((finite_mulSupport_norm_ev p.2.2).mem_toFinset.2 c))
  have t1 := tendsto_setIntegral_of_monotone (μ := m.prod m) Am mono I.integrableOn
  rw [un, setIntegral_univ] at t1
  have e1 : ∀ S, ∫ p in A S, fz α β Φ s p ∂m.prod m = DoubleTateIntegral (IdelesUnitOutside T) m α β Φ s * ∏ w ∈ S, gL α β s w.1 := fun S => by
    rw [← doubleTateIntegral_eq_setIntegral m I, ZU_union_eq_mul_prod m hα hβ ua ub hS h s0 _ (Finset.disjoint_left.2 fun v hv c => by
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hv
      exact u.2 c), Finset.prod_image fun a _ b _ e => Subtype.ext e]
  have t2 : Tendsto (fun S : Finset {w // w ∉ T} => ∏ w ∈ S, gL α β s w.1) atTop (𝓝 (Complex.exp L)) := by
    have := hp
    rwa [HasProd, SummationFilter.unconditional_filter] at this
  have t3 := t2.const_mul (DoubleTateIntegral (IdelesUnitOutside T) m α β Φ s)
  simp only [← e1] at t3
  have e2 : DoubleTateIntegral Set.univ m α β Φ s = ∫ p, fz α β Φ s p ∂m.prod m := by
    rw [doubleTateIntegral_eq_setIntegral m I, univ_prod_univ, setIntegral_univ]
  rw [e2]; exact tendsto_nhds_unique t1 t3
end CyclicBaseChange.E.TateIntegralConvergence
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.TateIntegralConvergence
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Lev Bd RapidDecayWithFourier)
variable {K : Type} [Field K] [NumberField K] {T : Finset (Pl K)}
def InvertibleAtInfinity (K : Type) [Field K] [NumberField K] : Set (ArchimedeanCompletionProduct K) := {a | (∀ w, a.1 w ≠ 0) ∧ ∀ w, a.2 w ≠ 0}
theorem measurableSet_Ua : MeasurableSet (InvertibleAtInfinity K) := by
  have : InvertibleAtInfinity K = (⋂ w, {a : ArchimedeanCompletionProduct K | a.1 w ≠ 0}) ∩ ⋂ w, {a : ArchimedeanCompletionProduct K | a.2 w ≠ 0} := by ext a; simp [InvertibleAtInfinity]
  rw [this]
  exact (MeasurableSet.iInter fun w => (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet).inter
    (MeasurableSet.iInter fun w => (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet)
def scU (a : InvertibleAtInfinity K) : IdeleGroup₃ K := ((fun w => Units.mk0 (a.1.1 w) (a.2.1 w), fun w => Units.mk0 (a.1.2 w) (a.2.2 w)), 1)
theorem continuous_invertibleAtInfinityToIdele : Continuous (scU : InvertibleAtInfinity K → IdeleGroup₃ K) := by
  refine Continuous.prodMk (Continuous.prodMk (continuous_pi fun w => ?_) (continuous_pi fun w => ?_)) continuous_const
  · exact Units.isEmbedding_val₀.continuous_iff.2 ((continuous_apply w).comp (continuous_fst.comp continuous_subtype_val))
  · exact Units.isEmbedding_val₀.continuous_iff.2 ((continuous_apply w).comp (continuous_snd.comp continuous_subtype_val))
def scA (a : ArchimedeanCompletionProduct K) : IdeleGroup₃ K := if h : a ∈ InvertibleAtInfinity K then scU ⟨a, h⟩ else 1
theorem measurable_infinitePartIdele : Measurable (scA : ArchimedeanCompletionProduct K → IdeleGroup₃ K) :=
  Measurable.dite (f := scU) (g := fun _ => 1) continuous_invertibleAtInfinityToIdele.measurable measurable_const measurableSet_Ua
def localIdeleOrOne (w : Pl K) (z : Fv K w) : IdeleGroup₃ K := if h : z ≠ 0 then localIdeleEmbedding₂ w (Units.mk0 z h) else 1
theorem measurable_jf (w : Pl K) : Measurable (localIdeleOrOne w : Fv K w → IdeleGroup₃ K) := by
  refine measurable_of_continuousOn_compl_singleton 0 ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous fun z : ({0}ᶜ : Set (Fv K w)) => localIdeleEmbedding₂ w (Units.mk0 z.1 (z.2 : z.1 ≠ 0)) :=
    (continuous_localIdeleInclusion w).comp (Units.isEmbedding_val₀.continuous_iff.2 continuous_subtype_val)
  refine hc.congr fun z => ?_
  show _ = localIdeleOrOne w z.1
  have h : z.1 ≠ 0 := z.2
  rw [localIdeleOrOne, dif_pos h]
def sc (T : Finset (Pl K)) (a : AdeleRingProduct K) : IdeleGroup₃ K := scA a.1 * ∏ w ∈ T, localIdeleOrOne w (ev w a.2)
theorem sc_meas : Measurable (sc T : AdeleRingProduct K → IdeleGroup₃ K) :=
  (measurable_infinitePartIdele.comp measurable_fst).mul (Finset.measurable_prod _ fun w _ =>
    (measurable_jf w).comp ((ev_cont w).comp continuous_snd).measurable)
theorem finitePlaceIdele_fst (w : Pl K) (z : Fv K w) : (localIdeleOrOne w z).1 = 1 := by
  unfold localIdeleOrOne; split_ifs <;> rfl
def evH (v : Pl K) : IdeleGroup₃ K →* Fv K v := (ev v).toMonoidHom.comp ((Units.coeHom _).comp (MonoidHom.snd _ _))
theorem evalHom_apply₂ (v : Pl K) (x : IdeleGroup₃ K) : evH v x = ev v x.2.val := rfl
theorem evalHom_finitePlaceIdele_of_ne {v w : Pl K} (h : v ≠ w) (z : Fv K w) : evH v (localIdeleOrOne w z) = 1 := by
  unfold localIdeleOrOne; split_ifs
  · exact eval_localIdele_of_ne₂ w v _ h
  · exact map_one _
theorem evalHom_finitePlaceIdele_self (w : Pl K) {z : Fv K w} (h : z ≠ 0) : evH w (localIdeleOrOne w z) = z := by
  unfold localIdeleOrOne; rw [dif_pos h]; exact eval_localIdele_self₂ w _
theorem infinitePartIdele_snd (a : ArchimedeanCompletionProduct K) : (scA a).2 = 1 := by
  unfold scA; split_ifs <;> rfl
theorem sc_fst (T : Finset (Pl K)) (a : AdeleRingProduct K) : (sc T a).1 = (scA a.1).1 := by
  have : (∏ w ∈ T, localIdeleOrOne w (ev w a.2)).1 = 1 := by
    rw [Prod.fst_prod]; exact Finset.prod_eq_one fun w _ => finitePlaceIdele_fst w _
  show (scA a.1).1 * (∏ w ∈ T, localIdeleOrOne w (ev w a.2)).1 = _
  rw [this, mul_one]
theorem eval_section_eq_prod_finitePlaceIdele (a : AdeleRingProduct K) (v : Pl K) : ev v (sc T a).2.val = ∏ w ∈ T, evH v (localIdeleOrOne w (ev w a.2)) := by
  rw [← map_prod, ← evalHom_apply₂, sc, map_mul, evalHom_apply₂ v (scA a.1), infinitePartIdele_snd]; simp
theorem sc_out (a : AdeleRingProduct K) {v : Pl K} (hv : v ∉ T) : ev v (sc T a).2.val = 1 := by
  rw [eval_section_eq_prod_finitePlaceIdele]; exact Finset.prod_eq_one fun w hw => evalHom_finitePlaceIdele_of_ne (fun e : v = w => hv (by rw [e]; exact hw)) _
theorem sc_in (a : AdeleRingProduct K) {v : Pl K} (hv : v ∈ T) (h : ev v a.2 ≠ 0) : ev v (sc T a).2.val = ev v a.2 := by
  rw [eval_section_eq_prod_finitePlaceIdele, Finset.prod_eq_single_of_mem v hv fun w _ e => evalHom_finitePlaceIdele_of_ne e.symm _, evalHom_finitePlaceIdele_self v h]
theorem sc_inf {a : AdeleRingProduct K} (h : a.1 ∈ InvertibleAtInfinity K) : (ideleToAdele (sc T a)).1 = a.1 := by
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · show ((sc T a).1.1 w : ℝ) = _
    rw [sc_fst, scA, dif_pos h]; rfl
  · show ((sc T a).1.2 w : ℂ) = _
    rw [sc_fst, scA, dif_pos h]; rfl
theorem idele_ext {x y : IdeleGroup₃ K} (h1 : (ideleToAdele x).1 = (ideleToAdele y).1) (h2 : ∀ v, ev v x.2.val = ev v y.2.val) : x = y :=
  LocalHarmonicAnalysis.FlathNumberField.injective_vI (Prod.ext h1 (ext_ev h2))
theorem vI_fst_mem_Ua (x : IdeleGroup₃ K) : (ideleToAdele x).1 ∈ InvertibleAtInfinity K := ⟨fun w => (x.1.1 w).ne_zero, fun w => (x.1.2 w).ne_zero⟩
theorem ev_ne (x : IdeleGroup₃ K) (v : Pl K) : ev v x.2.val ≠ 0 := fun e => by
  have := nrm_mul_inv x.2 v
  rw [e, norm_zero, zero_mul] at this; exact zero_ne_one this
def Tr (T : Finset (Pl K)) : Subgroup (IdeleGroup₃ K) where
  carrier := {x | ∀ v, v ∉ T → ev v x.2.val = 1}
  mul_mem' {x y} hx hy v hv := by
    have := hx v hv; have := hy v hv; simp_all
  one_mem' v hv := by simp
  inv_mem' {x} hx v hv := by
    have h : ev v x.2.val * ev v (x⁻¹).2.val = 1 := by
      rw [← map_mul]; exact (by simp)
    rw [hx v hv, one_mul] at h; exact h
theorem sc_Tr (a : AdeleRingProduct K) : sc T a ∈ Tr T := fun v hv => sc_out a hv
def InvertibleAtInfinityAndPlaces (T : Finset (Pl K)) : Set (AdeleRingProduct K) := {a | a.1 ∈ InvertibleAtInfinity K ∧ ∀ w ∈ T, ev w a.2 ≠ 0}
theorem vI_mem_Dn (x : IdeleGroup₃ K) : ideleToAdele x ∈ InvertibleAtInfinityAndPlaces T := ⟨vI_fst_mem_Ua x, fun w _ => ev_ne x w⟩
theorem Dn_mul {g : IdeleGroup₃ K} {a : AdeleRingProduct K} (h : a ∈ InvertibleAtInfinityAndPlaces T) : ideleToAdele g * a ∈ InvertibleAtInfinityAndPlaces T := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨fun w => mul_ne_zero ((vI_fst_mem_Ua g).1 w) (h1 w), fun w => mul_ne_zero ((vI_fst_mem_Ua g).2 w) (h2 w)⟩, fun w hw => ?_⟩
  show ev w (g.2.val * a.2) ≠ 0
  rw [map_mul]; exact mul_ne_zero (ev_ne g w) (h3 w hw)
theorem sc_mul {g : IdeleGroup₃ K} (hg : g ∈ Tr T) {a : AdeleRingProduct K} (h : a ∈ InvertibleAtInfinityAndPlaces T) : sc T (ideleToAdele g * a) = g * sc T a := by
  refine idele_ext ?_ fun v => ?_
  · rw [sc_inf (Dn_mul h).1, map_mul, Prod.fst_mul, Prod.fst_mul, sc_inf h.1]
  · have e : ev v (g * sc T a).2.val = ev v g.2.val * ev v (sc T a).2.val := by
      rw [Prod.snd_mul, Units.val_mul, map_mul]
    rw [e]
    by_cases hv : v ∈ T
    · rw [sc_in _ hv ((Dn_mul h).2 v hv), sc_in _ hv (h.2 v hv)]
      show ev v (g.2.val * a.2) = _
      rw [map_mul]
    · rw [sc_out _ hv, sc_out _ hv, hg v hv, one_mul]
def pr (T : Finset (Pl K)) (x : IdeleGroup₃ K) : IdeleGroup₃ K := sc T (ideleToAdele x)
theorem ideleProjection_mul_left {g : IdeleGroup₃ K} (hg : g ∈ Tr T) (x : IdeleGroup₃ K) : pr T (g * x) = g * pr T x := by
  rw [pr, map_mul, sc_mul hg (vI_mem_Dn x)]; rfl
theorem ideleProjection_eq_self {g : IdeleGroup₃ K} (hg : g ∈ Tr T) : pr T g = g := by
  refine idele_ext (sc_inf (vI_fst_mem_Ua g)) fun v => ?_
  by_cases hv : v ∈ T
  · exact sc_in _ hv (ev_ne g v)
  · rw [pr, sc_out _ hv, hg v hv]
theorem measurable_ideleProjection : Measurable (pr T : IdeleGroup₃ K → IdeleGroup₃ K) := sc_meas.comp LocalHarmonicAnalysis.FlathNumberField.continuous_vI.measurable
theorem pr_mem_UT (x : IdeleGroup₃ K) : pr T x ∈ IdelesUnitOutside T := fun v hv => by rw [pr, sc_out _ hv, norm_one]
theorem lv_pr_eq_lv (v : InfiniteAndFinsetPlaces T) (x : IdeleGroup₃ K) : lv T v (pr T x) = lv T v x := by
  have e : (ideleToAdele (pr T x)).1 = (ideleToAdele x).1 := sc_inf (vI_fst_mem_Ua x)
  rcases v with (w | w) | w
  · exact congrArg (fun z : ArchimedeanCompletionProduct K => |z.1 w|) e
  · exact congrArg (fun z : ArchimedeanCompletionProduct K => ‖z.2 w‖) e
  · show ‖ev w.1 (pr T x).2.val‖ = _
    rw [pr, sc_in _ w.2 (ev_ne x w.1)]; rfl
theorem ideleNorm_ideleProjection {x : IdeleGroup₃ K} (hx : x ∈ IdelesUnitOutside T) : abI (pr T x) = abI x := by
  rw [ideleNorm_eq_prod_localAbs (pr_mem_UT x), ideleNorm_eq_prod_localAbs hx]; simp only [lv_pr_eq_lv]
theorem nullR (w : RP K) : RankinSelbergTheory.μR K {a | a.1 w = 0} = 0 := by
  let l : ArchimedeanCompletionProduct K →ₗ[ℝ] ℝ := (LinearMap.proj w).comp (LinearMap.fst ℝ _ _)
  refine Measure.addHaar_submodule _ (LinearMap.ker l) fun e => ?_
  have : (Pi.single w (1 : ℝ), (0 : CP K → ℂ)) ∈ LinearMap.ker l := e ▸ Submodule.mem_top
  simp [l] at this
theorem measure_complexCoord_eq_zero_null (w : CP K) : RankinSelbergTheory.μR K {a | a.2 w = 0} = 0 := by
  let l : ArchimedeanCompletionProduct K →ₗ[ℝ] ℂ := (LinearMap.proj w).comp (LinearMap.snd ℝ _ _)
  refine Measure.addHaar_submodule _ (LinearMap.ker l) fun e => ?_
  have : ((0 : RP K → ℝ), (Pi.single w (1 : ℂ))) ∈ LinearMap.ker l := e ▸ Submodule.mem_top
  simp [l] at this
end CyclicBaseChange.E.TateIntegralConvergence
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.TateIntegralConvergence
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Lev Bd RapidDecayWithFourier μR μF)
variable {K : Type} [Field K] [NumberField K] {T : Finset (Pl K)}
theorem measurableSet_eval_eq_zero (w : Pl K) : MeasurableSet {a : FiniteAdeles₄ K | ev w a = 0} :=
  (isClosed_eq (ev_cont w) continuous_const).measurableSet
theorem measure_eval_eq_zero_inter_lattice_null (w : Pl K) {N : ℕ} (hN : 0 < N) : μF K ({a : FiniteAdeles₄ K | ev w a = 0} ∩ {y | (N : FiniteAdeles₄ K) * y ∈ IntegralFiniteAdeles₃ K}) = 0 := by
  set Z := {a : FiniteAdeles₄ K | ev w a = 0} ∩ {y | (N : FiniteAdeles₄ K) * y ∈ IntegralFiniteAdeles₃ K} with hZ
  have hKc := RankinSelbergTheory.isCompact_finiteAdele_level (K := K) hN
  have Zm : MeasurableSet Z := (measurableSet_eval_eq_zero w).inter hKc.measurableSet
  let t : ℕ → FiniteAdeles₄ K := fun k => upd w 0 ((SymplecticTransfer.unif w ^ k : (Fv K w)ˣ) : Fv K w)
  have tO : ∀ k, t k ∈ IntegralFiniteAdeles₃ K := fun k => mem_integralFiniteAdeles.2 fun v => by
    by_cases e : v = w
    · subst e
      rw [ev_update_self]
      have := SymplecticTransfer.norm_unif_zpow v (k : ℤ)
      rw [zpow_natCast] at this
      rw [this, _root_.zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (SymplecticTransfer.one_lt_residueCard₇ v).le)
    · rw [ev_update_ne e]; simp
  let S : ℕ → Set (FiniteAdeles₄ K) := fun k => (fun y => y - t k) ⁻¹' Z
  have Sm : ∀ k, MeasurableSet (S k) := fun k => Zm.preimage (measurable_sub_const _)
  have Sc : ∀ k, μF K (S k) = μF K Z := fun k => by
    simp only [S, sub_eq_add_neg]; exact measure_preimage_add_right _ _ _
  have hw : ∀ k {y}, y ∈ S k → ev w y = ((SymplecticTransfer.unif w ^ k : (Fv K w)ˣ) : Fv K w) := fun k y hy => by
    have : ev w (y - t k) = 0 := hy.1
    rw [map_sub, ev_update_self, sub_eq_zero] at this; exact this
  have dj : Pairwise (Function.onFun Disjoint S) := fun k l n => Set.disjoint_left.2 fun y h1 h2 => n (by
    have e := (hw k h1).symm.trans (hw l h2)
    have e' := congrArg (fun z : Fv K w => ‖z‖) e
    have a := SymplecticTransfer.norm_unif_zpow w (k : ℤ)
    have b := SymplecticTransfer.norm_unif_zpow w (l : ℤ)
    rw [zpow_natCast] at a b
    simp only [a, b] at e'
    have q := SymplecticTransfer.one_lt_residueCard₇ w
    have := zpow_right_injective₀ (by linarith : 0 < SymplecticTransfer.qv w) (by linarith : SymplecticTransfer.qv w ≠ 1) e'
    omega)
  have sub : (⋃ k, S k) ⊆ {y | (N : FiniteAdeles₄ K) * y ∈ IntegralFiniteAdeles₃ K} := iUnion_subset fun k y hy => by
    have h1 : (N : FiniteAdeles₄ K) * (y - t k) ∈ IntegralFiniteAdeles₃ K := hy.2
    have h2 := add_mem h1 (mul_mem (natCast_mem (IntegralFiniteAdeles₃ K) N) (tO k))
    rwa [← mul_add, sub_add_cancel] at h2
  by_contra c
  have top : μF K (⋃ k, S k) = ⊤ := by
    rw [measure_iUnion dj Sm]
    simp only [Sc]
    exact ENNReal.tsum_const_eq_top_of_ne_zero c
  exact absurd ((measure_mono sub).trans_lt hKc.measure_lt_top) (by rw [top]; exact lt_irrefl _)
theorem measure_eval_eq_zero_null (w : Pl K) : μF K {a : FiniteAdeles₄ K | ev w a = 0} = 0 := by
  refine measure_mono_null (t := ⋃ N : ℕ, ({a : FiniteAdeles₄ K | ev w a = 0} ∩ {y | ((N + 1 : ℕ) : FiniteAdeles₄ K) * y ∈ IntegralFiniteAdeles₃ K})) (fun a ha => ?_)
    (measure_iUnion_null fun N => measure_eval_eq_zero_inter_lattice_null w N.succ_pos)
  obtain ⟨N, N0, h⟩ := RankinSelbergTheory.den_one a
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero N0.ne'
  exact mem_iUnion.2 ⟨M, ha, h⟩
theorem Dn_compl : ((μR K).prod (μF K)) (InvertibleAtInfinityAndPlaces T)ᶜ = 0 := by
  have sub : (InvertibleAtInfinityAndPlaces T)ᶜ ⊆ (⋃ w : RP K, {a : ArchimedeanCompletionProduct K | a.1 w = 0} ×ˢ univ) ∪ (⋃ w : CP K, {a : ArchimedeanCompletionProduct K | a.2 w = 0} ×ˢ univ) ∪
      ⋃ w ∈ T, univ ×ˢ {a : FiniteAdeles₄ K | ev w a = 0} := fun a ha => by
    by_contra c
    simp only [mem_union, mem_iUnion, mem_prod, mem_univ, and_true, true_and, not_or, not_exists, exists_prop] at c
    exact ha ⟨⟨c.1.1, c.1.2⟩, fun w hw hz => c.2 w ⟨hw, hz⟩⟩
  refine measure_mono_null sub (measure_union_null (measure_union_null (measure_iUnion_null fun w => ?_) (measure_iUnion_null fun w => ?_))
    (measure_biUnion_null_iff T.countable_toSet |>.2 fun w _ => ?_))
  · rw [Measure.prod_prod, nullR, zero_mul]
  · rw [Measure.prod_prod, measure_complexCoord_eq_zero_null, zero_mul]
  · rw [Measure.prod_prod, measure_eval_eq_zero_null, mul_zero]
def D2 (T : Finset (Pl K)) : Set (V2 K) := {p | ∀ i, p i ∈ InvertibleAtInfinityAndPlaces T}
theorem D2_ae : ∀ᵐ p ∂μV K (Fin 2), p ∈ D2 T := by
  have h : μV K (Fin 2) (⋃ i, Function.eval i ⁻¹' (InvertibleAtInfinityAndPlaces T)ᶜ) = 0 :=
    measure_iUnion_null fun i => Measure.pi_eval_preimage_null _ Dn_compl
  refine measure_mono_null (fun p hp => ?_) h
  by_contra c
  exact hp fun i => by
    by_contra n
    exact c (mem_iUnion.2 ⟨i, n⟩)
end CyclicBaseChange.E.TateIntegralConvergence
end
end
