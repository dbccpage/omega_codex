import Gln.AnabelianGeometry.TeichmullerForms.Prym.Values
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.RiemannRoch

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym.RiemannSurface
open Rigidity Filter Set Topology
open scoped Manifold ContDiff

variable {F E : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F] [Field E] [Algebra ℂ E]
  [IsFunctionField ℂ E] {v : Place ℂ F} {f t : F} {c : ℂ}

instance instTopologicalSpacePlaceComplex : TopologicalSpace (Place ℂ F) :=
  .generateFrom {s | ∃ (f : F) (U : Set ℂ), IsOpen U ∧ s = {v | f ∈ v.ring ∧ v.eval f ∈ U}}

theorem isOpen_eval_mem (f : F) {U : Set ℂ} (hU : IsOpen U) :
    IsOpen {v : Place ℂ F | f ∈ v.ring ∧ v.eval f ∈ U} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, U, hU, rfl⟩

theorem eventually_mem_ring (hf : f ∈ v.ring) : ∀ᶠ w in 𝓝 v, f ∈ w.ring :=
  mem_of_superset ((isOpen_eval_mem f isOpen_univ).mem_nhds ⟨hf, trivial⟩) fun _ h => h.1

theorem continuousAt_eval (hf : f ∈ v.ring) : ContinuousAt (fun w : Place ℂ F => w.eval f) v :=
  tendsto_nhds.2 fun _ hU hv => mem_of_superset ((isOpen_eval_mem f hU).mem_nhds ⟨hf, hv⟩) fun _ h => h.2

theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {p : ι → Place ℂ F} :
    Tendsto p l (𝓝 v) ↔ ∀ f ∈ v.ring, Tendsto (fun i => (p i).eval f) l (𝓝 (v.eval f)) := by
  refine ⟨fun h f hf => (continuousAt_eval hf).tendsto.comp h, fun h =>
    TopologicalSpace.tendsto_nhds_generateFrom_iff.2 ?_⟩
  rintro _ ⟨f, U, hU, rfl⟩ ⟨hf, hv⟩
  have hc := v.algebraMap_mem (v.eval f - 1)
  filter_upwards [(h f hf).eventually (hU.mem_nhds hv), (h _ (sub_mem hf hc)).eventually_ne (b₂ := 0)
    (by rw [eval_sub hf hc, eval_algebraMap]; simp)] with i hi h₀
  exact ⟨by simpa using add_mem (mem_of_eval_ne_zero h₀) ((p i).algebraMap_mem (v.eval f - 1)), hi⟩

theorem continuous_comap (φ : F →ₐ[ℂ] E) : Continuous (Place.comap φ) :=
  continuous_iff_continuousAt.2 fun w => tendsto_nhds_iff.2 fun f hf => by
    simp only [eval_comap]
    exact continuousAt_eval (v := w) hf

instance instT2SpacePlaceComplex : T2Space (Place ℂ F) := t2_iff_nhds.2 fun {v w} _ => by
  classical
  obtain ⟨f, hf⟩ := exists_forall_eval_eq {v, w} fun u => if u = w then 1 else 0
  obtain ⟨hv, ev⟩ := hf v (by simp)
  obtain ⟨hw, ew⟩ := hf w (by simp)
  simpa [ev, ew] using tendsto_nhds_unique (l := 𝓝 v ⊓ 𝓝 w) ((continuousAt_eval hv).mono_left inf_le_left)
    ((continuousAt_eval hw).mono_left inf_le_right)

def limitRing (l : Ultrafilter (Place ℂ F)) : ValuationSubring F where
  carrier := {f | ∃ c, (∀ᶠ v : Place ℂ F in l, f ∈ v.ring) ∧ Tendsto (fun v : Place ℂ F => v.eval f) l (𝓝 c)}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨_, hf, ha⟩ ⟨_, hh, hb⟩ => ⟨_, (hf.and hh).mono fun _ h => add_mem h.1 h.2,
    (ha.add hb).congr' ((hf.and hh).mono fun _ h => (eval_add h.1 h.2).symm)⟩
  mul_mem' := fun ⟨_, hf, ha⟩ ⟨_, hh, hb⟩ => ⟨_, (hf.and hh).mono fun _ h => mul_mem h.1 h.2,
    (ha.mul hb).congr' ((hf.and hh).mono fun _ h => (eval_mul h.1 h.2).symm)⟩
  neg_mem' := fun {f} ⟨_, hf, ha⟩ => ⟨_, hf.mono fun _ => neg_mem,
    ha.neg.congr fun v => by simpa using (eval_smul v (-1) f).symm⟩
  mem_or_inv_mem' f := by
    have lim (f : F) (h : ∀ᶠ v : Place ℂ F in l, f ∈ v.ring ∧ ‖v.eval f‖ ≤ 1) :
        ∃ c, (∀ᶠ v : Place ℂ F in l, f ∈ v.ring) ∧ Tendsto (fun v : Place ℂ F => v.eval f) l (𝓝 c) := by
      obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds' (l.map (·.eval f))
        (Ultrafilter.mem_map.2 (h.mono fun _ h => mem_closedBall_zero_iff.2 h.2))
      exact ⟨c, h.mono fun _ h => h.1, hc⟩
    refine (l.eventually_or.1 (.of_forall fun v => ?_)).imp (lim f) (lim f⁻¹)
    by_cases h : v.eval f = 0
    · simpa [eval_inv, h] using v.ring.mem_or_inv_mem f
    refine (le_total ‖v.eval f‖ 1).imp (⟨mem_of_eval_ne_zero h, ·⟩) fun h₁ => ⟨mem_of_eval_ne_zero ?_, ?_⟩
    · simpa [eval_inv]
    · simpa [eval_inv] using inv_le_one_of_one_le₀ h₁

instance instCompactSpacePlaceComplex : CompactSpace (Place ℂ F) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun l _ => ?_⟩
  have key {f : F} (hf : f ∈ limitRing l) : ∃ c, Tendsto (fun v : Place ℂ F => v.eval f) l (𝓝 c) ∧
      (f - algebraMap ℂ F c ≠ 0 → (f - algebraMap ℂ F c)⁻¹ ∉ limitRing l) := by
    obtain ⟨c, hf, hc⟩ := hf
    refine ⟨c, hc, fun h₀ ⟨d, hh, hd⟩ => ?_⟩
    suffices (c - c) * d = 1 by simp at this
    refine tendsto_nhds_unique_of_eventuallyEq ((hc.sub_const c).mul hd) tendsto_const_nhds ?_
    filter_upwards [hf, hh] with v hf hh
    simpa [h₀, eval_sub hf (v.algebraMap_mem c)] using (eval_mul (sub_mem hf (v.algebraMap_mem c)) hh).symm
  obtain ⟨v, hv⟩ : ∃ v : Place ℂ F, v.ring = limitRing l := by
    refine ⟨⟨limitRing l, fun h => ?_, fun c => ⟨c, by simp [Place.algebraMap_mem]⟩⟩, rfl⟩
    obtain ⟨x, hx, -⟩ := IsFunctionField.exists_transcendental (k := ℂ) (F := F)
    obtain ⟨c, -, hc⟩ := key (f := x) (by simp [h])
    exact hc (sub_algebraMap_ne_zero hx c) (by simp [h])
  refine ⟨v, trivial, (tendsto_nhds_iff (p := id)).2 fun f hf => ?_⟩
  obtain ⟨c, hc, h⟩ := key (hv ▸ hf)
  rwa [(v.eval_eq_iff hf (c := c)).2]
  simpa [valuation_lt_one_iff, or_iff_not_imp_left, ← hv, ← v.ord_nonneg_iff] using h

def fibre (t : F) (c : ℂ) : Finset (Place ℂ F) :=
  {v ∈ (principalDivisor ℂ (t - algebraMap ℂ F c)).support | 0 < v.ord (t - algebraMap ℂ F c)}

theorem mem_fibre : v ∈ fibre t c ↔ 0 < v.ord (t - algebraMap ℂ F c) := by
  simpa [fibre] using fun h => h.ne'

theorem inv_mem_of_notMem_fibre (h : v ∉ fibre t c) : (t - algebraMap ℂ F c)⁻¹ ∈ v.ring := by
  simpa [← v.ord_nonneg_iff, mem_fibre] using h

theorem eventually_forall_fibre (ht : Transcendental ℂ t) {P : Place ℂ F → Prop}
    (h : ∀ v ∈ fibre t c, ∀ᶠ w in 𝓝 v, P w) : ∀ᶠ z in 𝓝 c, ∀ w ∈ fibre t z, P w := by
  refine (isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun z w => w ∈ fibre t z → P w) fun v _ => ?_).mono fun z hz w => hz w trivial
  by_cases hv : v ∈ fibre t c
  · exact ((h v hv).prod_inr_nhds c).mono fun _ h _ => h
  have hy := inv_mem_of_notMem_fibre hv
  have : ContinuousAt (fun p : ℂ × Place ℂ F => (p.1 - c) * p.2.eval (t - algebraMap ℂ F c)⁻¹) (c, v) :=
    .mul (by fun_prop) (continuousAt_eval hy).snd'
  filter_upwards [this.eventually_ne (y := 1) (by simp), (eventually_mem_ring hy).prod_inr_nhds c]
    with ⟨z, w⟩ h₁ hy hw
  obtain ⟨tm, e⟩ := mem_and_eval_of_ord_pos (mem_fibre.1 hw)
  refine (h₁ ?_).elim
  simpa [sub_algebraMap_ne_zero ht c, eval_sub tm (w.algebraMap_mem c), e] using
    (eval_mul (sub_mem tm (w.algebraMap_mem c)) hy).symm

open WithZero in
theorem continuousAt_residue {y : F} (hy : y ∈ v.ring) (t f : F) :
    ContinuousAt (fun z => v.residue t (f / (1 - algebraMap ℂ F (z - c) * y))) c := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, v.valuation f ≤ exp (canonicalDivisor ℂ t v + n) :=
    ⟨(log (v.valuation f) - canonicalDivisor ℂ t v).toNat, le_exp_log.trans (exp_le_exp.2 (by omega))⟩
  have near : ∀ᶠ z in 𝓝 c, 1 - (z - c) * v.eval y ≠ 0 := ContinuousAt.eventually_ne (by fun_prop) (by simp)
  have unit : ∀ᶠ z in 𝓝 c, v.eval (1 - algebraMap ℂ F (z - c) * y) ≠ 0 := near.mono fun z hz => by
    rwa [eval_sub (one_mem _) (mul_mem (v.algebraMap_mem _) hy), ← Algebra.smul_def, eval_smul, eval_one]
  induction n generalizing f with
  | zero =>
    refine (continuousAt_const (y := 0)).congr (unit.mono fun z hz => (v.residue_eq_zero ?_).symm)
    rw [map_div₀, eval_ne_zero_iff_valuation.1 hz]
    simpa using hn
  | succ n ih =>
    have := ih (f * (y - algebraMap ℂ F (v.eval y))) (by
      rw [map_mul]
      refine (mul_le_mul' hn (valuation_le_exp_neg_one (valuation_sub_eval_lt hy))).trans ?_
      rw [← exp_add, exp_le_exp]
      omega)
    refine ((((continuous_sub_right c).continuousAt.mul this).const_add (v.residue t f)).div
      (g := fun z => 1 - (z - c) * v.eval y) (by fun_prop) (by simp)).congr ?_
    filter_upwards [near, unit] with z h₁ h₂
    simp only [Pi.div_apply, Pi.mul_apply]
    rw [div_eq_iff h₁, mul_comm _ (1 - _), ← smul_eq_mul (z - c), ← smul_eq_mul (1 - _), ← map_smul,
      ← map_smul, ← map_add]
    have := (eval_ne_zero_iff.1 h₂).1
    generalize z - c = d at this
    congr 1
    simp only [Algebra.smul_def, map_sub, map_mul, map_one]
    field_simp
    ring

def trace (t : F) (a : Place ℂ F → ℂ) (z : ℂ) : ℂ := ∑ v ∈ fibre t z, v.ord (t - algebraMap ℂ F z) * a v

theorem continuousAt_trace_eval (ht : Transcendental ℂ t) (hf : ∀ v ∈ fibre t c, f ∈ v.ring) :
    ContinuousAt (trace t fun v => v.eval f) c := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset (Place ℂ F), ∀ v, v ∉ s ↔ t ∈ v.ring ∧ f ∈ v.ring :=
    ⟨(eventually_cofinite.1 ((eventually_cofinite_mem ℂ t).and (eventually_cofinite_mem ℂ f))).toFinset,
      by simp⟩
  have tm {z v} (hv : v ∈ fibre t z) := (mem_and_eval_of_ord_pos (mem_fibre.1 hv)).1
  have : ContinuousAt (fun z => ∑ v ∈ s, v.residue t (f / (t - algebraMap ℂ F z))) c := by
    refine tendsto_finsetSum _ fun v hv => (continuousAt_residue (c := c) (inv_mem_of_notMem_fibre
      fun h => (hs v).2 ⟨tm h, hf v h⟩ hv) t (f / (t - algebraMap ℂ F c))).congr (.of_forall fun z => ?_)
    dsimp only
    rw [div_div, mul_sub, mul_left_comm, mul_inv_cancel₀ (sub_algebraMap_ne_zero ht c)]
    simp
  refine this.neg.congr ?_
  filter_upwards [eventually_forall_fibre ht fun v hv => eventually_mem_ring (hf v hv)] with z hz
  have := sum_residue (s := s ∪ fibre t z) (x := t) (f := f / (t - algebraMap ℂ F z)) fun v hv => by
    rw [Finset.notMem_union, hs] at hv
    rw [div_eq_mul_inv]
    exact v.residue_eq_zero_of_mem hv.1.1 (mul_mem hv.1.2 (inv_mem_of_notMem_fibre hv.2))
  rw [Finset.sum_union (Finset.disjoint_right.2 fun v hv => (hs v).2 ⟨tm hv, hz v hv⟩)] at this
  exact (neg_eq_of_add_eq_zero_right this).trans
    (Finset.sum_congr rfl fun v hv => residue_div_sub (mem_fibre.1 hv).ne' (hz v hv))

theorem continuousAt_trace (ht : Transcendental ℂ t) {a : Place ℂ F → ℂ}
    (ha : ∀ v ∈ fibre t c, ContinuousAt a v) : ContinuousAt (trace t a) c := by
  obtain ⟨f, hf⟩ := exists_forall_eval_eq (fibre t c) a
  have small : (fun z => trace t a z - trace t (·.eval f) z) =o[𝓝 c] trace t (·.eval 1) := by
    refine .of_bound fun ε hε => ?_
    filter_upwards [eventually_forall_fibre ht fun v hv =>
      ((ha v hv).sub (continuousAt_eval (hf v hv).1)).norm.eventually_le_const (u := ε)
        (by simpa [hf v hv])] with z hz
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hε.le)
    simp only [trace, ← Finset.sum_sub_distrib, ← mul_sub, Complex.re_sum, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun v hv => ?_
    have : (0 : ℝ) < v.ord (t - algebraMap ℂ F z) := mod_cast mem_fibre.1 hv
    simpa [abs_of_pos this, mul_comm ε] using mul_le_mul_of_nonneg_left (hz v hv) this.le
  have e : trace t (·.eval f) c = trace t a c := Finset.sum_congr rfl fun v hv => by simp [hf v hv]
  simpa [ContinuousAt, e] using (small.tendsto_zero_of_tendsto
    (continuousAt_trace_eval ht fun _ _ => one_mem _)).add (continuousAt_trace_eval ht fun v hv => (hf v hv).1)

open Classical in
theorem exists_eventually_sum_ord (ht : Transcendental ℂ t) (hv : v ∈ fibre t c) {V : Set (Place ℂ F)}
    (hV : V ∈ 𝓝 v) : ∃ U ∈ 𝓝 v, U ⊆ V ∧ ∀ᶠ z in 𝓝 c,
      ∑ w ∈ fibre t z with w ∈ U, w.ord (t - algebraMap ℂ F z) = v.ord (t - algebraMap ℂ F c) := by
  obtain ⟨U, hU, cl, sub⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem hV (((fibre t c).erase v).isClosed.compl_mem_nhds (by simp)))
  have out (w) (hw : w ∈ fibre t c) (h : w ≠ v) : w ∉ U := fun hU => (sub hU).2 (Finset.mem_erase.2 ⟨h, hw⟩)
  refine ⟨U, hU, fun w hw => (sub hw).1, ?_⟩
  have := continuousAt_trace ht (c := c) (a := fun w => if w ∈ U then 1 else 0) fun w hw => by
    obtain rfl | h := eq_or_ne w v
    · exact EventuallyEq.continuousAt (y := 1) (eventually_of_mem hU fun _ h => by simp [h])
    · exact EventuallyEq.continuousAt (y := 0)
        (eventually_of_mem (cl.compl_mem_nhds (out w hw h)) fun _ h => by simpa using h)
  replace : ContinuousAt (fun z => ∑ w ∈ fibre t z with w ∈ U, w.ord (t - algebraMap ℂ F z)) c := by
    rw [Complex.isometry_intCast.isEmbedding.isInducing.continuousAt_iff]
    exact this.congr (.of_forall fun z => by simp [trace, Finset.sum_filter])
  rwa [ContinuousAt, nhds_discrete ℤ, tendsto_pure,
    Finset.sum_eq_single_of_mem v (by simp [hv, mem_of_mem_nhds hU]) (by grind)] at this

theorem image_eval_mem_nhds (ht : Transcendental ℂ t) (hv : t ∈ v.ring) {V : Set (Place ℂ F)} (hV : V ∈ 𝓝 v) :
    (fun w : Place ℂ F => w.eval t) '' V ∈ 𝓝 (v.eval t) := by
  classical
  have pos := (ord_sub_pos_iff ht).2 ⟨hv, rfl⟩
  obtain ⟨U, -, sub, h⟩ := exists_eventually_sum_ord ht (mem_fibre.2 pos) hV
  filter_upwards [h] with z hz
  obtain ⟨w, hw⟩ := Finset.nonempty_of_sum_ne_zero (hz.trans_ne pos.ne')
  rw [Finset.mem_filter, mem_fibre, ord_sub_pos_iff ht] at hw
  exact ⟨w, sub hw.2, hw.1.2⟩

theorem isOpen_image_eval (ht : Transcendental ℂ t) {V : Set (Place ℂ F)} (hV : IsOpen V)
    (h : ∀ v ∈ V, t ∈ v.ring) : IsOpen ((fun w : Place ℂ F => w.eval t) '' V) :=
  isOpen_iff_mem_nhds.2 (forall_mem_image.2 fun v hv => image_eval_mem_nhds ht (h v hv) (hV.mem_nhds hv))

instance instConnectedSpacePlaceComplex : ConnectedSpace (Place ℂ F) := by
  refine connectedSpace_iff_clopen.2 ⟨inferInstance, fun s hs => or_iff_not_imp_right.2 fun h => ?_⟩
  obtain ⟨v, hv⟩ := (ne_univ_iff_exists_notMem s).1 h
  obtain ⟨f, hf, e⟩ := exists_mem_sections_valuation_eq (D := .single v (2 * genus ℂ F + 1))
    (by rw [Finsupp.degree_single]; omega) v
  have tr : Transcendental ℂ f := v.transcendental_of_ord_ne_zero (by
    rw [Place.ord, e, WithZero.log_exp, Finsupp.single_eq_same]
    omega)
  have reg (w) (hw : w ∈ s) : f ∈ w.ring := w.valuation_le_one_iff.1 <| (hf w).trans_eq <| by
    rw [Finsupp.single_eq_of_ne (by grind), WithZero.exp_zero]
  have := hs.1.isCompact.image_of_continuousOn fun w hw => (continuousAt_eval (reg w hw)).continuousWithinAt
  exact image_eq_empty.1
    ((isClopen_iff.1 ⟨this.isClosed, isOpen_image_eval tr hs.2 reg⟩).resolve_right this.ne_univ)

theorem exists_chart (ht : v.ord t = 1) : ∃ e : OpenPartialHomeomorph (Place ℂ F) ℂ, v ∈ e.source ∧
    (∀ w, e w = w.eval t) ∧ ∀ w ∈ e.source, w.ord (t - algebraMap ℂ F (w.eval t)) = 1 := by
  classical
  have tr := v.transcendental_of_ord_ne_zero (f := t) (by omega)
  have tm : t ∈ v.ring := v.ord_nonneg_iff.1 (by omega)
  have pos {w : Place ℂ F} (h : t ∈ w.ring) := (ord_sub_pos_iff tr).2 ⟨h, rfl⟩
  obtain ⟨U, hU, reg, h⟩ := exists_eventually_sum_ord tr (mem_fibre.2 (pos tm)) (eventually_mem_ring tm)
  obtain ⟨V, hV, op, hv⟩ := eventually_nhds_iff.1 (((continuousAt_eval tm).eventually h).and hU)
  have reg (w) (hw : w ∈ V) : t ∈ w.ring := reg (hV w hw).2
  have key (w) (hw : w ∈ V) (s : Finset (Place ℂ F)) (hs : ∀ u ∈ s, u ∈ V ∧ u.eval t = w.eval t) :
      ∑ u ∈ s, u.ord (t - algebraMap ℂ F (w.eval t)) ≤ 1 := by
    refine le_of_le_of_eq (Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_)
      fun u hu _ => ?_) ((hV w hw).1.trans ?_)
    · obtain ⟨hu, e⟩ := hs u hu
      exact Finset.mem_filter.2 ⟨mem_fibre.2 (e ▸ pos (reg u hu)), (hV u hu).2⟩
    · exact (mem_fibre.1 (Finset.mem_filter.1 hu).1).le
    · rw [eval_eq_zero_of_ord_ne_zero (by omega), map_zero, sub_zero, ht]
  have inj : InjOn (fun w : Place ℂ F => w.eval t) V := fun u hu w hw (e : u.eval t = w.eval t) => by
    by_contra ne
    have := key w hw {u, w} (by simp [hu, hw, e])
    rw [Finset.sum_pair ne] at this
    linarith [e ▸ pos (reg u hu), pos (reg w hw)]
  refine ⟨.ofContinuousOpenRestrict (inj.toPartialEquiv _ _)
    (fun w hw => (continuousAt_eval (reg w hw)).continuousWithinAt) (fun (s : Set V) hs => ?_) op, hv, fun _ => rfl,
    fun w (hw : w ∈ V) => le_antisymm (by simpa using key w hw {w} (by simpa)) (pos (reg w hw))⟩
  have := isOpen_image_eval tr (op.isOpenMap_subtype_val s hs) (forall_mem_image.2 fun w _ => reg w w.2)
  exact (congrArg IsOpen (image_image (fun w : Place ℂ F => w.eval t) Subtype.val s)).mp this

instance instChartedSpaceComplexPlace : ChartedSpace ℂ (Place ℂ F) where
  atlas := range fun v => (exists_chart (ord_uniformizer v)).choose
  chartAt v := (exists_chart (ord_uniformizer v)).choose
  mem_chart_source v := (exists_chart (ord_uniformizer v)).choose_spec.1
  chart_mem_atlas v := ⟨v, rfl⟩

theorem chartAt_apply (v w : Place ℂ F) : chartAt ℂ v w = w.eval (uniformizer v) :=
  (exists_chart (ord_uniformizer v)).choose_spec.2.1 w

theorem ord_of_mem_chartAt_source (v : Place ℂ F) : ∀ w ∈ (chartAt ℂ v).source,
    w.ord (uniformizer v - algebraMap ℂ F (w.eval (uniformizer v))) = 1 :=
  (exists_chart (ord_uniformizer v)).choose_spec.2.2

theorem hasDerivAt_eval {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {p : 𝕜 → Place ℂ F}
    {r : 𝕜} {a c : ℂ} (hp : ContinuousAt p r) (ht : (p r).ord (t - algebraMap ℂ F c) = 1)
    (ha : HasDerivAt (fun s => (p s).eval t) a r) (hf : f ∈ (p r).ring) :
    HasDerivAt (fun s => (p s).eval f) ((p r).eval (derivative ℂ t f) * a) r := by
  obtain ⟨h, hh, e, d⟩ := exists_eq_eval_add_mul ht hf
  obtain ⟨tm, hc⟩ := mem_and_eval_of_ord_pos (one_pos.trans_eq ht.symm)
  rw [← derivative_sub_algebraMap t c, d, mul_comm, hasDerivAt_iff_tendsto_slope]
  refine (ha.tendsto_slope.mul (((continuousAt_eval hh).comp hp).mono_left nhdsWithin_le_nhds)).congr'
    (nhdsWithin_le_nhds ?_)
  filter_upwards [hp.eventually (eventually_mem_ring hf), hp.eventually (eventually_mem_ring hh),
    hp.eventually (eventually_mem_ring tm)] with s hf hh tm
  have cm := (p s).algebraMap_mem
  replace e := congrArg (p s).eval e
  rw [eval_sub hf (cm _), eval_mul (sub_mem tm (cm c)) hh, eval_sub tm (cm c), eval_algebraMap,
    eval_algebraMap] at e
  simp [slope, e, hc]

theorem analyticAt_eval_symm {e : OpenPartialHomeomorph (Place ℂ F) ℂ} (he : ∀ w, e w = w.eval t)
    (ho : ∀ w ∈ e.source, w.ord (t - algebraMap ℂ F (w.eval t)) = 1) (hc : c ∈ e.target)
    (hf : f ∈ (e.symm c).ring) : AnalyticAt ℂ (fun z => (e.symm z).eval f) c := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [e.open_target.mem_nhds hc, (e.continuousAt_symm hc).eventually (eventually_mem_ring hf)]
    with z hz hf
  exact (hasDerivAt_eval (e.continuousAt_symm hz) (ho _ (e.map_target hz))
    ((hasDerivAt_id z).congr_of_eventuallyEq
      ((e.eventually_right_inverse hz).mono fun _ => (he _).symm.trans)) hf).differentiableAt

instance instIsManifoldComplexModelWithCornersSelfTopWithTopENatPlace : IsManifold 𝓘(ℂ) ω (Place ℂ F) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩ z ⟨⟨hz, hw⟩, -⟩
  refine (AnalyticAt.contDiffAt ?_).contDiffWithinAt
  exact (analyticAt_eval_symm (chartAt_apply v) (ord_of_mem_chartAt_source v) hz
    (mem_and_eval_of_ord_pos (one_pos.trans_eq (ord_of_mem_chartAt_source w _ hw).symm)).1).congr
      (.of_forall fun _ => (chartAt_apply w _).symm)

end MainClauses.AnabelianReciprocity.Forms.Prym.RiemannSurface
