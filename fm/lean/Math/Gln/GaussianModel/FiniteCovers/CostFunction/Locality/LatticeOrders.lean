import Gln.GaussianModel.FiniteCovers.CostFunction.Locality.CellSeparation
import Gln.GaussianModel.FiniteCovers.InfinitePlace.Bounds

noncomputable section
namespace FiniteCoverTheory.Cost.Locality
open GaussianFoundations GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.Rules GaussianFoundations.Crossings MeasureTheory Set Filter Topology Metric
open scoped ENNReal

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (T : Target P) {ι : Type*} {f : Z → ι} {n x M : ℝ} {v : L.Place}

def shell (Z : Flow) (n : ℝ) : Set Z := {z | |Z.pos z| < 2 / 3} ∩ {z | 1 / 2 < n * dist z 1}

theorem isOpen_shell (n) : IsOpen (shell Z n) := (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt continuous_const (by fun_prop))

def depth (P : Plane L Z) (n : ℝ) (v : L.Place) : ℝ := (P.c.κ v).real (shell Z n) * 6

theorem depth_nonneg (n v) : 0 ≤ depth P n v := by unfold depth; positivity

def cellChangeSet (f : Z → ι) (u : Z) : Set Z := {z | T.B.ψ z ≠ 0 ∧ T.B.ψ (z * u) ≠ 0 ∧ f z ≠ f (z * u)}

theorem tail_lattice (F : Fine 2 x f) (lim : P.c.IsLimit v (P.c.κ v)) (p : 1 ≤ n) : tail (lattice T.B F.1) v (depth P n v) ≤ 2 ^ x * (2 / n) := by
  have t := tame T F
  have cell (i) := (T.B.profile.onOpen (isOpen_cellOf f i)).profile
  have key (i) : tail (cellCrossingKernel T.B f i) v (depth P n v) ≤ ∫ z, (cellOf f i).indicator T.B.ψ z - core T (cellOf f i) n z := by
    have o := T.B.profile.onOpen (isOpen_side f i)
    have z := P.crossTail_measure (m := 6) (isOpen_core T (cellOf f i) n) o (isOpen_shell n)
      ((Z.isCompact_setOf_pos_mem_Icc _ _).isBounded.subset fun z m => abs_le.1 (le_of_lt m.1))
      (fun m => by have := closure_lt_subset_le (by fun_prop) (by fun_prop) (closure_mono inter_subset_right m); norm_num at this) (by norm_num)
      (fun z => (core_le_target ..).trans (target_mem T z).2) (indicator_le' (fun z _ => (target_mem T z).2) fun _ _ => zero_le_one)
      (fun x a y b => by
        have a' : x ∈ tsupport T.B.ψ := tsupport_mul_subset_right a
        rw [tsupport, support_indicator] at b
        have far : 1 ≤ n * dist y x := closure_minimal (t := {y | 1 ≤ n * dist y x})
          (fun y m => core_far T (by linarith) a ((disjoint_side f i).notMem_of_mem_left m.1)) (isClosed_le continuous_const (by fun_prop)) b
        have := pos_mem T a'; have := pos_mem T (closure_mono inter_subset_right b)
        refine ⟨by linarith [exp_lt T a'], ?_, ?_⟩ <;> simp only [mem_ofPred_eq, Z.pos_mul, Z.pos_inv, Cells.dist_inv_mul] <;> grind) lim
    grw [le_mul_of_one_le_left (tail_nonneg (cellCrossingKernel T.B f i) v _) (Nat.one_le_cast.2 (Nat.cast_pos.1 (T.B.pos.trans T.B.lt))), t.mul_tail_eq_crossTail,
      P.crossTail_le_add (cell i) (isOpen_core T _ n).profile o.profile (core_le T _ n), depth, z, zero_add, integral_sub (cell i).2 (isOpen_core T _ n).profile.2]
    rfl
  have sum (z) : ∑ i ∈ F.1.finite.toFinset, ((cellOf f i).indicator T.B.ψ z - core T (cellOf f i) n z) =
      (cellOf f (f z)).indicator T.B.ψ z - core T (cellOf f (f z)) n z := Finset.sum_eq_single_of_mem _ (by simp) fun i _ k => by
    rw [indicator_of_notMem (mt eq_of_mem_cellOf k.symm), core_of_notMem T (mt eq_of_mem_cellOf k.symm), sub_self]
  grw [lattice, (finsetInf_le _ t.sat_cellJunction_eq_top).2.2.1, Finset.sum_le_sum fun i _ => key i,
    ← integral_finsetSum _ fun i _ => by exact (cell i).2.sub (isOpen_core T _ n).profile.2]
  simp only [sum]
  refine (small T F (by positivity) (fun z => ⟨sub_nonneg.2 (core_le T _ n z),
    (sub_le_self _ (core_nonneg ..)).trans (indicator_le_self' (fun z _ => (target_mem T z).1) z)⟩) fun z m => ?_).2
  have s : ball z (2 / n) ⊆ cellOf f (f z) := ball_subset (q := (· = f z)) m (by positivity) rfl
  rw [core_eq T p s, indicator_of_mem (s (mem_ball_self (by positivity))), sub_self]

theorem locLen_lattice (t : Tame T.B f) : ∀ᵐ v, .ofReal (locLen (lattice T.B t.1) v) ≤ 3 * ∫⁻ u, volume (cellChangeSet T f u) ∂P.c.κ v := by
  have sum (μ : Measure Z) (s : Finset ι) (φ : ι → Z → ℝ≥0∞) : ∑ i ∈ s, ∫⁻ z, φ i z ∂μ ≤ ∫⁻ z, ∑ i ∈ s, φ i z ∂μ := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ k => simp only [Finset.sum_cons]; grw [k, le_lintegral_add]
  filter_upwards [(finsetInf_le t.1.finite.toFinset t.sat_cellJunction_eq_top).2.2.2, Curve.isLocal (c := P.c)] with v l loc
  have key (i) := (ENNReal.ofReal_le_ofReal ((le_mul_of_one_le_left (locLen_nonneg (cellCrossingKernel T.B f i) v)
    (Nat.one_le_cast.2 (Nat.cast_pos.1 (T.B.pos.trans T.B.lt)))).trans (t.mul_locLen_eq_crossLen i v).le)).trans <|
      P.crossLen_le_lintegral (T.B.profile.onOpen (isOpen_cellOf f i)) (T.B.profile.onOpen (isOpen_side f i)) (funext fun z => by
        have := (target_mem T z).1; have := (disjoint_side f i).notMem_of_mem_left (a := z)
        simp only [Pi.inf_apply, indicator, Pi.zero_apply]; grind) loc
  grw [lattice, l, ENNReal.ofReal_sum_of_nonneg fun _ _ => locLen_nonneg .., Finset.sum_le_sum fun i _ => key i, sum, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun u => (sum ..).trans (le_trans (lintegral_mono fun z => ?_) (lintegral_indicator_const_le ..))
  rw [Finset.sum_eq_single_of_mem (f z) (by simp) fun i _ k => by rw [indicator_of_notMem (mt eq_of_mem_cellOf k.symm)]; simp]
  by_cases m : z ∈ cellChangeSet T f u
  · have k (U : Set Z) (z) : U.indicator T.B.ψ z ∈ Icc 0 1 := by have := target_mem T z; unfold indicator; grind
    grw [indicator_of_mem m, mul_assoc, mul_le_of_le_one_right (Z.exp_pos z).le ((mul_le_of_le_one_left (k ..).1 (k ..).2).trans (k ..).2), (exp_lt T (subset_tsupport _ m.1)).le]
    simp
  have : (cellOf f (f z)).indicator T.B.ψ z * (side f (f z)).indicator T.B.ψ (z * u) = 0 := by_contra fun n =>
    have a := indicator_apply_ne_zero.1 (left_ne_zero_of_mul n)
    have b := indicator_apply_ne_zero.1 (right_ne_zero_of_mul n)
    m ⟨a.2, b.2, (ne_of_mem_side b.1).symm⟩
  rw [mul_assoc, this]; simp

theorem volume_cellChangeSet (F : Fine 2 x f) (u : Z) : volume (cellChangeSet T f u) ≤ .ofReal (2 ^ x * (2 * dist u 1)) := by
  obtain rfl | n := eq_or_ne u 1
  · simp [cellChangeSet]
  have p := dist_pos.2 n
  refine le_trans (measure_mono (t := _ ∩ edge (cellOf f) (2 * dist u 1)) fun z m => ⟨mem_preimage_Icc_of_ne_zero T m.1, (mem_edge_cellOf (by positivity)).2 ⟨z * u, ?_, m.2.2.symm⟩⟩) (F.2.le _ (by positivity))
  rw [← Cells.dist_inv_mul, inv_mul_cancel_left]; linarith

theorem integral_local {φ : Z → ℝ≥0∞} (m : Measurable φ) (p : 0 ≤ M) (l : ∫⁻ z, φ z ∂P.c.κTotal ≤ .ofReal M) :
    Integrable (fun v => (∫⁻ z, φ z ∂P.c.κ v).toReal) ∧ ∫ v, (∫⁻ z, φ z ∂P.c.κ v).toReal ≤ M ∧ ∀ᵐ v, ∫⁻ z, φ z ∂P.c.κ v < ∞ := by
  have k : Measurable fun v => ∫⁻ z, φ z ∂P.c.κ v := (Measure.measurable_lintegral m).comp Curve.measurable_κ
  rw [Curve.κTotal, Measure.lintegral_bind Curve.measurable_κ.aemeasurable m.aemeasurable] at l
  have f := ne_top_of_le_ne_top ENNReal.ofReal_ne_top l
  exact ⟨integrable_toReal_of_lintegral_ne_top k.aemeasurable f,
    (integral_toReal k.aemeasurable (ae_lt_top k f)).trans_le (ENNReal.toReal_le_of_le_ofReal p l), ae_lt_top k f⟩

theorem measure_local {S : Set Z} (m : MeasurableSet S) (p : 0 ≤ M) (l : P.c.κTotal S ≤ .ofReal M) :
    Integrable (fun v => (P.c.κ v).real S) ∧ ∫ v, (P.c.κ v).real S ≤ M ∧ ∀ᵐ v, P.c.κ v S < ∞ := by
  simpa only [lintegral_indicator_one m, measureReal_def] using integral_local (measurable_one.indicator m) p ((lintegral_indicator_one m).trans_le l)

variable [P.HasInfinity]

variable (P) in
theorem integral_depth : ∃ C > 0, ∀ n ≥ 1, Integrable (depth P n) ∧ ∫ v, depth P n v ≤ C * Real.log (4 * n) := by
  obtain ⟨C, p, h⟩ := P.measure_le_log (2 / 3)
  refine ⟨C * 6, by positivity, fun n l => ?_⟩
  have k := h (1 / 2 / n) ⟨by positivity, div_le_one_of_le₀ (by linarith) (by linarith)⟩
  rw [show 2 / (1 / 2 / n) = 4 * n by field_simp; norm_num] at k
  obtain ⟨i, k, -⟩ := measure_local (isOpen_shell n).measurableSet (mul_nonneg p.le (Real.log_nonneg (by linarith)))
    (le_trans (measure_mono fun z m => by exact ⟨le_of_lt m.1, (div_le_iff₀' (by linarith)).2 (le_of_lt m.2)⟩) k)
  exact ⟨i.mul_const 6, (integral_mul_const ..).trans_le (by linarith)⟩

theorem integral_beyond : ∃ C > 0, ∀ (ι : Type) (f : Z → ι) (x) (F : Fine 2 x f), ∀ n ≥ 1,
    Integrable (fun v => beyond (lattice T.B F.1) v (depth P n v)) ∧ ∫ v, beyond (lattice T.B F.1) v (depth P n v) ≤ C * Real.log (4 * n) * (2 ^ x * (2 / n)) := by
  obtain ⟨C, p, h⟩ := integral_depth P
  refine ⟨8 * C, by positivity, fun ι f x F n l => ?_⟩
  have s := (tame T F).sat_lattice
  have i : Integrable fun v => beyond (lattice T.B F.1) v (depth P n v) := (integrable_locLen _).sub ((h n l).1.sub (integrable_lenTo _ (h n l).1))
  have big (k : ℕ) : 1 ≤ 2 ^ k * n := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) l
  have log : 0 ≤ Real.log (4 * n) := Real.log_nonneg (by linarith)
  let e (k : ℕ) : ℝ := 2 ^ x * (2 / (2 ^ k * n))
  have key : ∀ᵐ v, 0 ≤ beyond (lattice T.B F.1) v (depth P n v) ∧
      .ofReal (beyond (lattice T.B F.1) v (depth P n v)) ≤ ∑' k, ENNReal.ofReal (e k * depth P (2 ^ (k + 1) * n) v) := by
    filter_upwards [ae_integrable s, Curve.isLocal (c := P.c)] with v j loc
    rw [beyond_eq s j (depth_nonneg ..)]
    refine ⟨integral_nonneg fun _ => tail_nonneg .., ?_⟩
    have piece (k : ℕ) : ENNReal.ofReal (e k * depth P (2 ^ (k + 1) * n) v) = ∫⁻ a, (Icc 0 (depth P (2 ^ (k + 1) * n) v)).indicator (fun _ => .ofReal (e k)) a := by
      rw [ENNReal.ofReal_mul (by positivity)]; simp
    rw [ofReal_integral_eq_lintegral_ofReal (j.mono_set (Ioi_subset_Ioi (depth_nonneg ..))) (ae_of_all _ fun _ => tail_nonneg ..), tsum_congr piece,
      ← lintegral_tsum fun _ => (measurable_const.indicator measurableSet_Icc).aemeasurable]
    refine le_trans (setLIntegral_mono' measurableSet_Ioi fun a m => ?_) (setLIntegral_le_lintegral _ _)
    have low (k : ℕ) (d : depth P (2 ^ k * n) v ≤ a) : tail (lattice T.B F.1) v a ≤ e k := (antitone_tail _ _ d).trans (tail_lattice T F loc.1 (big k))
    by_cases! ex : ∃ k : ℕ, depth P (2 ^ k * n) v ≤ a ∧ a ≤ depth P (2 ^ (k + 1) * n) v
    · obtain ⟨k, b, c⟩ := ex
      grw [← ENNReal.le_tsum k, indicator_of_mem (mem_Icc.2 ⟨(depth_nonneg ..).trans b, c⟩), low k b]
    have lim : Tendsto e atTop (𝓝 (2 ^ x * 0)) :=
      (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (by linarith))).const_mul _
    grw [ge_of_tendsto' lim fun k => low k (k.rec (by simpa using le_of_lt m) fun k h => (ex k h).le)]; simp
  have term (k : ℕ) : e k * ∫ v, depth P (2 ^ (k + 1) * n) v ≤ 2 * C * Real.log (4 * n) * (2 ^ x * (2 / n)) * (3 / 4) ^ k := by
    have a : Real.log (4 * (2 ^ (k + 1) * n)) ≤ 2 * (1 + 1 / 2) ^ k * Real.log (4 * n) := by
      rw [mul_left_comm, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      grw [Real.log_le_log two_pos (y := 4 * n) (by linarith), ← one_add_mul_le_pow (by norm_num)]; push_cast; linarith
    grw [(h _ (big _)).2, a, show (3 / 4 : ℝ) = (1 + 1 / 2) / 2 by norm_num, div_pow]
    exact le_of_eq (by simp only [e]; ring)
  have geo := (hasSum_geometric_of_lt_one (r := 3 / 4) (by norm_num) (by norm_num)).mul_left (2 * C * Real.log (4 * n) * (2 ^ x * (2 / n)))
  refine ⟨i, (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_⟩
  grw [ofReal_integral_eq_lintegral_ofReal i (key.mono fun _ => And.left), lintegral_mono_ae (key.mono fun _ => And.right),
    lintegral_tsum fun k => ((h _ (big _)).1.const_mul _).aemeasurable.ennreal_ofReal]
  refine (ENNReal.tsum_le_tsum fun k => le_trans ?_ (ENNReal.ofReal_le_ofReal (term k))).trans ?_
  · rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((h _ (big _)).1.const_mul _) (ae_of_all _ fun _ => mul_nonneg (by positivity) (depth_nonneg ..))]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) geo.summable, geo.tsum_eq]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end FiniteCoverTheory.Cost.Locality
