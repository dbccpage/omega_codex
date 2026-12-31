import Gln.GaussianModel.FiniteCovers.InfinitePlace.Plane

noncomputable section
namespace FiniteCoverTheory.Converse.Tubes
open GaussianFoundations MeasureTheory Set Metric Complex Filter Topology

def rect (e c : ℂ) (a b : ℝ) : Set ℂ := {s | |((s - c) / e).re| < a ∧ |((s - c) / e).im| < b}

variable {e c c' s s' : ℂ} {a b a' b' : ℝ}

theorem isOpen_rect : IsOpen (rect e c a b) := (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt (by fun_prop) continuous_const)

theorem rect_mono (h : a ≤ a') (k : b ≤ b') : rect e c a b ⊆ rect e c a' b' := fun _ m => ⟨m.1.trans_le h, m.2.trans_le k⟩

theorem add_mem_rect (h : s ∈ rect e c a b) (k : s' ∈ rect e c' a' b') : s + s' ∈ rect e (c + c') (a + a') (b + b') := by
  simp only [rect, mem_ofPred, add_sub_add_comm, add_div, add_re, add_im]
  exact ⟨(abs_add_le ..).trans_lt (add_lt_add h.1 k.1), (abs_add_le ..).trans_lt (add_lt_add h.2 k.2)⟩

theorem norm_sub_lt (u : ‖e‖ = 1) (h : s ∈ rect e c a b) : ‖s - c‖ < a + b := by
  simpa [u] using (norm_le_abs_re_add_abs_im ((s - c) / e)).trans_lt (add_lt_add h.1 h.2)

theorem mem_rect_add (u : ‖e‖ = 1) {t : ℝ} : s ∈ rect e (c + t * e) a b ↔ |((s - c) / e).re - t| < a ∧ |((s - c) / e).im| < b := by
  have : e ≠ 0 := norm_ne_zero_iff.1 (by simp [u])
  simp only [rect, mem_ofPred, show (s - (c + t * e)) / e = (s - c) / e - t by field, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]

theorem volume_rect (u : ‖e‖ = 1) (p : 0 ≤ a) (q : 0 ≤ b) : volume.real (rect e c a b) = 4 * a * b := by
  have m := (volume_preserving_equiv_real_prod.comp (rotation ⟨e⁻¹, by simp [Submonoid.unitSphere, u]⟩).measurePreserving).comp
    (measurePreserving_sub_right volume c)
  have := m.measureReal_preimage ((measurableSet_Ioo (a := -a) (b := a)).prod (measurableSet_Ioo (a := -b) (b := b))).nullMeasurableSet
  rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ioo_of_le (by linarith), Real.volume_real_Ioo_of_le (by linarith)] at this
  refine Eq.trans (congrArg _ (Set.ext fun s => ?_)) (this.trans (by ring))
  simp only [rect, mem_ofPred, abs_lt, div_eq_inv_mul]; rfl

variable {Z : Flow} {Λ : Local Z} (G : Λ.Gauss) {A A' : Set ℂ} {z : Z}

def above (A : Set ℂ) : Set Z := G.χ ⁻¹' (exp '' A)

theorem isOpen_above (h : IsOpen A) : IsOpen (above G A) := (isOpenMap_exp _ h).preimage G.continuous

variable {G}

theorem mem_of_exp (h : exp s = G.χ z) : z ∈ G.H := by_contra fun n => exp_ne_zero s (h.trans (G.zero n))

theorem pos_of_exp (h : exp s = G.χ z) : Z.pos z = 2 * s.re := by
  have := G.norm (mem_of_exp h)
  rw [← h, norm_exp, ← Real.exp_nat_mul] at this
  exact_mod_cast (Real.exp_injective this).symm

theorem above_subset (h : ∀ s ∈ A, 2 * s.re ∈ Ioo a b) : above G A ⊆ Z.pos ⁻¹' Ioo a b := fun _ ⟨s, m, k⟩ => by
  rw [mem_preimage, pos_of_exp k]; exact h s m

variable (G) in
structure Leaf where
  j : ℂ → Z
  continuous : Continuous j
  add (s t : ℂ) : j (s + t) = j s * j t
  exp_eq (s : ℂ) : exp s = G.χ (j s)

def Leaf.conj {g : Z} (m : g ∈ G.H) : Leaf G where
  j s := g * Λ.ι (expUnit s) * g⁻¹
  continuous := by fun_prop
  add s t := by simp [expUnit_add]
  exp_eq s := by
    have k := (G.infinity (expUnit s)).symm
    have := G.infinity 1
    rw [map_one, ← mul_inv_cancel g, G.mul _ m] at this
    rw [G.mul _ (mul_mem m (mem_of_exp k)), G.mul _ m, mul_right_comm, this, ← k]; simp

namespace Leaf
variable (J : Leaf G) {T : Set Z}

theorem j_neg (s) : J.j (-s) = (J.j s)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← J.add]; simpa using J.add 0 0)

theorem exp_mul (h : exp s = G.χ z) (t) : exp (s + t) = G.χ (z * J.j t) := by rw [G.mul _ (mem_of_exp h), exp_add, h, J.exp_eq]

structure IsTube (T : Set Z) : Prop where
  isOpen : IsOpen T
  mul {z : Z} (s : ℂ) : z ∈ T → z * J.j s ∈ T

variable {J}

theorem IsTube.volume_mul (h : J.IsTube T) (o : IsOpen A) (o' : IsOpen A') (l : A ⊆ ball 0 1) (l' : A' ⊆ ball 0 1) :
    volume (T ∩ above G A) * volume A' = volume (T ∩ above G A') * volume A := by
  let E (A A' : Set ℂ) : Set (Z × ℂ) := {p | p.1 ∈ T ∩ above G A ∧ p.1 * J.j p.2 ∈ T ∩ above G A' ∧ ‖p.2‖ < 2}
  have key {A A'} (o : IsOpen A) (o' : IsOpen A') (l : A ⊆ ball 0 1) (l' : A' ⊆ ball 0 1) :
      volume (T ∩ above G A) * volume A' = ∫⁻ t, volume ((·, t) ⁻¹' E A A') := by
    have u := h.isOpen.inter (isOpen_above G o)
    have := J.continuous
    have m : MeasurableSet (E A A') := ((u.preimage continuous_fst).inter (((h.isOpen.inter (isOpen_above G o')).preimage
      (by fun_prop : Continuous fun p : Z × ℂ => p.1 * J.j p.2)).inter (isOpen_lt continuous_snd.norm continuous_const))).measurableSet
    rw [← Measure.prod_apply_symm m, Measure.prod_apply m, mul_comm, ← lintegral_indicator_const u.measurableSet]
    refine lintegral_congr fun z => ?_
    by_cases k : z ∈ T ∩ above G A
    swap
    · rw [indicator_of_notMem k, eq_empty_of_forall_notMem fun _ (x : _ ∈ Prod.mk z ⁻¹' E A A') => k x.1, measure_empty]
    have ⟨s, a, e⟩ := k.2
    have a := mem_ball_zero_iff.1 (l a)
    rw [indicator_of_mem k, ← measure_preimage_add volume s]
    refine congrArg _ (Set.ext fun t => ⟨fun x => ⟨k, ⟨h.mul _ k.1, _, x, J.exp_mul e t⟩, ?_⟩, fun ⟨_, ⟨_, r, x, y⟩, b⟩ => ?_⟩)
    · have := norm_sub_le (s + t) s
      rw [add_sub_cancel_left] at this; linarith [mem_ball_zero_iff.1 (l' x)]
    · have p := abs_lt.1 ((abs_im_le_norm r).trans_lt (mem_ball_zero_iff.1 (l' x)))
      have q := abs_lt.1 (((abs_im_le_norm _).trans (norm_add_le s t)).trans_lt (add_lt_add a b))
      have := Real.pi_gt_three
      rwa [exp_inj_of_neg_pi_lt_of_le_pi (by linarith) (by linarith) (by linarith) (by linarith) (y.trans (J.exp_mul e t).symm)] at x
  rw [key o o' l l', key o' o l' l, ← lintegral_neg_eq_self]
  refine lintegral_congr fun t => ?_
  rw [← measure_preimage_mul_right volume (J.j t)]
  congr 1; ext z; simp only [E, mem_preimage, mem_ofPred, J.j_neg, mul_inv_cancel_right, norm_neg]; tauto

variable (G) in
def _root_.FiniteCoverTheory.Converse.Tubes.size (T : Set Z) : ℝ := volume.real (T ∩ above G (rect 1 0 (1 / 2) (1 / 2)))

theorem _root_.FiniteCoverTheory.Converse.Tubes.square_subset : rect 1 0 (1 / 2) (1 / 2) ⊆ ball 0 1 := fun _ m =>
  mem_ball_iff_norm.2 ((norm_sub_lt norm_one m).trans_eq (by norm_num))

theorem IsTube.volume_eq (h : J.IsTube T) (o : IsOpen A) (l : A ⊆ ball 0 1) : volume.real (T ∩ above G A) = size G T * volume.real A := by
  have := congrArg ENNReal.toReal (h.volume_mul o isOpen_rect l square_subset)
  simp only [ENNReal.toReal_mul, ← measureReal_def] at this
  rw [volume_rect norm_one (by norm_num) (by norm_num)] at this
  rw [size]; linarith

end Leaf

theorem volume_square_le : volume (above G (rect 1 0 (1 / 2) (1 / 2))) ≤ .ofReal 2 := by
  refine (measure_mono (above_subset (a := -1) (b := 1) fun s m => ?_)).trans (by rw [Z.volume_preimage_pos measurableSet_Ioo]; norm_num)
  have := abs_lt.1 m.1
  simp only [sub_zero, div_one] at this; constructor <;> linarith

theorem size_le (T : Set Z) : size G T ≤ 2 := ENNReal.toReal_le_of_le_ofReal zero_le_two ((measure_mono inter_subset_right).trans volume_square_le)

theorem size_nonneg (T : Set Z) : 0 ≤ size G T := measureReal_nonneg

variable (G) in
theorem size_pos : 0 < size G univ := by
  rw [size, univ_inter]
  exact ENNReal.toReal_pos ((isOpen_above G isOpen_rect).measure_ne_zero _ ⟨Λ.ι 1, 0, by simp [rect], by rw [G.infinity]; simp⟩)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top volume_square_le)

theorem exists_small (μ : Measure Z) [IsFiniteMeasure μ] {r : ℝ} (p : 0 < r) (l : a < μ.real univ) : ∃ (U : ℕ → Set Z) (n : ℕ),
    (∀ i, IsOpen (U i)) ∧ (Pairwise fun i k => Disjoint (U i) (U k)) ∧ (∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y < r) ∧
      a < ∑ i ∈ .range n, μ.real (U i) := by
  obtain ⟨x, d⟩ := TopologicalSpace.exists_dense_seq Z
  choose ρ m null using fun i => exists_null_frontier_thickening μ {x i} (show r / 4 < r / 2 by linarith)
  simp only [thickening_singleton] at null
  let U (i) := ball (x i) (ρ i) \ ⋃ k ∈ Finset.range i, closure (ball (x k) (ρ k))
  have o (i) : IsOpen (U i) := isOpen_ball.sdiff (isClosed_biUnion_finset fun _ _ => isClosed_closure)
  have dis : Pairwise fun i k => Disjoint (U i) (U k) := (pairwise_disjoint_on U).2 fun i k l =>
    disjoint_left.2 fun z a b => b.2 (mem_biUnion (Finset.mem_range.2 l) (subset_closure a.1))
  have all : μ (⋃ i, U i) = μ univ := by
    classical
    refine measure_congr (eventuallyEqSet_univ.2 ?_)
    filter_upwards [ae_all_iff.2 fun i => measure_eq_zero_iff_ae_notMem.1 (null i)] with z h
    have e : ∃ i, z ∈ ball (x i) (ρ i) := (d.exists_dist_lt z (show 0 < r / 4 by linarith)).imp fun i l => l.trans (m i).1
    refine mem_iUnion.2 ⟨_, Nat.find_spec e, fun c => ?_⟩
    obtain ⟨k, l, c⟩ := mem_iUnion₂.1 c
    exact h k ⟨c, fun i => Nat.find_min e (Finset.mem_range.1 l) (interior_subset i)⟩
  rw [measure_iUnion dis fun i => (o i).measurableSet] at all
  obtain ⟨n, h⟩ := (((ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp (all ▸ ENNReal.tendsto_nat_tsum fun i => μ (U i))).eventually_const_lt l).exists
  exact ⟨U, n, o, dis, fun i y a z b => by linarith [dist_triangle_right y z (x i), mem_ball.1 a.1, mem_ball.1 b.1, (m i).2],
    h.trans_eq (ENNReal.toReal_sum (by simp))⟩

theorem exists_tubes {g : Z} (m : g ∈ G.H) {r : ℝ} (p : 0 < r) : ∃ (T : ℕ → Set Z) (n : ℕ), (∀ i, (Leaf.conj m).IsTube (T i)) ∧
    (Pairwise fun i k => Disjoint (T i) (T k)) ∧ (∀ i, ∀ x ∈ T i, ∀ y ∈ T i, G.χ x = G.χ y → dist x y < r) ∧
      size G univ / 2 < ∑ i ∈ .range n, size G (T i) := by
  let J := Leaf.conj m
  let f (z : Z) := z * (J.j (log (G.χ z)))⁻¹
  have per {s t} (e : exp s = exp t) : J.j s = J.j t := congrArg (g * Λ.ι · * g⁻¹) (Units.ext e)
  have meas : Measurable f := measurable_id.mul (J.continuous.measurable.comp (measurable_log.comp G.continuous.measurable)).inv
  have cont : ContinuousOn f {z | G.χ z ≠ 0} := by
    have : Continuous fun z : {z | G.χ z ≠ 0} => expUnit (log (G.χ z)) :=
      Units.isEmbedding_val₀.continuous_iff.2 ((G.continuous.comp continuous_subtype_val).congr fun z => (exp_log z.2).symm)
    exact continuousOn_iff_continuous_domRestrict.2
      (continuous_subtype_val.mul ((continuous_const.mul (Λ.ι.continuous.comp this)).mul continuous_const).inv)
  let ν := volume.restrict (above G (rect 1 0 (1 / 2) (1 / 2)))
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top volume_square_le)
  have eq {U} (o : IsOpen U) : (ν.map f).real U = size G (f ⁻¹' U) := by
    rw [map_measureReal_apply meas o.measurableSet, measureReal_restrict_apply (meas o.measurableSet)]; rfl
  obtain ⟨U, n, o, d, small, l⟩ := exists_small (ν.map f) p ((half_lt_self (size_pos G)).trans_eq (eq isOpen_univ).symm)
  refine ⟨fun i => {z | G.χ z ≠ 0} ∩ f ⁻¹' U i, n, fun i => ⟨cont.isOpen_inter_preimage (isOpen_ne.preimage G.continuous) (o i), fun {z} s h => ?_⟩,
    fun i k n => ((d n).preimage f).mono inter_subset_right inter_subset_right, fun i x a y b e => ?_, l.trans_eq (Finset.sum_congr rfl fun i _ => ?_)⟩
  · have e := J.exp_mul (exp_log h.1) s
    have n : G.χ (z * J.j s) ≠ 0 := e ▸ exp_ne_zero _
    refine ⟨n, show z * J.j s * (J.j (log (G.χ (z * J.j s))))⁻¹ ∈ U i from ?_⟩
    rw [per ((exp_log n).trans e.symm), J.add, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]; exact h.2
  · simpa only [f, e, dist_mul_right] using small i _ a.2 _ b.2
  · rw [eq (o i)]
    exact congrArg volume.real (Set.ext fun z => ⟨fun ⟨a, s, b, e⟩ => ⟨⟨fun n => exp_ne_zero s (e.trans n), a⟩, s, b, e⟩, fun h => ⟨h.1.2, h.2⟩⟩)

end FiniteCoverTheory.Converse.Tubes
