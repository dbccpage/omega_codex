import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Chart.Product
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Tail
open Shtuka₂ FiniteCoverTheory.Flags MeasureTheory

structure HasMean (ν : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  int : Integrable (fun t => t) ν

def spread (ν : Measure ℝ) (s : ℝ) : ℝ := ∫ t, |t - s| ∂ν

namespace HasMean
variable {μ μ' ν : Measure ℝ} (h : HasMean μ) (h' : HasMean μ') (k : HasMean ν)
include h k

theorem int_add : Integrable (fun p : ℝ × ℝ => p.1 + p.2) (μ.prod ν) := have := h.1; have := k.1; (h.2.comp_fst ν).add (k.2.comp_snd μ)

theorem conv : HasMean (μ ∗ ν) :=
  have := h.1; have := k.1; ⟨inferInstance, (integrable_map_measure (by fun_prop) (by fun_prop)).2 (h.int_add k)⟩

theorem spread_conv (s : ℝ) : Integrable (fun u => spread μ (s - u)) ν ∧ spread (μ ∗ ν) s = ∫ u, spread μ (s - u) ∂ν := by
  have := h.1; have := k.1
  have i : Integrable (fun p : ℝ × ℝ => |p.1 + p.2 - s|) (μ.prod ν) := ((h.int_add k).sub (integrable_const s)).abs
  simp only [spread, sub_sub_eq_add_sub]
  exact ⟨i.integral_prod_right, (integral_map (by fun_prop) (by fun_prop)).trans (integral_prod_symm _ i)⟩

include h' in
theorem spread_le {c : ℝ} (l : ∀ s, spread μ s ≤ spread μ' s + c) (s) : spread (μ ∗ ν) s ≤ spread (μ' ∗ ν) s + c := by
  have := k.1
  obtain ⟨i, a⟩ := h.spread_conv k s
  obtain ⟨j, b⟩ := h'.spread_conv k s
  simpa [a, b, integral_add j] using integral_mono i (j.add (integrable_const c)) fun _ => l _

end HasMean

variable {L M N : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M] [CompleteLattice N] [GaussianFoundations.RankLattice N] [CompleteSpace N] {f : GaussianFoundations.Flag.Map L N} {g : GaussianFoundations.Flag.Map M N}

theorem hasMean (one : GaussianFoundations.rk (⊤ : L) = 1) (y z : GaussianFoundations.Flag L) : HasMean (differenceLaw y z) :=
  ⟨⟨(ENNReal.toReal_eq_one_iff _).1 ((differenceLaw_mass y z).trans one)⟩, differenceLaw_int y z⟩

theorem d1_eq_sup (y z : GaussianFoundations.Flag L) : dist₁ y z = 2 * GaussianFoundations.Flag.mean (y ⊔ z) - GaussianFoundations.Flag.mean y - GaussianFoundations.Flag.mean z := by linarith [d1_eq_sub y z, FiniteCoverTheory.Flags.len_val y z]

theorem spread_displ (one : GaussianFoundations.rk (⊤ : L) = 1) (y z : GaussianFoundations.Flag L) (s : ℝ) : spread (differenceLaw y z) s = dist₁ (GaussianFoundations.Flag.shift y s) z := by
  have := (hasMean one y z).1
  have i : Integrable (fun t => t - s) (differenceLaw y z) := (differenceLaw_int y z).sub (integrable_const s)
  simp only [spread, show ∀ t : ℝ, |t| = 2 * max t 0 - t by grind]
  rw [integral_sub (i.pos_part.const_mul 2) i, integral_const_mul, ← strike, differenceLaw_call, integral_sub (differenceLaw_int y z) (integrable_const s),
    differenceLaw_mean, integral_const, probReal_univ, one_smul, FiniteCoverTheory.Flags.excess_eq_shift, FiniteCoverTheory.Flags.d1_eq]
  have e := GaussianFoundations.Flag.mean_shift y s
  rw [one] at e
  linarith [gap_sub_rev z (GaussianFoundations.Flag.shift y s)]

theorem inf_sup (h : Indep f g) (X U V) : f X ⊓ g (U ⊔ V) = f X ⊓ g U ⊔ f X ⊓ g V := by
  refine (FiniteCoverTheory.Flags.eq_of_le_of_rk_eq (h.right.sup U V ▸ le_inf_sup) ?_).symm
  have := GaussianFoundations.rk_sup_add_inf (f X ⊓ g U) (f X ⊓ g V)
  simp only [← inf_inf_distrib_left, ← h.right.inf, h.len_inf] at this ⊢
  linear_combination this - GaussianFoundations.rk X * GaussianFoundations.rk_sup_add_inf U V

variable (f g) in
def both (y : GaussianFoundations.Flag L) (y' : GaussianFoundations.Flag M) : GaussianFoundations.Flag N := (GaussianFoundations.Flag.map y f + GaussianFoundations.Flag.map y' g)

theorem cell_le (h : Indep f g) {y z : GaussianFoundations.Flag L} {a b lo hi} (u : DFunLike.coe (F := GaussianFoundations.Flag _) y a ⊓ hi ⊔ lo = hi) (v : z b ⊓ hi ⊔ lo = hi) (y' z' : GaussianFoundations.Flag M) (t) :
    (GaussianFoundations.rk hi - GaussianFoundations.rk lo) * GaussianFoundations.rk (DFunLike.coe (F := GaussianFoundations.Flag _) (GaussianFoundations.Flag.shift y' a ⊔ GaussianFoundations.Flag.shift z' b) t) ≤
      GaussianFoundations.rk ((both f g y y' ⊔ both f g z z') t ⊓ f hi) - GaussianFoundations.rk ((both f g y y' ⊔ both f g z z') t ⊓ f lo) := by
  set D := (both f g y y' ⊔ both f g z z') t
  have k {y a y'} (u : DFunLike.coe (F := GaussianFoundations.Flag _) y a ⊓ hi ⊔ lo = hi) (l : (both f g y y') t ≤ D) : f hi ⊓ g (DFunLike.coe (F := GaussianFoundations.Flag _) (GaussianFoundations.Flag.shift y' a) t) ≤ D ⊓ f hi ⊔ f lo := by
    conv_lhs => rw [← u, inf_comm, inf_sup h.symm, h.left.inf, ← inf_assoc, inf_comm _ (f (DFunLike.coe (F := GaussianFoundations.Flag _) y a))]
    refine sup_le_sup (inf_le_inf_right _ (le_trans ?_ l)) inf_le_right
    simpa [both, GaussianFoundations.Flag.map_apply] using inf_le_add_apply_add (GaussianFoundations.Flag.map y f) (GaussianFoundations.Flag.map y' g) a (t - a)
  have := FiniteCoverTheory.Flags.rk_monotone (sup_le (sup_le (k (y' := y') u (by simp [D])) (k (y' := z') v (by simp [D]))) le_sup_right)
  rw [← inf_sup h, ← GaussianFoundations.Flag.sup_apply] at this
  have e : f hi ⊓ f lo = f lo := inf_eq_right.2 (f.mono (le_sup_right.trans u.le))
  have p := GaussianFoundations.rk_sup_add_inf (D ⊓ f hi) (f lo)
  have q := GaussianFoundations.rk_sup_add_inf (f hi ⊓ g (DFunLike.coe (F := GaussianFoundations.Flag _) (GaussianFoundations.Flag.shift y' a ⊔ GaussianFoundations.Flag.shift z' b) t)) (f lo)
  rw [inf_assoc, e] at p
  rw [inf_right_comm, e, h.len_inf, h.len_inf] at q
  linarith

theorem spread_le_of_simple (h : Indep f g) {y z : GaussianFoundations.Flag L} (hy : GaussianFoundations.Flag.IsFinite y) (hz : GaussianFoundations.Flag.IsFinite z) (y' z' : GaussianFoundations.Flag M) :
    ∫ u, dist₁ (GaussianFoundations.Flag.shift y' (-u)) z' ∂differenceLaw y z ≤ dist₁ (both f g y y') (both f g z z') := by
  obtain ⟨W, n, c, k, r⟩ := GaussianFoundations.Flag.exists_graded (y := ![y, z]) GaussianFoundations.Flag.isLat_true (Fin.forall_fin_two.2 ⟨hy, hz⟩)
    (fun _ _ => trivial) 0
  have one : GaussianFoundations.rk (⊤ : M) = 1 := by linarith [h.right.rk_top, h.total_eq]
  have sum : ∑ i ∈ .range n, (GaussianFoundations.rk (W (i + 1)) - GaussianFoundations.rk (W i)) = 1 := by
    rw [Finset.sum_range_sub fun i => GaussianFoundations.rk (W i), k.bot, k.top, GaussianFoundations.rk_bot]; linarith [h.left.rk_top, h.total_eq]
  have a : GaussianFoundations.Flag.mean y = ∑ i ∈ .range n, (GaussianFoundations.rk (W (i + 1)) - GaussianFoundations.rk (W i)) * c i 0 := k.integral 0 id
  have b : GaussianFoundations.Flag.mean z = ∑ i ∈ .range n, (GaussianFoundations.rk (W (i + 1)) - GaussianFoundations.rk (W i)) * c i 1 := k.integral 1 id
  have l : ∑ i ∈ .range n, (GaussianFoundations.rk (W (i + 1)) - GaussianFoundations.rk (W i)) * GaussianFoundations.Flag.mean (GaussianFoundations.Flag.shift y' (c i 0) ⊔ GaussianFoundations.Flag.shift z' (c i 1)) ≤ GaussianFoundations.Flag.mean (both f g y y' ⊔ both f g z z') := by
    simp only [len_eq_cut, ← integral_const_mul]
    rw [← integral_finsetSum _ fun _ _ => (integrable_tail _).const_mul _]
    refine integral_mono (integrable_finsetSum _ fun _ _ => (integrable_tail _).const_mul _) (integrable_tail _) fun t => ?_
    simp only [tailLen, mul_sub (_ - _), Finset.sum_sub_distrib (f := fun _ => _ * _), ← Finset.sum_mul, sum, one, h.total_eq, one_mul]
    refine sub_le_sub_right ((Finset.sum_le_sum fun i _ =>
      cell_le h (y := y) (z := z) (k.sup_eq (b := 0) le_rfl) (k.sup_eq (b := 1) le_rfl) y' z' t).trans ?_) _
    rw [Finset.sum_range_sub fun i => GaussianFoundations.rk (_ ⊓ f (W i))]
    simp [k.bot, k.top]
  have e (a b : ℝ) : dist₁ (GaussianFoundations.Flag.shift y' (-(b - a))) z' = dist₁ (GaussianFoundations.Flag.shift y' a) (GaussianFoundations.Flag.shift z' b) := by
    rw [FiniteCoverTheory.Flags.d1_eq, ← gap_shift _ _ b, ← gap_shift z' _ b, GaussianFoundations.Flag.shift_shift, neg_sub, sub_add_cancel, FiniteCoverTheory.Flags.d1_eq]
  rw [integral_differenceLaw _ _ _ (Continuous.measurable (by simp -failIfUnchanged only [FiniteCoverTheory.Flags.d1_eq]; fun_prop))]
  refine (k.integral_joint r 1 _).trans_le ?_
  simp only [e]
  simp -failIfUnchanged only [d1_eq_sup, GaussianFoundations.Flag.mean_shift, one, show ∀ w x p a q b : ℝ,
    w * (2 * x - (p + 1 * a) - (q + 1 * b)) = 2 * (w * x) + -(w * a + w * b + (p + q) * w) by intros; ring,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, sum]
  have m (y y') : GaussianFoundations.Flag.mean (both f g y y') = GaussianFoundations.Flag.mean y + GaussianFoundations.Flag.mean y' := by rw [both, GaussianFoundations.Flag.mean_add, h.left.mean, h.right.mean]
  linarith [m y y', m z z']

theorem dense_finite : Dense {y : GaussianFoundations.Flag L | GaussianFoundations.Flag.IsFinite y} := Metric.dense_iff.2 fun y _ p =>
  let ⟨φ, s, r, d⟩ := y.exists_finite (half_pos p); ⟨(y.comp φ s), d.trans_lt (half_lt_self p), y.isFinite_comp s r⟩

structure Spreads (ν : Measure ℝ) (y z : GaussianFoundations.Flag L) : Prop extends HasMean ν where
  le (s) : spread ν s ≤ spread (differenceLaw y z) s

theorem Spreads.conv (h : Indep f g) {μ ν} {y z : GaussianFoundations.Flag L} {y' z' : GaussianFoundations.Flag M} (a : Spreads μ y z) (b : Spreads ν y' z') :
    Spreads (μ ∗ ν) (both f g y y') (both f g z z') := by
  have l : GaussianFoundations.rk (⊤ : L) = 1 := by linarith [h.left.rk_top, h.total_eq]
  have m : GaussianFoundations.rk (⊤ : M) = 1 := by linarith [h.right.rk_top, h.total_eq]
  refine ⟨a.1.conv b.1, fun s => ?_⟩
  have u := b.1.spread_le (hasMean m y' z') a.1 (c := 0) (by simpa using b.2) s
  have := h.left.continuous_map
  have key : ∀ p : GaussianFoundations.Flag L × GaussianFoundations.Flag L, spread (μ ∗ differenceLaw y' z') s ≤ dist₁ (both f g p.1 (GaussianFoundations.Flag.shift y' s)) (both f g p.2 z') + (dist₁ y p.1 + dist₁ p.2 z) := by
    refine (dense_finite.prod dense_finite).induction (fun p k => ?_) (isClosed_le continuous_const (by simp -failIfUnchanged only [FiniteCoverTheory.Flags.d1_eq, both]; fun_prop))
    refine (a.1.spread_le (hasMean l p.1 p.2) (hasMean m y' z') (fun s => (a.2 s).trans ?_) s).trans (add_le_add ?_ le_rfl)
    · have : dist₁ (GaussianFoundations.Flag.shift y s) (GaussianFoundations.Flag.shift p.1 s) = dist₁ y p.1 := by simp only [FiniteCoverTheory.Flags.d1_eq, gap_shift]
      simp only [spread_displ l]
      linarith [d1_triangle (GaussianFoundations.Flag.shift y s) (GaussianFoundations.Flag.shift p.1 s) z, d1_triangle (GaussianFoundations.Flag.shift p.1 s) p.2 z]
    · rw [Measure.conv_comm, ((hasMean m ..).spread_conv (hasMean l ..) s).2]
      simpa only [spread_displ m, GaussianFoundations.Flag.shift_shift, sub_eq_add_neg] using spread_le_of_simple h k.1 k.2 (GaussianFoundations.Flag.shift y' s) z'
  have := a.prob; have := b.prob
  rw [Measure.conv_comm ν, Measure.conv_comm (differenceLaw ..), add_zero] at u
  simpa [spread_displ h.total_eq, both, GaussianFoundations.Flag.map_shift, GaussianFoundations.Flag.add_shift] using u.trans (key (y, z))

theorem Spreads.le_calls (one : GaussianFoundations.rk (⊤ : L) = 1) {ν} {y z : GaussianFoundations.Flag L} (h : Spreads ν y z) {u : ℝ} (p : 0 ≤ u) :
    ∫ t, max (|t| - u) 0 ∂ν ≤ GaussianFoundations.Flag.excess z y u + GaussianFoundations.Flag.excess y z u := by
  have := h.prob
  have i (s : ℝ) : Integrable (fun t => |t - s|) ν := (h.int.sub (integrable_const s)).abs
  have e (s) : ∫ t, |t - s| ∂ν ≤ GaussianFoundations.Flag.excess y z (-s) + GaussianFoundations.Flag.excess z y s := (h.le s).trans_eq (by rw [spread_displ one, call_left, neg_neg]; rw [d1_eq, excess_eq_shift y z s])
  simp only [show ∀ t : ℝ, max (|t| - u) 0 = (|t - u| + |t - -u|) / 2 - u by grind]
  rw [integral_sub (((i _).fun_add (i _)).div_const 2) (integrable_const u), integral_div, integral_add (i _) (i _), integral_const,
    probReal_univ, one_smul]
  have a := call_sub_rev y z u; have b := call_sub_rev z y u; have c := e (-u)
  simp -failIfUnchanged only [one, neg_neg] at a b c
  linarith [e u]

end FiniteCoverTheory.DivisibilityMarkings.Tail
