import Gln.GaussianModel.FiniteCovers.Algebraicity.Flags.Basic

noncomputable section
namespace FiniteCoverTheory.Flags
open GaussianFoundations MeasureTheory Filter Topology Set

variable {L M N : Type*} [CompleteLattice L] [RankLattice L] [CompleteSpace L] [CompleteLattice M] [RankLattice M] [CompleteSpace M]
  [CompleteLattice N] [RankLattice N] [CompleteSpace N]

section
variable (x y z w : GaussianFoundations.Flag L) (t : unitInterval)
theorem chord_eq_smul_add_smul : chord x y t = (1 - t : ℝ) • x + (t : ℝ) • y := rfl
@[simp] theorem chord_self : chord x x t = x := by
  rw [chord_eq_smul_add_smul, ← Flag.add_smul x (sub_nonneg.2 t.2.2) t.2.1, sub_add_cancel, Flag.one_smul]
theorem chord_mono {x y z w : GaussianFoundations.Flag L} (h : x ≤ z) (k : y ≤ w) (t : unitInterval) : chord x y t ≤ chord z w t :=
  add_le_add (dil_mono _ h) (dil_mono _ k)
theorem len_chord : Flag.mean (chord x y t) = (1 - t) * Flag.mean x + t * Flag.mean y := by
  rw [chord_eq_smul_add_smul, Flag.mean_add, Flag.mean_smul _ (sub_nonneg.2 t.2.2), Flag.mean_smul _ t.2.1]
theorem chord_shift (a b : ℝ) : chord (Flag.shift x a) (Flag.shift y b) t = Flag.shift (chord x y t) ((1 - t) * a + t * b) := by
  rw [chord_eq_smul_add_smul, chord_eq_smul_add_smul, Flag.smul_shift _ (sub_nonneg.2 t.2.2), Flag.smul_shift _ t.2.1, shift_add_shift]
theorem dil_chord (s : ℝ) (x y : GaussianFoundations.Flag L) (t : unitInterval) : s • chord x y t = chord (s • x) (s • y) t := by
  rw [chord_eq_smul_add_smul, chord_eq_smul_add_smul, flag_smul_add, dil_comm s _ x, dil_comm s _ y]
theorem pair_chord : (1 - t) * Flag.pair x z + t * Flag.pair y z ≤ Flag.pair (chord x y t) z := by
  rw [← Flag.pair_smul_left _ _ (sub_nonneg.2 t.2.2), ← Flag.pair_smul_left _ _ t.2.1]
  exact Flag.le_pair_add_left ..
theorem dist_chord_le : dist (chord x y t) (chord z w t) ≤ (1 - t) * dist x z + t * dist y w := by
  rw [← dist_dil (sub_nonneg.2 t.2.2), ← dist_dil t.2.1]
  exact dist_coneAdd_le₂ ..
theorem size_chord_sq : ‖chord x y t‖ ^ 2 = (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  rw [chord_eq_smul_add_smul, Flag.norm_add_sq, Flag.norm_smul _ (sub_nonneg.2 t.2.2), Flag.norm_smul _ t.2.1,
    Flag.pair_smul_left _ _ (sub_nonneg.2 t.2.2), Flag.pair_smul_right _ _ t.2.1, dist_sq_eq]
  ring
theorem dist_chord_sq_le : dist (chord x y t) z ^ 2 ≤ (1 - t) * dist x z ^ 2 + t * dist y z ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  have p := pair_chord x y z t
  rw [dist_sq_eq (chord x y t) z, size_chord_sq, dist_sq_eq x z, dist_sq_eq y z]
  linarith
theorem _root_.Isometry.map_chord {f : GaussianFoundations.Flag L → GaussianFoundations.Flag M} (h : Isometry f) (x y : GaussianFoundations.Flag L) (t : unitInterval) :
    f (chord x y t) = chord (f x) (f y) t := by
  have lo : (0 : ℝ) ≤ t := t.2.1
  have hi : (0 : ℝ) ≤ 1 - t := sub_nonneg.2 t.2.2
  have near_x := mul_le_mul_of_nonneg_left (dist_chord_sq_le x y x t) hi
  have near_y := mul_le_mul_of_nonneg_left (dist_chord_sq_le x y y t) lo
  have far := dist_chord_sq_le (f x) (f y) (f (chord x y t)) t
  rw [h.dist_eq, h.dist_eq, h.dist_eq, dist_comm x (chord x y t), dist_comm y (chord x y t)] at far
  rw [dist_self, dist_comm y x] at near_x
  rw [dist_self] at near_y
  have zero : dist (chord (f x) (f y) t) (f (chord x y t)) ^ 2 ≤ 0 := by linarith
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (zero.antisymm (sq_nonneg _)))).symm
end

variable {κ : Type*} [Fintype κ] [Nonempty κ]

open ProbabilityTheory in
private theorem integral_uniform [MeasurableSpace κ] [MeasurableSingletonClass κ] (f : κ → ℝ) :
    (∑ j, f j) / Fintype.card κ = ∫ j, f j ∂uniformOn univ := by
  rw [integral_fintype Integrable.of_finite, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.real, uniformOn_univ, Measure.count_singleton, smul_eq_mul]
  simp [div_eq_inv_mul]

theorem le_pair_bar (x : κ → GaussianFoundations.Flag L) (z : GaussianFoundations.Flag L) : (∑ j, Flag.pair (x j) z) / Fintype.card κ ≤ Flag.pair (bar x) z := by
  letI : MeasurableSpace κ := ⊤
  rw [integral_uniform]
  exact Flag.Random.of_finite.le_pair_bary z
theorem size_bar_sq (x : κ → GaussianFoundations.Flag L) : ‖bar x‖ ^ 2 = (∑ j, Flag.pair (x j) (bar x)) / Fintype.card κ := by
  letI : MeasurableSpace κ := ⊤
  rw [integral_uniform]
  exact Flag.Random.of_finite.norm_bary_sq
theorem len_bar (x : κ → GaussianFoundations.Flag L) : Flag.mean (bar x) = (∑ j, Flag.mean (x j)) / Fintype.card κ := by
  letI : MeasurableSpace κ := ⊤
  rw [integral_uniform]
  exact Flag.Random.of_finite.mean_bary
theorem dist_bar_le (x y : κ → GaussianFoundations.Flag L) : dist (bar x) (bar y) ≤ (∑ j, dist (x j) (y j)) / Fintype.card κ := by
  letI : MeasurableSpace κ := ⊤
  simp only [integral_uniform, dist_eq_d2]
  exact Flag.Random.of_finite.d2_bary_le .of_finite
@[simp] theorem bar_const (x : GaussianFoundations.Flag L) : bar (fun _ : κ => x) = x := by
  letI : MeasurableSpace κ := ⊤
  exact Flag.bary_const x

theorem bar_rel₃ (R : GaussianFoundations.Flag L → GaussianFoundations.Flag M → GaussianFoundations.Flag N → Prop)
    (closed : IsClosed {p : GaussianFoundations.Flag L × GaussianFoundations.Flag M × GaussianFoundations.Flag N | R p.1 p.2.1 p.2.2})
    (convex : ∀ x y z, R x y z → ∀ x' y' z', R x' y' z' → ∀ t, R (chord x x' t) (chord y y' t) (chord z z' t))
    {x : κ → GaussianFoundations.Flag L} {y : κ → GaussianFoundations.Flag M} {z : κ → GaussianFoundations.Flag N} (h : ∀ j, R (x j) (y j) (z j)) : R (bar x) (bar y) (bar z) := by
  letI : MeasurableSpace κ := ⊤
  let half : unitInterval := ⟨2⁻¹, by norm_num, by norm_num⟩
  have e : (1 - half : ℝ) = 2⁻¹ := by norm_num [half]
  have b := (Flag.Random.of_finite (μ := ProbabilityTheory.uniformOn univ) (y := x)).isBary.prod
    ((Flag.Random.of_finite (y := y)).isBary.prod (Flag.Random.of_finite (y := z)).isBary)
  refine b.mem (C := {p : WithLp 2 (Flag.Sq L × WithLp 2 (Flag.Sq M × Flag.Sq N)) | R p.fst.1 p.snd.fst.1 p.snd.snd.1})
    (fun p hp q hq => ?_) ?_ (.of_forall h)
  · have c := convex _ _ _ hp _ _ _ hq half
    simp only [chord_eq_smul_add_smul, e] at c
    show R (Flag.mid _ _) (Flag.mid _ _) (Flag.mid _ _)
    simpa only [Flag.mid, flag_smul_add] using c
  · have c : Continuous fun p : WithLp 2 (Flag.Sq L × WithLp 2 (Flag.Sq M × Flag.Sq N)) =>
        (toSq.symm p.fst, toSq.symm p.snd.fst, toSq.symm p.snd.snd) := by fun_prop
    exact closed.preimage c

theorem bar_rel (R : GaussianFoundations.Flag L → GaussianFoundations.Flag M → Prop) (closed : IsClosed {p : GaussianFoundations.Flag L × GaussianFoundations.Flag M | R p.1 p.2})
    (convex : ∀ x y, R x y → ∀ x' y', R x' y' → ∀ t, R (chord x x' t) (chord y y' t)) {x : κ → GaussianFoundations.Flag L} {y : κ → GaussianFoundations.Flag M}
    (h : ∀ j, R (x j) (y j)) : R (bar x) (bar y) :=
  bar_rel₃ (N := M) (z := y) (fun a b _ => R a b) (closed.preimage (continuous_fst.prodMk continuous_snd.fst))
    (fun a b _ r a' b' _ r' => convex a b r a' b' r') h

theorem map_bar₂ {f : GaussianFoundations.Flag L → GaussianFoundations.Flag M → GaussianFoundations.Flag N} (c : Continuous fun p : GaussianFoundations.Flag L × GaussianFoundations.Flag M => f p.1 p.2)
    (h : ∀ x x' y y' t, f (chord x x' t) (chord y y' t) = chord (f x y) (f x' y') t) (x : κ → GaussianFoundations.Flag L) (y : κ → GaussianFoundations.Flag M) :
    f (bar x) (bar y) = bar fun j => f (x j) (y j) := by
  refine bar_rel₃ (fun a b v => f a b = v) ?_ ?_ fun _ => rfl
  · exact isClosed_eq (c.comp (continuous_fst.prodMk continuous_snd.fst)) continuous_snd.snd
  · rintro a b _ rfl a' b' _ rfl t
    exact h a a' b b' t

theorem _root_.Isometry.map_bar {f : GaussianFoundations.Flag L → GaussianFoundations.Flag M} (h : Isometry f) (x : κ → GaussianFoundations.Flag L) :
    f (bar x) = bar fun j => f (x j) :=
  map_bar₂ (f := fun a (_ : GaussianFoundations.Flag L) => f a) (h.continuous.comp continuous_fst) (fun a a' _ _ t => h.map_chord a a' t) x x

end FiniteCoverTheory.Flags
