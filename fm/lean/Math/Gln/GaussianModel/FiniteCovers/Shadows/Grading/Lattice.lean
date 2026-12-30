import Gln.GaussianModel.FiniteCovers.Shadows.Grading.GradedPieces
import Gln.GaussianModel.FiniteCovers.Shadows.Grading.Reductions
import Gln.GaussianModel.FiniteCovers.Shadows.Degrees.Main
import Gln.GaussianModel.FiniteCovers.Shadows.Degrees.FlagShadow
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Bounded
import Gln.GaussianModel.Foundations.Motives.Ramps.Main
import Gln.GaussianModel.MaassForms.RichFields.AmbientField
import Gln.GaussianModel.MaassForms.RichFields.Complement

noncomputable section
namespace FiniteCoverTheory.Shadows.Grading
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Motives MeasureTheory Finset
variable {L : Lin} [World L] {A B : L.SubspaceFlag} {b c δ η : ℝ} {n : ℕ} {W N Y : ℕ → L.Sub Unit}

theorem exists_thresholds (h : A.height ≤ .ofReal (η * δ)) (p : 0 < η) (q : 0 ≤ δ) : ∃ τ : ℤ → ℝ,
    (∀ k : ℤ, τ k ∈ Set.Ioc (k * η) ((k + 1) * η)) ∧ (∀ k, Bdl (A (τ k))) ∧ ∀ (k : ℤ) (n : ℕ), ∑ i ∈ range n, ht (A (τ (k - i))) ≤ δ := by
  have e (k : ℤ) : volume (Set.Ioc (k * η) ((k + 1) * η)) = .ofReal η := by simp [add_mul]
  choose τ m l using fun k : ℤ => exists_le_setLAverage (μ := volume) (s := Set.Ioc (k * η) ((k + 1) * η)) (f := fun t => extendedHeight (A t))
    (by rw [e]; simpa) (by rw [e]; simp) (measurable_extendedHeight A).aemeasurable
  have s (S : Finset ℤ) : ∑ k ∈ S, extendedHeight (A (τ k)) ≤ .ofReal δ := by
    simp only [setLAverage_eq, e, div_eq_mul_inv] at l
    refine (sum_le_sum fun k _ => l k).trans ?_
    rw [← sum_mul, ← lintegral_biUnion_finset (t := fun k : ℤ => Set.Ioc (k * η) ((k + 1) * η))
      (fun i _ j _ n => by simpa only [zsmul_eq_mul, Int.cast_add, Int.cast_one] using Set.pairwise_disjoint_Ioc_zsmul η n)
      (fun _ _ => measurableSet_Ioc), ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul' ((setLIntegral_le_lintegral _ _).trans (h.trans (ENNReal.ofReal_mul p.le).le))
  have b (k) : Bdl (A (τ k)) := ((eheight_le_iff q).1 (by simpa using s {k})).1
  refine ⟨τ, m, b, fun k n => ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff q, ENNReal.ofReal_sum_of_nonneg fun _ _ => Degrees.ht_nonneg (b _)]
  have := s ((range n).image fun i : ℕ => k - i)
  rw [sum_image fun _ _ _ _ e => by simpa using e] at this
  simpa only [eht_eq_ofReal_of_finiteHeight (b _)] using this

theorem exists_cuts {U : ℕ} (h : A.height ≤ .ofReal (η * δ)) (k : B.height ≤ .ofReal (η * δ)) (s : B.LawSupportedIn (Set.Icc (-b) b)) (p : 0 < η)
    (q : 0 ≤ δ) (r : (0 : ℝ) < U) : ∃ n s t W, Cuts η (U * η) (2 * U) n s t B W ∧ (∀ i, Bdl (W i)) ∧ (∀ n, ∑ i ∈ range n, ht (W i) ≤ δ) ∧
      (∀ u i, Bdl (A (t u i))) ∧ ∀ u, ∑ i ∈ range n, ht (A (t u i)) ≤ δ := by
  obtain ⟨τ, m, a, a'⟩ := exists_thresholds h p q
  obtain ⟨σ, m', w, w'⟩ := exists_thresholds k p q
  obtain ⟨N, l⟩ := exists_nat_gt (b / η)
  rw [div_lt_iff₀ p] at l
  obtain ⟨lo, hi⟩ := lawSupportedIn_Icc_iff.1 s
  have u (i : ℕ) : (N - i) * η < σ (N - i) ∧ σ (N - i) ≤ (N - i + 1) * η := by simpa using m' (N - i)
  have u' (i : ℕ) : (N - (i + 1)) * η < σ (N - (i + 1 : ℕ)) ∧ σ (N - (i + 1 : ℕ)) ≤ (N - (i + 1) + 1) * η := by simpa using u (i + 1)
  refine ⟨2 * N + 1, fun i => σ (N - i), fun u i => τ (N - U + u - i), fun i => B (σ (N - i)),
    ⟨p, mul_pos r p, by push_cast; ring, fun i => ⟨(N - i) * η, by linarith [(u' i).1], by linarith [(u i).2], fun j => ?_⟩, fun _ => rfl,
      monotone_nat_of_le_succ fun i => B.antitone (by linarith [(u' i).2, (u i).1]), hi _ (l.trans (by simpa using (u 0).1)),
      top_unique (lo.ge.trans (B.antitone ((u' _).2.trans (by push_cast; linarith)))), fun _ => trivial⟩,
    fun _ => w _, w' N, fun _ _ => a _, fun _ => a' _ _⟩
  have := m (N - U + j - i)
  push_cast at this
  constructor <;> linarith [this.1, this.2]

theorem cov_le {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] (X Y : α) {Q : α} (l : rk Q ≤ 1) :
    rk (X ⊓ Q) - rk X * rk Q ≤ rk (Y ⊓ Q) - rk Y * rk Q + dist X Y := by
  linarith [rk_le_rk_add_excess (X ⊓ Q) (Y ⊓ Q), excess_inf_right_le X Y Q, dist_eq_excess_add_excess X Y, mul_le_mul_of_nonneg_right (rk_le_rk_add_excess Y X) (rk_nonneg Q),
    mul_le_mul_of_nonneg_left l (exc_nonneg Y X)]

variable [Sheaves L] [Places L] {Ω : SubField L}

theorem tracks_gr (w : ∀ i, Bdl (W i)) (y : ∀ i, Bdl (Y i)) (c : ∀ i, Neutral (N i)) (h : ∀ n, ∑ i ∈ range n, ht (W i) ≤ δ)
    (k : ∑ i ∈ range n, ht (Y i) ≤ δ) :
    Tracks (4 * δ) (gr W N n Y) fun v a => gr (fun i => redAt v a (W i)) (fun i => redAt v a (N i)) n fun i => redAt v a (Y i) := by
  refine (Tracks.finsetSup (s := range n) fun i _ => (((Tracks.leaf (y i)).inf (.leaf (w (i + 1)))).sup
    ((Tracks.leaf (w i)).inf (.leaf (w (i + 1))))).inf (.leaf (c i).1)).le ?_
  simp only [sum_add_distrib, fun i => (c i).2, add_zero]
  linarith [h n, (sum_range_succ' _ _).symm.trans_le (h (n + 1)), Degrees.ht_nonneg (w 0)]

theorem cost_defect_redAt_bound_of_sum_height_le (w : ∀ i, Bdl (W i)) (c : ∀ i, Neutral (N i)) (k : ∀ i, IsCompl (W i) (N i)) (h : ∑ i ∈ range n, ht (W i) ≤ δ) :
    HasTotalLengthLeCost (2 * δ) fun (v : L.Place) a => defect (fun i => redAt v a (W i)) (fun i => redAt v a (N i)) n := by
  refine (HasTotalLengthLeCost.sum (s := range n) fun i _ => (cost_lengthBound_inf (w i) (c i).1).add (cost_lengthBound_sup (w i) (c i).1)).mono ?_ fun v _ a _ => sum_le_sum fun i _ => ?_
  · simp only [fun i => (k i).inf_eq_bot, fun i => (k i).sup_eq_top, fun i => (c i).2, Degrees.ht_top, ht_bot, add_zero, sub_zero, sum_add_distrib]
    linarith
  · simp [(k i).inf_eq_bot, (k i).sup_eq_top]

variable (Ω) in
def surplus {v : L.Place} {a : ℝ} (H : (Loc v a).Sub Unit) (A : L.SubspaceFlag) : ℝ :=
  (A.map (redMap v a)).meanOn H - ((shade Ω A).map (redMap v a)).meanOn H

theorem meanOn_red_sub_le {v : L.Place} {a : ℝ} (H : (Loc v a).Sub Unit) (A B : L.SubspaceFlag) :
    (A.map (redMap v a)).meanOn H - (B.map (redMap v a)).meanOn H ≤ d2 A B :=
  (meanOn_sub_le ..).trans (((isSpec_redMap v a).dist_le A B).trans (SlidingFunctions.Averages.dist_le_d2 A B))

variable [Integers.Large L]

theorem surplus_bounded (h : Closure Ω) (Z : Flow) (C : ℝ) (one : 1 ≤ c) (pos : 0 < η) : ∃ δ > 0, ∀ (P : Probe L Z) (H) (A : L.SubspaceFlag) (b), P.Over Ω →
    ddeg P.J ≤ C → Reduced P Ω c H → A.LawSupportedIn (Set.Icc (-b) b) → A.height ≤ .ofReal δ → d2 A (shade Ω A) ≤ C →
      P.μ.real {v | 18 * η < surplus Ω (H v) A} ≤ 2 * η := by
  obtain ⟨U, big⟩ := exists_nat_gt (C ^ 2 / (4 * η ^ 2))
  have r : (0 : ℝ) < U := lt_of_le_of_lt (by positivity) big
  rw [div_lt_iff₀ (by positivity)] at big
  obtain ⟨δ₁, p, small⟩ := small_reduced h Z (2 * U) C 8 one (lt_min one_pos pos)
  obtain ⟨δ, q, l, l'⟩ : ∃ δ > 0, 4 * δ ≤ δ₁ ∧ 18 * U * δ ≤ η := ⟨min (δ₁ / 4) (η / (18 * U)), by positivity,
    (le_div_iff₀' four_pos).1 (min_le_left ..), (le_div_iff₀' (by positivity)).1 (min_le_right ..)⟩
  refine ⟨η * δ, mul_pos pos q, fun P H A b o deg red sc low near => ?_⟩
  obtain ⟨n, s, t, W, cuts, w, w', a, a'⟩ := exists_cuts low ((h.height_shade_le A).trans low) (shade_lawSupportedIn_Icc sc) pos q.le r
  have rich : (Integers.constants L).Rich := Integers.rich le_rfl
  choose N neutral compl using fun i => rich.exists_isCompl (Maass.exchangeable_of_constants_le le_rfl (W i))
  have track (u) := tracks_gr (N := N) w (a u) neutral w' (a' u)
  have error {x : ℝ} (n : 0 ≤ x) (l : x ≤ C) : 3 * η + x ^ 2 / (4 * (U * η)) ≤ 4 * η := by
    have : x ^ 2 / (4 * (U * η)) ≤ η := (div_le_iff₀ (by positivity)).2 (by linarith [pow_le_pow_left₀ n l 2])
    linarith
  have c0 := one_pos.trans_le one
  have step (i) : Reduced P Ω c fun v => redAt v _ (W i) := .leaf (cuts.eq i ▸ shade_mem _) (w i)
  let G (v : L.Place) (a : ℝ) := gr (fun i => redAt v a (W i)) (fun i => redAt v a (N i)) n
  have first := small P (fun v => G v _ fun _ => H v) (fun u => gr W N n fun i => A (t u i)) o deg
    (.finsetSup (fun i => ((red.inf c0 (step (i + 1))).sup ((step i).inf c0 (step (i + 1)))).inf c0 (.leaf (h.const (neutral i)) (neutral i).1)) _)
    (fun _ _ l => gr_mono fun i => A.antitone (cuts.mono i l)) (fun u => ⟨(track u).bdl, by linarith [(track u).sharp.nonneg]⟩)
    fun Y y => le_of_mul_le_mul_left ((cuts.shadow (by simp) (error (d2_nonneg ..) near) (isShadow_shade Ω A)
      (isLat_class Ω.toClass) compl y).trans (by linarith)) pos
  have second := (measure_lt_le (((HasTotalLengthLeCost.sum (s := range (2 * U)) fun u _ => (track u).hasTotalLengthLeCost_dist_of_tracks).const_mul pos.le).add
    ((cost_defect_redAt_bound_of_sum_height_le w neutral compl (w' n)).const_mul (c := 5 * (U * η)) (by positivity))) P one pos).trans (c := η)
      (by rw [div_le_iff₀ pos, sum_const, card_range, nsmul_eq_mul]; push_cast; linarith [mul_le_mul_of_nonneg_left l' pos.le])
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add (first.trans (min_le_right ..)) second))
  clear first second small
  intro v m
  by_contra k
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at k m
  have main := (cuts.map (redMap v (c * order P.J v))).le_sum (y := A.map (redMap v _)) (by simp)
    (error (d2_nonneg ..) (((isSpec_redMap ..).d2_le ..).trans near)) (by simp [(isSpec_redMap v _).mean]) (fun i => redAt v _ (N i)) (H v)
  have move := sum_le_sum (s := range (2 * U)) fun u _ =>
    cov_le (G v _ fun i => redAt v _ (A (t u i))) (redAt v _ (gr W N n fun i => A (t u i))) (rk_le_one (G v _ fun _ => H v))
  rw [sum_add_distrib] at move
  simp only [G, map_apply, redMap_apply, surplus, Spec.rk_eq] at main move k m
  linarith [k.2, mul_le_mul_of_nonneg_left k.1 pos.le, mul_le_mul_of_nonneg_left move pos.le, mul_le_mul_of_nonneg_left (min_le_left 1 η) pos.le]

theorem surplus_small (h : Closure Ω) (Z : Flow) (C : ℝ) (one : 1 ≤ c) (pos : 0 < η) : ∃ δ > 0, ∀ (P : Probe L Z) (H) (A : L.SubspaceFlag), P.Over Ω →
    ddeg P.J ≤ C → Reduced P Ω c H → A.height ≤ .ofReal δ → d2 A (shade Ω A) ≤ C → P.μ.real {v | η < surplus Ω (H v) A} ≤ η := by
  have p : 0 < η / 20 := by positivity
  obtain ⟨δ, q, k⟩ := surplus_bounded h Z (C + η) one p
  refine ⟨δ, q, fun P H A o deg red low near => ?_⟩
  obtain ⟨R, r, l⟩ := ((Filter.eventually_gt_atTop (0 : ℝ)).and
    ((A.tendsto_sqTail.comp (Filter.tendsto_pow_atTop two_ne_zero)).sqrt.eventually_le_const (Real.sqrt_zero.trans_lt p))).exists
  obtain ⟨B, sc, lo, d⟩ : ∃ B : L.SubspaceFlag, B.LawSupportedIn (Set.Icc (-R) R) ∧ B.height ≤ A.height ∧ d2 B A ≤ η / 20 :=
    ⟨_, RampLaws.lawSupportedIn_clip₂ A r, (height_max_le ..).trans (height_min_le ..), (RampLaws.l2Dist_truncation_le A r).trans l⟩
  have d' : d2 (shade Ω B) (shade Ω A) ≤ η / 20 := d2_shade_le.trans d
  have k := k P H B R o (by linarith) red sc (lo.trans low) (by
    linarith [d2_triangle B A (shade Ω B), d2_triangle A (shade Ω A) (shade Ω B), d2_comm (shade Ω A) (shade Ω B)])
  refine le_trans (le_trans (measureReal_mono ?_) k) (by linarith)
  intro v m
  simp only [Set.mem_ofPred_eq, surplus] at m ⊢
  linarith [meanOn_red_sub_le (H v) A B, meanOn_red_sub_le (H v) (shade Ω B) (shade Ω A), d2_comm A B]

end FiniteCoverTheory.Shadows.Grading
