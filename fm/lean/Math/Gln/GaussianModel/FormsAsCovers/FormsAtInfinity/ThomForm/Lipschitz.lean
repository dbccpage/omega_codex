import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.Series

namespace FormsAsCovers.Infinity.Thom.Bdd

open Newton Set Metric
open scoped ContDiff

variable {ι κ X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [CompleteSpace E] {U : Set X} {w t : ι → ℝ} {n : ℕ} {F : ι → X → E}

theorem lipschitz (h : Bdd U w F) {K} (c : IsCompact K) (s : K ⊆ U) :
    ∃ C ≥ 0, ∀ i, ∀ x ∈ K, ∀ y ∈ K, ‖F i x - F i y‖ ≤ C * |w i| * ‖x - y‖ := by
  obtain ⟨δ, p, u⟩ := c.exists_cthickening_subset_open h.base.isOpen s
  obtain ⟨C, l⟩ := h.fderiv_le c.cthickening u
  obtain ⟨D, d, m⟩ := h.base.le K c s
  refine ⟨max C (2 * D / δ), by positivity, fun i x hx y hy => ?_⟩
  rcases le_or_gt ‖x - y‖ δ with g | g
  · have b := closedBall_subset_cthickening hy δ
    exact (convex_closedBall y δ).norm_image_sub_le_of_norm_fderiv_le (fun z k => h.base.diff i (u (b k)))
      (fun z k => (l i z (b k)).trans (by gcongr; simp)) (mem_closedBall_self p.le) (mem_closedBall_iff_norm.2 g)
  · grw [norm_sub_le_of_le (m i x hx) (m i y hy), ← g, ← le_max_right]
    exact le_of_eq (by field_simp; ring)

theorem finsum {α : Type} (h : Bdd U w F) (s : κ → Finset α) (j : κ → α → ι) :
    Bdd U (fun k => ∑ a ∈ s k, |w (j k a)|) fun k x => ∑ a ∈ s k, F (j k a) x := by
  refine coind (fun (F : {F : ι → X → E // Bdd U w F}) k x => ∑ a ∈ s k, F.1 (j k a) x) (fun ⟨F, h⟩ => ?_)
    (fun F v => ⟨⟨_, F.2.der v⟩, fun _ _ hx => by rw [fderiv_fun_sum fun _ _ => F.2.base.diff _ hx]; simp⟩) ⟨F, h⟩
  refine ⟨h.base.isOpen, fun _ x hx => .sum fun _ _ => h.base.smooth _ x hx, fun K k s => ?_⟩
  obtain ⟨C, p, m⟩ := h.base.le K k s
  exact ⟨C, p, fun k x hx => by rw [abs_of_nonneg (by positivity), Finset.mul_sum]; exact norm_sum_le_of_le _ fun _ _ => m _ x hx⟩

theorem difference {F : ι → ℝ × X → E} (h : Bdd (univ ×ˢ U) w F) (o : IsOpen U) (m : ∀ i, t i ∈ Icc 0 1) :
    Bdd U (fun i => t i * w i) fun i x => F i (t i, x) - F i (0, x) := by
  refine coind (fun (F : {F : ι → ℝ × X → E // Bdd (univ ×ˢ U) w F}) i x => F.1 i (t i, x) - F.1 i (0, x)) (fun ⟨F, h⟩ => ?_)
    (fun ⟨F, h⟩ v => ⟨⟨_, h.der (0, v)⟩, fun i x hx => ?_⟩) ⟨F, h⟩
  · have s (i t x) (hx : x ∈ U) : ContDiffAt ℝ ∞ (fun x => F i (t, x)) x :=
      ContDiffAt.comp (g := F i) x (h.base.smooth i _ ⟨trivial, hx⟩) (by fun_prop)
    refine ⟨o, fun i x hx => (s i _ x hx).sub (s i _ x hx), fun K k s => ?_⟩
    obtain ⟨C, p, l⟩ := h.lipschitz ((isCompact_Icc (a := 0) (b := 1)).prod k) (prod_mono (subset_univ _) s)
    exact ⟨C, p, fun i x hx => (l i (t i, x) ⟨m i, hx⟩ (0, x) ⟨by simp, hx⟩).trans_eq (by simp; ring)⟩
  · have d (t : ℝ) := (h.base.diff i (x := (t, x)) ⟨trivial, hx⟩).hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
    exact DFunLike.congr_fun ((d (t i)).sub (d 0)).fderiv v

variable {W : ι → Forms n} (h : Bdd (dom n) w fun i => W i)
include h

theorem dil_joint : Bdd (univ ×ˢ dom n) w fun i (z : ℝ × Point n) => Thom.dil z.1 (W i) z.2 := by
  have o := (isOpen_univ (X := ℝ)).prod (isOpen_dom (n := n))
  have c : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) := Complex.ofRealCLM.contDiff
  exact ((const (f := fun (z : ℝ × Point n) (s : Finset (Idx n)) => (z.1 : ℂ) ^ ∑ a ∈ s, isA a) o fun _ _ => by fun_prop).bilin
    (.mul ℝ _) (h.pull (Φ := fun z : ℝ × Point n => zoom z.1 z.2) o (fun _ _ => by simp only [zoom_apply]; fun_prop) fun _ m => m.2)).congr
    fun i z _ => dil_apply ..

variable (m : ∀ i, t i ∈ Icc 0 1)
include m

theorem bdd_dilates : Bdd (dom n) w fun i => Thom.dil (t i) (W i) := h.dil_joint.slice isOpen_dom isCompact_Icc (subset_univ _) m

theorem dil_sub : Bdd (dom n) (fun i => t i * w i) fun i x => Thom.dil (t i) (W i) x - Thom.dil 0 (W i) x := h.dil_joint.difference isOpen_dom m

end FormsAsCovers.Infinity.Thom.Bdd
