import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Algebraic
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Substitution

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set MeasureTheory

variable {F : Type} [Field F] [Algebra Qbar F] {d : ℕ} {C : Coordinates F d} {ι : Qbar →+* ℂ}
  {R : AffineModel C} {W : IntermediateField Qbar F} {f : F} {e t : Set F}

theorem exists_bounded_cover (ι : Qbar →+* ℂ) {u : Point F → Set F} (hu : ∀ z, (u z).Finite) (h : ∀ z, u z ⊆ z.ring) :
    ∃ (I : Finset (Point F)) (c : ℕ), ∀ σ : F →+* ℂ, (∀ a, σ (algebraMap Qbar F a) = ι a) →
      ∃ z ∈ I, ∀ g ∈ u z, ‖σ g‖ ≤ c := by
  obtain ⟨I, hI⟩ := Point.exists_finite_cover finite_empty hu fun z _ => ⟨z, h z⟩
  use I
  by_contra! H
  choose σ hσ H using H
  let V : ValuationSubring F :=
    { carrier := {g | ∃ c, ∀ᶠ n in hyperfilter ℕ, ‖σ n g‖ ≤ c}
      zero_mem' := ⟨0, by simp⟩
      one_mem' := ⟨1, by simp⟩
      neg_mem' := by simp
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, (ha.and hb).mono fun n h => by rw [map_add]; exact norm_add_le_of_le h.1 h.2⟩
      mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, (ha.and hb).mono fun n h => by rw [map_mul]; exact norm_mul_le_of_le h.1 h.2⟩
      mem_or_inv_mem' := fun g => ((hyperfilter ℕ).em fun n => ‖σ n g‖ ≤ 1).imp (⟨1, ·⟩) fun h =>
        ⟨1, h.mono fun n h => by simpa using inv_le_one_of_one_le₀ (not_le.1 h).le⟩ }
  obtain ⟨z, hz, hV⟩ := hI V (fun a => ⟨‖ι a‖, by simp [hσ]⟩) (empty_subset _)
  have : ∀ᶠ n : ℕ in hyperfilter ℕ, ∀ g ∈ u z, ‖σ n g‖ ≤ n := (hu z).eventually_all.2 fun g hg => by
    obtain ⟨c, hc⟩ := hV hg
    filter_upwards [hc, Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_ge_atTop c)] with n using le_trans
  obtain ⟨n, hn⟩ := this.exists
  obtain ⟨g, hg, hlt⟩ := H n z hz
  exact (hn g hg).not_gt hlt

theorem integrable_of_mem_topForms (he : IsLinearSystem W e) (hR : e ⊆ R.ring) (hf : f ∈ C.topForms e) :
    Integrable fun p : R.domain ι => ‖value f p‖ ^ 2 / size e p ^ 2 := by
  by_cases hfR : f ∈ R.ring
  swap
  · simp [AffineModel.value_of_notMem _ hfR]
  by_cases h0 : f = 0
  · simp [h0]
  choose s hs y hy h hh hf using (C.mem_topForms he.nonempty).1 hf
  choose C' hC' using fun z => C.exists_of_jacobian_ne_zero (right_ne_zero_of_mul ((hf z).symm.trans_ne h0))
  simp only [← hC'] at hy hf
  obtain ⟨I, c, hI⟩ := exists_bounded_cover ι (fun z => (finite_range (C' z).x).insert (h z))
    fun z => insert_subset (hh z) (range_subset_iff.2 (hy z))
  obtain ⟨R', hle, hS⟩ := R.exists_superset (I.finite_toSet.biUnion fun z _ => ((finite_range (C' z).x).union
    (finite_range fun k : Fin d × Fin d => (C' z).D k.1 (C.x k.2))).insert (C.jacobian (C' z).x))
  simp only [iUnion₂_subset_iff, insert_subset_iff, union_subset_iff, range_subset_iff, Prod.forall] at hS
  let G z (p : R'.domain ι) : ℝ := (Metric.closedBall 0 c).indicator (fun _ => (c : ℝ) ^ 2) (fun i => value ((C' z).x i) p) *
    ‖value (C.jacobian (C' z).x) p‖ ^ 2
  have hG z (hz : z ∈ I) : Integrable (G z) := by
    obtain ⟨R₁, Φ, -, hΦ, hint⟩ := R'.exists_change ι (C' z) (hS z hz).2.1 (hS z hz).2.2
    refine ((hint _).1 ((integrableOn_const (C := (c : ℝ) ^ 2) (AffineModel.volume_preimage_lt_top
      (isCompact_closedBall 0 c)).ne).integrable_indicator (continuous_proj.measurable measurableSet_closedBall))).congr
        (.of_forall fun p => ?_)
    simp only [G, ← hΦ]
    rfl
  have hc := continuous_size (ι := ι) (R := R) he.finite
  have hπ := (isMorphism_restrict (ι := ι) hle).continuous
  refine (AffineModel.integrable_restrict_iff hle (by fun_prop)).1
    ((integrable_finsetSum I hG).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_)
  filter_upwards [R'.ae_exists_embedding ι] with p ⟨σ, hι, hσ⟩
  obtain ⟨z, hz, hb⟩ := hI σ hι
  refine le_trans ?_ (Finset.single_le_sum (f := (G · p))
    (fun z _ => mul_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _) _) (sq_nonneg _)) hz)
  have hm : (fun i => value ((C' z).x i) p) ∈ Metric.closedBall 0 c := mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg c.cast_nonneg).2 fun i => hσ _ ((hS z hz).2.1 i) ▸ hb _ (.inr ⟨i, rfl⟩))
  simp only [G, indicator_of_mem hm]
  rw [Real.norm_of_nonneg (by positivity)]
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  grw [← norm_le_size _ he.finite (hs z), ← hb _ (.inl rfl), value_restrict _ _ hfR, value_restrict _ _ (hR (hs z)),
    hσ _ (hle hfR), hσ _ (hle (hR (hs z))), hσ _ (hS z hz).1, hf z]
  exact le_of_eq (by simp only [map_mul, norm_mul]; ring)

open Metric in
theorem exists_eventually_norm_le {M : RiemannDomain d} {a b : M → ℂ} (ha : ∀ p, SmoothAt ℂ a p)
    (hb : ∀ p, SmoothAt ℂ b p) (hi : LocallyIntegrable fun p => ‖a p / b p‖ ^ 2) (p : M) :
    ∃ c, ∀ᶠ q in 𝓝 p, b q ≠ 0 → ‖a q‖ ≤ c * ‖b q‖ := by
  obtain ⟨U, hU, hi⟩ := hi p
  obtain ⟨r, hr, hs, hsub⟩ := exists_isSection_subset hU
  have := (hi.mono_set hsub).2.ne
  simp only [hs.lintegral_image, enorm_pow, enorm_norm] at this
  obtain ⟨c, hc⟩ := Liouville.exists_bound (d := d) (half_pos hr) this
  use c
  rw [← map_sheet_nhds, eventually_map]
  filter_upwards [ball_mem_nhds _ (half_pos hr)] with x hx h0
  have hx : ball x (r / 2) ⊆ ball (M.proj p) r := ball_half_subset _ hx
  rw [← div_le_iff₀ (norm_pos_iff.2 h0), ← norm_div]
  exact hc (fun y => a (sheet p y) / b (sheet p y)) (fun y => b (sheet p y)) x
    (fun y hy => (((hs.smoothAt_iff (hx hy)).1 (hb _)).differentiableAt (by simp)).differentiableWithinAt)
    (fun y hy h0 => ((hs.smoothAt_iff (hx hy)).1 ((ha _).div (hb _) h0)).differentiableAt (by simp)) h0
    (lintegral_mono_set (inter_subset_left.trans hx))

theorem locallyIntegrable_of_change {C' : Coordinates F d} (R₁ : AffineModel C') (he : IsLinearSystem W e)
    (heR : e ⊆ R.ring) {s b : F} (hs : s ∈ e) (he₁ : ∀ s' ∈ e, s' / s ∈ R₁.ring) (hb : b ∈ R₁.ring) (h0 : b ≠ 0)
    {n : ℕ} {c : Fin n → ℂ} {f : Fin n → F} (hf : ∀ j, f j ∈ R.ring)
    (ha : ∀ j, b * (f j / (s * C.jacobian C'.x)) ∈ R₁.ring)
    (hi : Integrable fun p : R.domain ι => ‖∑ j, c j * value (f j) p‖ ^ 2 / size e p ^ 2) :
    LocallyIntegrable fun p : R₁.domain ι =>
      ‖(∑ j, c j * value (b * (f j / (s * C.jacobian C'.x))) p) / value b p‖ ^ 2 := by
  obtain ⟨G, hG⟩ := R₁.fg
  obtain ⟨R₂, h₂, hS⟩ := R.exists_superset
    ((G.finite_toSet.union (finite_range fun k : Fin d × Fin d => C'.D k.1 (C.x k.2))).insert (C.jacobian C'.x))
  have h₁ : R₁.ring ≤ R₂.ring := hG ▸ Algebra.adjoin_le fun g hg => hS (.inr (.inl hg))
  obtain ⟨R₃, Φ, h₃, hΦ, hint⟩ := R₂.exists_change ι C' (fun i => h₁ (R₁.x_mem i)) fun i j => hS (.inr (.inr ⟨(i, j), rfl⟩))
  have hfin := he.finite.image (· / s)
  have hc := continuous_size (ι := ι) (R := R) he.finite
  have hc₁ := continuous_size (ι := ι) (R := R₁) hfin
  have hπ := (isMorphism_restrict (ι := ι) (h₁.trans h₃)).continuous
  have hpos (p : R₁.domain ι) : 0 < size ((· / s) '' e) p :=
    lt_of_lt_of_le (by simp [he.ne_zero hs]) (norm_le_size p hfin ⟨s, hs, rfl⟩)
  suffices h : Integrable fun p : R₁.domain ι =>
      ‖(∑ j, c j * value (b * (f j / (s * C.jacobian C'.x))) p) / value b p‖ ^ 2 / size ((· / s) '' e) p ^ 2 by
    simpa only [div_mul_cancel₀ _ (pow_pos (hpos _) 2).ne'] using h.locallyIntegrable.mul_continuous (hc₁.fun_pow 2)
  rw [← AffineModel.integrable_restrict_iff (h₁.trans h₃) (by fun_prop), hint]
  refine ((AffineModel.integrable_restrict_iff h₂ (by fun_prop)).2 hi).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [R₂.ae_exists_embedding ι] with p ⟨σ, _, hσ⟩
  have e₁ {g} (hg : g ∈ R₁.ring) : value g (restrict (h₁.trans h₃) (Φ p)) = σ g := by
    rw [value_restrict _ _ hg, hΦ, hσ g (h₁ hg)]
  have e₂ {g} (hg : g ∈ R.ring) : value g (restrict h₂ p) = σ g := by rw [value_restrict _ _ hg, hσ g (h₂ hg)]
  obtain ⟨s', hs', hsize⟩ := exists_size_eq (restrict h₂ p) he.finite he.nonempty
  have hle := norm_le_size (restrict (h₁.trans h₃) (Φ p)) hfin ⟨s', hs', rfl⟩
  rw [e₁ (he₁ s' hs'), map_div₀, norm_div] at hle
  have := (map_ne_zero σ).2 h0
  have := (map_ne_zero σ).2 (he.ne_zero hs)
  have := (map_ne_zero σ).2 (he.ne_zero hs')
  have := (map_ne_zero σ).2 (C.jacobian_ne_zero C')
  grw [Real.norm_of_nonneg (by positivity), ← hle]
  simp only [e₁ (ha _), e₁ hb, e₂ (hf _), hsize, e₂ (heR hs'), hσ _ (hS (.inl rfl)), map_mul, map_div₀,
    mul_left_comm (c _), ← Finset.mul_sum, ← mul_div_assoc (c _), ← Finset.sum_div, norm_div, norm_mul]
  exact le_of_eq (by field_simp)

theorem mem_span_topForms (hW : IsSmoothLevel W t) (hR : R.IsModelOf W) (he : IsFree W t e) (heR : e ⊆ R.ring)
    {h : R.domain ι → ℂ} (hh : ∀ p, SmoothAt ℂ h p) (hi : Integrable fun p => ‖h p‖ ^ 2 / size e p ^ 2) :
    h ∈ Submodule.span ℂ (value '' (C.topForms e ∩ R.ring : Set F)) := by
  have ht := hW.isLinearSystem
  obtain ⟨B, -, hB, H⟩ := exists_finite_span (ι := ι) he.1 heR
  obtain ⟨n, c, f, hc, hf, hsum⟩ := exists_independent_sum (V := R.ring.toSubmodule) le_rfl
    (Submodule.span_mono (image_mono hB) (H h hh hi))
  simp only [hsum] at hi
  refine mem_span_of_eq_sum hsum fun j => ⟨(C.mem_topForms he.1.nonempty).2 fun z => ?_, hf j⟩
  obtain ⟨s, hs, hes⟩ := he.2 z
  obtain ⟨C', hC'⟩ := hW.exists_isEtaleAt C z
  obtain ⟨R₁, hR₁, hz, he₁⟩ := AffineModel.exists_of_isEtaleAt hW hC' (he.1.finite.image (· / s)) (image_subset_iff.2 hes)
  have hz : R₁.ring ≤ z.subalgebra := fun _ h => Point.mem_ring_of_mem_stalk (hz h)
  choose b hb h0 ha using fun j => hR₁.exists_denominator _ (div_mem (hR.mem _ (hf j)) (mul_mem (he.1.subset hs)
    (C.jacobian_mem (fun i => hR.mem _ (R.x_mem i)) fun i => hR₁.mem _ (R₁.x_mem i))))
  obtain ⟨b, hb, h0, ha⟩ : ∃ b ∈ R₁.ring, b ≠ 0 ∧ ∀ j, b * (f j / (s * C.jacobian C'.x)) ∈ R₁.ring :=
    ⟨∏ j, b j, prod_mem fun j _ => hb j, Finset.prod_ne_zero_iff.2 fun j _ => h0 j, fun j => by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_assoc]
      exact mul_mem (prod_mem fun j _ => hb j) (ha j)⟩
  obtain ⟨K, hK⟩ := exists_eventually_norm_le (fun p => by fun_prop) (smoothAt_value · b)
    (locallyIntegrable_of_change R₁ he.1 heR hs (image_subset_iff.1 he₁) hb h0 hf ha hi) (point ι z hz)
  obtain ⟨l, hl⟩ := exists_approaches ι z
  refine ⟨s, hs, C'.x, fun i => hz (R₁.x_mem i), _,
    hl.div_mem (f := fun j => b * (f j / (s * C.jacobian C'.x))) hc h0 K ?_ j, ?_⟩
  · filter_upwards [hl.eventually_point hz hK, hl.ne_zero h0] with y ⟨hy, h⟩ h0
    simp only [value_point y hy hb, value_point y hy (ha _)] at h
    exact h (by simpa)
  · field_simp [he.1.ne_zero hs, C.jacobian_ne_zero C']

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
