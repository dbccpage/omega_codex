import Gln.GaussianModel.AllRanks.Chain.Blocks.Defs
import Gln.GaussianModel.AllRanks.Chain.Green

noncomputable section

namespace Grand.Chain

open MeasureTheory Filter Topology 𝔸 Set Blocks

variable {n N : ℕ} {S : Radii n} {φ : Test (Fin n) ℝ} {s : ℝ}

theorem Blocks.exists_integrableOn_decay {ι : Type} [Fintype ι] {μ : Measure (ι → 𝔸)} [SFinite μ] {U y} {k : ℕ} {C R : ℝ} (o : U ∈ 𝓝 0)
    (h : ∀ a, R ≤ ‖a‖ → μ {x | x - vec a y ∈ U} ≤ .ofReal (C * (1 + ‖a‖) ^ k)) :
    ∃ Y ∈ 𝓝 y, ∀ᶠ l : ℕ in atTop, IntegrableOn (fun x => decay l (real x)) {x | l ≤ ‖real x‖ ∧ finite x ∈ Y} μ := by
  obtain ⟨r, p, M, z, s⟩ := exists_box_subset o
  obtain ⟨A, a, b⟩ := exists_lintegral_decay_le ι p k
  have := b (μ.restrict {x | R + r ≤ ‖real x‖ ∧ finite x - y ∈ lattice ι M}) (.ofReal C) fun a => by
    rw [Measure.restrict_apply (isClosed_le (by fun_prop) (by fun_prop)).measurableSet, ← ENNReal.ofReal_mul' (by positivity)]
    by_cases l : R ≤ ‖a‖
    · exact le_trans (measure_mono fun x m => s (a := x - vec a y) ⟨m.1, m.2.2⟩) (h a l)
    · refine le_trans (measure_mono (t := ∅) ?_) (by simp)
      exact fun x ⟨(b : _ ≤ r), c, _⟩ => l (by linarith [norm_sub_norm_le (real x) a])
  refine ⟨_, (continuous_id.sub continuous_const).tendsto' y 0 (sub_self y) ((isOpen_lattice (q := M) (mod_cast z)).mem_nhds (zero_mem _)), ?_⟩
  filter_upwards [eventually_ge_atTop (Fintype.card ι + 1 + k), tendsto_natCast_atTop_atTop.eventually_ge_atTop (R + r)] with l c d
  refine ⟨Continuous.aestronglyMeasurable (by fun_prop), lt_of_le_of_lt ?_ (this.trans_lt (by finiteness))⟩
  refine lintegral_mono' (Measure.restrict_mono (by exact fun x m => ⟨d.trans m.1, m.2⟩) le_rfl) fun x => ?_
  rw [Real.enorm_of_nonneg (decay_pos ..).le]; unfold decay; gcongr; simp

theorem Blocks.abs_le_mul_norm (z : N ≠ 0) (l : φ.level ∣ N) (e : φ 0 = 0) {x} (m : finite x ∈ lattice _ N) : |φ x| ≤ φ.seminorm 1 * ‖real x‖ := by
  rw [(Test.hasLevel_iff.2 ⟨z, l⟩).periodic (x := x) (y := vec (real x) 0) rfl (by simpa)]
  simpa [e] using convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (C := φ.seminorm 1) (fun _ _ => (φ.slice 0).differentiableAt)
    (fun u _ => le_trans (by simpa using le_mul_of_one_le_left (norm_nonneg _) (by simp)) (Schwartz.size_le_iff.1 (Test.seminorm_le_iff.1 le_rfl 0) 1 le_rfl u))
    (mem_univ 0) (mem_univ (real x))

namespace Radii

instance sFinite_early : SFinite (S.early s) := by unfold early; infer_instance

theorem tendsto_integral_green {f : (Fin n → 𝔸) → ℝ} (i : ∀ s, Integrable f (S.early s)) (s) :
    Tendsto (fun a => ∫ x, f x ∂S.green a s) atBot (𝓝 (∫ x, f x ∂S.early s)) := by
  refine .congr' ((eventually_le_atBot s).mono fun a l => ?_) (sub_zero (∫ x, f x ∂S.early s) ▸ (S.tendsto_integral_early (i 0)).const_sub _)
  dsimp only
  rw [← S.early_add l, integral_add_measure (i a) ((i s).mono_measure (S.green_le_early le_rfl)), add_sub_cancel_left]

theorem map_smul_early (S : Radii n) {k : ℚ} (z : k ≠ 0) (s) : (S.early s).map (k • ·) = S.early (S.scale k s) := Measure.ext_of_lintegral _ fun f m => by
  refine tendsto_nhds_unique ?_ ((S.tendsto_lintegral_early f _).comp (S.scale k).tendsto_atBot)
  simp only [Function.comp_def, ← S.map_smul z, lintegral_map m (continuous_const_smul k).measurable]
  exact S.tendsto_lintegral_early _ s

namespace Begins

theorem exists_majorant (h : S.Begins) {K} (k : IsCompact K) (z : N ≠ 0) (s) : ∃ F, Integrable F (S.early s) ∧ (∀ x, 0 ≤ F x) ∧
    ∀ φ : Test (Fin n) ℝ, φ.level ∣ N → φ 0 = 0 → ∀ x ∈ K, |φ x| ≤ φ.seminorm 1 * F x := by
  have c := k.diff ((isOpen_lattice (q := N) (mod_cast z)).preimage continuous_finite)
  have a (x) := indicator_nonneg (s := K) (fun x _ => norm_nonneg (real x)) x
  have b (x) := indicator_nonneg (s := K \ finite ⁻¹' (lattice (Fin n) N : Set (Fin n → 𝔸f))) (fun _ _ => zero_le_one' ℝ) x
  refine ⟨_, ((h.integrableOn_norm s k).integrable_indicator k.measurableSet).add
    ((integrableOn_const (C := 1) (h.early_lt_top s c (by simp)).ne).integrable_indicator c.measurableSet), fun x => add_nonneg (a x) (b x), fun φ l e x m => ?_⟩
  have := φ.seminorm_nonneg 1
  by_cases i : finite x ∈ lattice _ N
  · grw [Pi.add_apply, ← b x, indicator_of_mem m, add_zero, abs_le_mul_norm z l e i]
  · grw [Pi.add_apply, ← a x, indicator_of_mem (by exact ⟨m, i⟩), abs_le_decay φ 0, φ.seminorm_mono zero_le_one] <;> simp [decay]

theorem integrable (h : S.Begins) (k : HasCompactSupport φ) (e : φ 0 = 0) (s) : Integrable φ (S.early s) :=
  have ⟨_, i, _, b⟩ := h.exists_majorant k φ.level_pos.ne' s
  (integrableOn_iff_integrable_of_support_subset (subset_tsupport φ)).1 <|
    (i.const_mul _).restrict.mono' φ.continuous.aestronglyMeasurable (ae_restrict_of_forall_mem k.isCompact.measurableSet (b φ dvd_rfl e))

theorem integrableOn_decay (h : S.Begins) (g : S.Grows) {Y} (c : IsCompact Y) :
    ∀ᶠ l : ℕ in atTop, IntegrableOn (fun x => decay l (real x)) {x | l ≤ ‖real x‖ ∧ finite x ∈ Y} (S.early 0) := by
  refine c.induction_on (by simp) (fun _ _ s a => a.mono fun _ i => i.mono_set fun _ m => ⟨m.1, s m.2⟩)
    (fun _ _ a b => (a.and b).mono fun _ i => (i.1.union i.2).mono_set fun _ => and_or_left.1) fun y _ => ?_
  obtain ⟨s, U, o, k, C, R, b⟩ := g y
  obtain ⟨A, a, i⟩ := exists_integrableOn_decay o b
  obtain ⟨K, c, o⟩ := exists_compact_mem_nhds (0 : Fin n → 𝔸)
  obtain ⟨C, b⟩ := h.bounded s (max s 0) c
  obtain ⟨B, b, j⟩ := exists_integrableOn_decay (μ := S.green s (max s 0)) (y := y) (k := 0) (C := C) (R := 0) o fun a _ => by
    simpa [neg_add_eq_sub, preimage] using b (-vec a y)
  refine ⟨A ∩ B, mem_nhdsWithin_of_mem_nhds (inter_mem a b), (i.and j).mono fun l i => .mono_measure ?_ (S.early_mono (le_max_right s 0))⟩
  rw [← S.early_add (le_max_left s 0)]
  exact .add_measure (i.1.mono_set fun _ m => ⟨m.1, m.2.1⟩) (i.2.mono_set fun _ m => ⟨m.1, m.2.2⟩)

theorem tempered (h : S.Begins) (g : S.Grows) : S.Tempered := fun N z => by
  obtain ⟨k, one, i⟩ := ((eventually_ge_atTop 1).and (h.integrableOn_decay g (isCompact_lattice (q := (N : ℚ)⁻¹)))).exists
  obtain ⟨F, j, p, b⟩ := h.exists_majorant (isCompact_box k (N : ℚ)⁻¹) z 0
  have i := j.add (i.integrable_indicator ((isClosed_le continuous_const continuous_real.norm).and (isCompact_lattice.isClosed.preimage continuous_finite)).measurableSet)
  set A := {x : Fin n → 𝔸 | k ≤ ‖real x‖ ∧ finite x ∈ (lattice (Fin n) (N : ℚ)⁻¹ : Set _)}
  have q (x) := indicator_nonneg (s := A) (fun x _ => (decay_pos k (real x)).le) x
  refine ⟨k, ∫ x, F x + A.indicator (fun x => decay k (real x)) x ∂S.early 0, fun φ l e s => ?_⟩
  have := φ.seminorm_nonneg k
  have pos (x) := mul_nonneg this (add_nonneg (p x) (q x))
  rw [mul_comm, ← integral_const_mul]
  refine (integral_mono (S.integrable φ s 0).abs ((i.const_mul (φ.seminorm k)).mono_measure (S.green_le_early le_rfl)) fun x => ?_).trans
    (integral_mono_measure (S.green_le_early le_rfl) (.of_forall pos) (i.const_mul _))
  by_cases n : φ x = 0
  · simpa [n] using pos x
  have m := (Test.hasLevel_iff.2 ⟨z, l⟩).support n
  have := p x
  dsimp only [Pi.add_apply]
  obtain r | r := le_total ‖real x‖ k
  · grw [← q x, add_zero, b φ l e x ⟨r, m⟩, φ.seminorm_mono one]
  · grw [← p x, zero_add, indicator_of_mem (by exact ⟨r, m⟩), abs_le_decay φ k]

end Begins

end Grand.Chain.Radii
