import Gln.GaussianModel.FiniteCovers.Rigidity.LipschitzFunctions

namespace FiniteCoverTheory.Rigid
open GaussianFoundations MeasureTheory Function

variable {Z : Flow}

private theorem integrable {κ : Z → ℝ} (h : IsRegion κ) : Integrable κ := h.smooth.continuous.integrable_of_hasCompactSupport h.compact

theorem Measures.exists_region {S : Set Z} (m : MeasurableSet S) (p : volume S ≠ 0) :
    ∃ B, ∀ ε > 0, ∃ κ, IsRegion κ ∧ (∀ ζ, κ ζ ≠ 0 → |Z.pos ζ| ≤ B) ∧ ∫ ζ in Sᶜ, κ ζ ≤ ε := by
  obtain ⟨K, s, k, p⟩ := m.exists_lt_isCompact (pos_iff_ne_zero.2 p)
  obtain ⟨B, b⟩ := k.exists_bound_of_continuousOn Z.continuous_pos.continuousOn
  have q : 0 < volume.real K := ENNReal.toReal_pos p.ne' k.measure_ne_top
  refine ⟨B + 1, fun ε e => ?_⟩
  obtain ⟨U, u, o, -, l⟩ := k.measurableSet.exists_isOpen_sdiff_lt (μ := volume) k.measure_ne_top (ENNReal.ofReal_pos.2 (mul_pos e q)).ne'
  obtain ⟨κ, h, t, le⟩ := exists_region_between k (o.inter (isOpen_lt Z.continuous_pos.abs continuous_const))
    (Set.subset_inter u fun ζ m => (b ζ m).trans_lt (lt_add_one B)) p.ne'
  refine ⟨κ, h, fun ζ n => le_of_lt (t (subset_tsupport _ n)).2, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero m.compl (Set.sdiff_subset_compl U S) fun ζ n =>
    image_eq_zero_of_notMem_tsupport fun a => n.2 ⟨(t a).1, n.1⟩]
  replace l := (measure_mono (Set.sdiff_subset_sdiff_right s)).trans_lt l
  refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const l.lt_top fun ζ _ => (abs_of_nonneg (h.nonneg ζ)).trans_le (le ζ)).trans ?_)
  exact (inv_mul_le_iff₀' q).2 (ENNReal.toReal_le_of_le_ofReal (by positivity) l.le)

theorem exists_regions {d : ℕ} [NeZero d] {S : Fin d → Set Z} (m : ∀ l, MeasurableSet (S l)) (p : ∀ l, volume (S l) ≠ 0)
    (h : Pairwise (Disjoint on S)) : ∃ (j : Z → Fin d) (B : ℝ), Measurable j ∧ ∀ ε > 0, ∃ κ, IsRegion κ ∧ (∀ ζ, κ ζ ≠ 0 → |Z.pos ζ| ≤ B) ∧
      ∫ ζ in {ζ | ζ ∉ S (j ζ)}, κ ζ ≤ ε ∧ ∀ l, ∫ ζ in {ζ | j ζ = l}, κ ζ ≤ 2 / d := by
  obtain ⟨j, mj, eq⟩ := exists_measurable_piecewise S m (fun l _ => l) (fun _ => measurable_const) fun k l n => by simp [(h n).inter_eq]
  choose B b using fun l => Measures.exists_region (m l) (p l)
  obtain ⟨A, a⟩ := Finite.exists_le B
  have pos : (0 : ℝ) < d := mod_cast NeZero.pos d
  refine ⟨j, A, mj, fun ε e => ?_⟩
  choose κ r s small using fun l => b l (min ε (d : ℝ)⁻¹) (by positivity)
  have sum (U) : ∫ ζ in U, (d : ℝ)⁻¹ * ∑ l, κ l ζ = (d : ℝ)⁻¹ * ∑ l, ∫ ζ in U, κ l ζ := by
    rw [integral_const_mul, integral_finsetSum _ fun l _ => (integrable (r l)).integrableOn]
  have le (l) {U} (u : U ⊆ (S l)ᶜ) : ∫ ζ in U, κ l ζ ≤ ε ∧ ∫ ζ in U, κ l ζ ≤ (d : ℝ)⁻¹ :=
    le_min_iff.1 ((setIntegral_mono_set (integrable (r l)).integrableOn (.of_forall (r l).nonneg) (.of_forall u)).trans (small l))
  refine ⟨_, ⟨(Smooth.sum (fun l => (r l).smooth) .univ).const_mul (d : ℝ)⁻¹, .mul_left ?_,
    fun ζ => mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => (r l).nonneg ζ), by simpa [fun l => (r l).integral, pos.ne'] using sum .univ⟩,
    fun ζ n => ?_, ?_, fun l => ?_⟩
  · exact Finset.univ.sum_fn κ ▸ Finset.univ.sum_induction κ HasCompactSupport (fun _ _ => .add) .zero fun l _ => (r l).compact
  · obtain ⟨l, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul n)
    exact (s l ζ n).trans (a l)
  · rw [sum, inv_mul_le_iff₀ pos]
    exact (Finset.sum_le_sum fun l _ => (le l (U := {ζ | ζ ∉ S (j ζ)}) fun ζ n m => n (by rwa [eq l m])).1).trans (by simp)
  · rw [sum, inv_mul_eq_div]
    gcongr
    refine (Finset.sum_le_sum (g := fun k => (if k = l then 1 else 0) + (d : ℝ)⁻¹) fun k _ => ?_).trans (by norm_num [Finset.sum_add_distrib, pos.ne'])
    split_ifs with n
    · grw [setIntegral_le_integral (integrable (r k)) (.of_forall (r k).nonneg), (r k).integral]; simp
    · simpa using (le k (U := {ζ | j ζ = l}) fun ζ e m => n ((eq k m).symm.trans e)).2

end FiniteCoverTheory.Rigid
