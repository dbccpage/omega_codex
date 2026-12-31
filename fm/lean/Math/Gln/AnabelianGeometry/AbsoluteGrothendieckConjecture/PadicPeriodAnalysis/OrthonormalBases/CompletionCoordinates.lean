import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.Statement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases

open Filter Topology

section Ultra

variable {L : Type*} [NormedField L] [IsUltrametricDist L]

theorem nonneg_of_orthonormalUpToConstant {ι : Type*} {S : Subfield L} {e : ι → L} {c : ℝ}
    (h : orthonormalUpToConstant S e c) (o : ι) : 0 ≤ c := by
  classical
  by_contra hc
  replace hc := not_le.mp hc
  have := h.2 {o} (fun _ => 1) (fun _ _ => S.one_mem) o (Finset.mem_singleton_self o)
  have h2 : c * ‖∑ j ∈ ({o} : Finset ι), (fun _ => (1 : L)) j * e j‖ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hc.le (norm_nonneg _)
  simp at this h2
  linarith

theorem norm_sum_mul_le_of_norm_le {ι : Type*} {e : ι → L} (he : ∀ i, ‖e i‖ ≤ 1) (t : Finset ι) (b : ι → L)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i ∈ t, ‖b i‖ ≤ M) : ‖∑ i ∈ t, b i * e i‖ ≤ M := by
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM
  intro i hi
  rw [norm_mul]
  calc ‖b i‖ * ‖e i‖ ≤ M * 1 := mul_le_mul (hb i hi) (he i) (norm_nonneg _) hM
    _ = M := mul_one M

end Ultra

theorem completionCoordinates_thm (L : Type*) [NormedField L] [IsUltrametricDist L] [CompleteSpace L] :
    completionCoordinates L := by
  classical
  intro S hS ι e c hO f hf
  obtain ⟨x, hxS, hxf⟩ := mem_closure_iff_seq_limit.mp hf
  simp only [finiteCombinations, Set.mem_ofPred_eq] at hxS
  choose s la hla hx using hxS
  set μ : ℕ → ι → L := fun n i => if i ∈ s n then la n i else 0 with hμdef
  have hμS : ∀ n i, μ n i ∈ S := by
    intro n i
    simp only [hμdef]
    split_ifs with h
    · exact hla n i h
    · exact S.zero_mem
  have hμsum : ∀ n (t : Finset ι), s n ⊆ t → ∑ i ∈ t, μ n i * e i = x n := by
    intro n t ht
    calc ∑ i ∈ t, μ n i * e i = ∑ i ∈ s n, μ n i * e i :=
          (Finset.sum_subset ht (fun i _ hi => by simp [hμdef, hi])).symm
      _ = ∑ i ∈ s n, la n i * e i := Finset.sum_congr rfl (fun i hi => by simp [hμdef, hi])
      _ = x n := (hx n).symm
  have hdiff : ∀ n m i, ‖μ n i - μ m i‖ ≤ c * ‖x n - x m‖ := by
    intro n m i
    have h1 : s n ⊆ insert i (s n ∪ s m) := fun j hj => by simp [hj]
    have h2 : s m ⊆ insert i (s n ∪ s m) := fun j hj => by simp [hj]
    have := hO.2 (insert i (s n ∪ s m)) (fun j => μ n j - μ m j)
      (fun j _ => S.sub_mem (hμS n j) (hμS m j)) i (Finset.mem_insert_self _ _)
    rwa [Finset.sum_congr rfl (fun j _ => sub_mul (μ n j) (μ m j) (e j)), Finset.sum_sub_distrib,
      hμsum n _ h1, hμsum m _ h2] at this
  have hbd : ∀ n i, ‖μ n i‖ ≤ c * ‖x n‖ := by
    intro n i
    have h1 : s n ⊆ insert i (s n) := Finset.subset_insert _ _
    have := hO.2 (insert i (s n)) (μ n) (fun j _ => hμS n j) i (Finset.mem_insert_self _ _)
    rwa [hμsum n _ h1] at this
  have hfx : Tendsto (fun n => ‖f - x n‖) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := f)).sub hxf).norm
    simpa using this
  by_cases hι : IsEmpty ι
  · have := hι
    refine ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i, ?_, ?_, ?_⟩
    · rw [Filter.cofinite_eq_bot]; exact tendsto_bot
    · have hx0 : ∀ n, x n = 0 := fun n => by
        rw [hx n, Finset.eq_empty_of_isEmpty (s n), Finset.sum_empty]
      have hx0' : x = fun _ => 0 := funext hx0
      rw [hx0'] at hxf
      have hf0 : f = 0 := tendsto_nhds_unique hxf tendsto_const_nhds
      rw [hf0]
      convert hasSum_empty (α := L) (β := ι)
    · intro la' _ _; funext i; exact isEmptyElim i
  rw [not_isEmpty_iff] at hι
  obtain ⟨i0⟩ := hι
  have hc : 0 ≤ c := nonneg_of_orthonormalUpToConstant hO i0
  have hcauchy : ∀ i, CauchySeq (fun n => μ n i) := by
    intro i
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hxc := hxf.cauchySeq
    rw [Metric.cauchySeq_iff] at hxc
    obtain ⟨N, hN⟩ := hxc (ε / (c + 1)) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hmn : ‖x m - x n‖ < ε / (c + 1) := by rw [← dist_eq_norm]; exact hN m hm n hn
    calc ‖μ m i - μ n i‖ ≤ c * ‖x m - x n‖ := hdiff m n i
      _ ≤ c * (ε / (c + 1)) := mul_le_mul_of_nonneg_left hmn.le hc
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  choose lam hlam using fun i => cauchySeq_tendsto_of_complete (hcauchy i)
  have hlamS : ∀ i, lam i ∈ S := fun i =>
    hS.mem_of_tendsto (hlam i) (Eventually.of_forall fun n => hμS n i)
  have hE : ∀ n i, ‖lam i - μ n i‖ ≤ c * ‖f - x n‖ := by
    intro n i
    have h1 : Tendsto (fun m => ‖μ m i - μ n i‖) atTop (𝓝 ‖lam i - μ n i‖) :=
      ((hlam i).sub_const _).norm
    have h2 : Tendsto (fun m => c * ‖x m - x n‖) atTop (𝓝 (c * ‖f - x n‖)) :=
      ((hxf.sub_const _).norm).const_mul c
    exact le_of_tendsto_of_tendsto' h1 h2 (fun m => hdiff m n i)
  have hlamb : ∀ i, ‖lam i‖ ≤ c * ‖f‖ := fun i =>
    le_of_tendsto_of_tendsto' (hlam i).norm (hxf.norm.const_mul c) (fun n => hbd n i)
  have hsmall : ∀ ε > 0, ∃ n, c * ‖f - x n‖ < ε ∧ ‖f - x n‖ < ε := by
    intro ε hε
    have h1 : ∀ᶠ n in atTop, c * ‖f - x n‖ < ε := by
      have := hfx.const_mul c
      rw [mul_zero] at this
      exact this.eventually_lt_const hε
    have h2 : ∀ᶠ n in atTop, ‖f - x n‖ < ε := hfx.eventually_lt_const hε
    exact (h1.and h2).exists
  refine ⟨lam, hlamS, hlamb, ?_, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN, _⟩ := hsmall ε hε
    rw [Filter.eventually_cofinite]
    apply (s N).finite_toSet.subset
    intro i hi
    simp only [Set.mem_ofPred_eq] at hi
    by_contra hiN
    rw [Finset.mem_coe] at hiN
    apply hi
    rw [Real.dist_eq, sub_zero, abs_norm]
    have := hE N i
    simp only [hμdef, hiN, if_false, sub_zero] at this
    exact lt_of_le_of_lt this hN
  · show Tendsto (fun t => ∑ i ∈ t, lam i * e i) atTop (𝓝 f)
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN1, hN2⟩ := hsmall ε hε
    filter_upwards [Filter.eventually_ge_atTop (s N)] with t ht
    rw [dist_eq_norm]
    have hsplit : ∑ i ∈ t, lam i * e i - f =
        ∑ i ∈ t, (lam i - μ N i) * e i + (x N - f) := by
      rw [Finset.sum_congr rfl (fun i _ => sub_mul (lam i) (μ N i) (e i)), Finset.sum_sub_distrib,
        hμsum N t ht]
      ring
    rw [hsplit]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (norm_sum_mul_le_of_norm_le hO.1 t _ (mul_nonneg hc (norm_nonneg _))
        (fun i _ => hE N i)) hN1
    · rw [norm_sub_rev]; exact hN2
  · intro la' hla'S hla'
    funext i
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨N, hN1, hN2⟩ := hsmall (ε / (c + 1)) (by positivity)
    have hev : ∀ᶠ t in atTop, ‖∑ j ∈ t, la' j * e j - f‖ < ε / (c + 1) := by
      have : Tendsto (fun t => ∑ j ∈ t, la' j * e j) atTop (𝓝 f) := hla'
      have h2 := (this.sub_const f).norm
      rw [sub_self, norm_zero] at h2
      exact h2.eventually_lt_const (by positivity)
    obtain ⟨t, ht1, ht2⟩ := (hev.and (Filter.eventually_ge_atTop (insert i (s N)))).exists
    have hsN : s N ⊆ t := (Finset.subset_insert _ _).trans ht2
    have hit : i ∈ t := ht2 (Finset.mem_insert_self _ _)
    have hb1 : ‖la' i - μ N i‖ ≤ c * ‖∑ j ∈ t, la' j * e j - x N‖ := by
      have := hO.2 t (fun j => la' j - μ N j) (fun j _ => S.sub_mem (hla'S j) (hμS N j)) i hit
      rwa [Finset.sum_congr rfl (fun j _ => sub_mul (la' j) (μ N j) (e j)),
        Finset.sum_sub_distrib, hμsum N t hsN] at this
    have hb2 : ‖∑ j ∈ t, la' j * e j - x N‖ < ε / (c + 1) := by
      have : ∑ j ∈ t, la' j * e j - x N = (∑ j ∈ t, la' j * e j - f) + (f - x N) := by ring
      rw [this]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ht1 hN2)
    have hb3 : ‖lam i - μ N i‖ ≤ c * (ε / (c + 1)) :=
      (hE N i).trans (mul_le_mul_of_nonneg_left hN2.le hc)
    have hce : c * (ε / (c + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    rw [dist_eq_norm]
    have : la' i - lam i = (la' i - μ N i) - (lam i - μ N i) := by ring
    rw [this, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact hb1.trans ((mul_le_mul_of_nonneg_left hb2.le hc).trans hce)
    · rw [norm_neg]; exact hb3.trans hce

end AbsoluteGrothendieck.PadicPeriodAnalysis.OrthonormalBases
