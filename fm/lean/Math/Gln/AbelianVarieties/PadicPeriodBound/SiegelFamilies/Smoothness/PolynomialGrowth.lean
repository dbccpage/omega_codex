import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Smoothness.PolynomialFunctions

open Filter Topology Asymptotics
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.E
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem liouville_eq_zero_of_removable_singularities (Z : Finset ℂ) : ∀ ψ : ℂ → ℂ, (∀ t, t ∉ Z → DifferentiableAt ℂ ψ t) →
    (∀ c ∈ Z, ψ =O[𝓝[≠] c] fun _ => (1 : ℝ)) → Tendsto ψ (cocompact ℂ) (𝓝 0) → ∀ t, t ∉ Z → ψ t = 0 := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro ψ h1 _ h3 t _
    exact Differentiable.apply_eq_of_tendsto_cocompact (fun t => h1 t (by simp)) t h3
  | insert c Z hc ih =>
    intro ψ h1 h2 h3 t ht
    have hO : IsOpen ((Z : Set ℂ)ᶜ) := Z.finite_toSet.isClosed.isOpen_compl
    have ho : (fun z => ψ z - ψ c) =o[𝓝[≠] c] fun z => (z - c)⁻¹ := by
      have a : (fun z => ψ z - ψ c) =O[𝓝[≠] c] fun _ => (1 : ℝ) :=
        (h2 c (by simp)).sub (isBigO_const_const _ one_ne_zero _)
      refine a.trans_isLittleO ?_
      rw [isLittleO_const_left]
      right
      have b : Tendsto (fun z => z - c) (𝓝[≠] c) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun z : ℂ => z - c) (𝓝 c) (𝓝 (c - c)) := (continuous_id.sub continuous_const).tendsto c
          rw [sub_self] at this
          exact this.mono_left nhdsWithin_le_nhds
        · exact eventually_mem_nhdsWithin.mono fun z hz => sub_ne_zero.2 hz
      have e := (tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).comp b
      refine e.congr fun z => ?_
      simp
    have hd := Complex.differentiableOn_update_limUnder_of_isLittleO (f := ψ) (s := (Z : Set ℂ)ᶜ) (c := c)
      (hO.mem_nhds (by simpa using hc)) (fun z hz => (h1 z (by
        rw [Finset.mem_insert, not_or]
        exact ⟨hz.2, hz.1⟩)).differentiableWithinAt) ho
    have htc : t ≠ c := fun h => ht (by simp [h])
    have := ih _ (fun z hz => hd.differentiableAt (hO.mem_nhds hz)) (fun z hz => ?_) ?_ t (fun h => ht (by simp [h]))
    · rwa [Function.update_of_ne htc] at this
    · have hz' : z ≠ c := fun h => hc (h ▸ hz)
      refine (h2 z (by simp [hz])).congr' ?_ EventuallyEq.rfl
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz')] with y hy
      rw [Function.update_of_ne hy]
    · refine h3.congr' ?_
      filter_upwards [(isCompact_singleton (x := c)).compl_mem_cocompact] with y hy
      rw [Function.update_of_ne hy]

theorem liouville_second_form {Z : Set ℂ} (hZ : Z.Finite) {φ : ℂ → ℂ} {C : ℝ} {k : ℕ} (h1 : ∀ t, t ∉ Z → DifferentiableAt ℂ φ t)
    (h2 : ∀ t, t ∉ Z → ‖φ t‖ ≤ C * (1 + ‖t‖) ^ k) (h3 : φ =O[𝓝 0] fun t : ℂ => ‖t‖ ^ (k + 1)) (h : (1 : ℂ) ∉ Z) : φ 1 = 0 := by
  have hZ' : (insert 0 Z).Finite := hZ.insert 0
  have hb : ∀ t, t ∉ Z → ‖φ t / t ^ (k + 1)‖ ≤ C * (1 + ‖t‖) ^ k / ‖t‖ ^ (k + 1) := fun t ht => by
    rw [norm_div, norm_pow]
    exact div_le_div_of_nonneg_right (h2 t ht) (by positivity)
  have := liouville_eq_zero_of_removable_singularities hZ'.toFinset (fun t => φ t / t ^ (k + 1)) (fun t ht => ?_) (fun c _ => ?_) ?_ 1 (by simpa using h)
  · simpa using this
  · simp only [Set.Finite.mem_toFinset, Set.mem_insert_iff, not_or] at ht
    exact (h1 t ht.2).div (by fun_prop) (pow_ne_zero _ ht.1)
  · by_cases hc : c = 0
    · subst hc
      obtain ⟨B, hB⟩ := h3.bound
      refine IsBigO.of_bound B ?_
      filter_upwards [nhdsWithin_le_nhds hB, self_mem_nhdsWithin] with t a b
      have : 0 < ‖t‖ ^ (k + 1) := pow_pos (norm_pos_iff.2 b) _
      rw [norm_div, norm_pow, div_le_iff₀ this]
      simpa using a
    · have a : ContinuousAt (fun t : ℂ => C * (1 + ‖t‖) ^ k / ‖t‖ ^ (k + 1)) c :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero _ (norm_ne_zero_iff.2 hc))
      refine IsBigO.trans ?_ ((a.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ)
      refine IsBigO.of_bound' ?_
      have b : (Z \ {c})ᶜ ∈ 𝓝 c := (hZ.subset Set.diff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds b, self_mem_nhdsWithin] with t a b
      exact (hb t fun h => a ⟨h, b⟩).trans (le_abs_self _)
  · have a : Tendsto (fun t : ℂ => ‖t‖⁻¹) (cocompact ℂ) (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop
    have b := (((a.add_const 1).pow k).const_mul C).mul a
    rw [mul_zero] at b
    refine squeeze_zero_norm' ?_ b
    filter_upwards [hZ'.isCompact.compl_mem_cocompact] with t ht
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, not_or] at ht
    refine (hb t ht.2).trans (le_of_eq ?_)
    have : ‖t‖ ≠ 0 := norm_ne_zero_iff.2 ht.1
    have e : ‖t‖⁻¹ + 1 = (1 + ‖t‖) / ‖t‖ := by field_simp
    rw [e, div_pow, pow_succ]
    field_simp

theorem ext_pol [FiniteDimensional ℂ V] {d f : V → ℂ} (hd : d ∈ Pol V) {C : ℝ} {k : ℕ}
    (h1 : ∀ v, d v ≠ 0 → AnalyticAt ℂ f v) (h2 : ∀ v, d v ≠ 0 → ‖f v‖ ≤ C * (1 + ‖v‖) ^ k) :
    ∃ G ∈ Pol V, ∀ v, d v ≠ 0 → G v = f v := by
  by_cases h0 : ∀ v, d v = 0
  · exact ⟨0, zero_mem _, fun v hv => absurd (h0 v) hv⟩
  obtain ⟨v₀, h0⟩ := not_forall.1 h0
  obtain ⟨p, hp⟩ := h1 v₀ h0
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h2 v₀ h0)) (by positivity)
  have hP : p.partialSum (k + 1) ∈ Pol V := by
    have : p.partialSum (k + 1) = ∑ j ∈ Finset.range (k + 1), fun v => p j fun _ => v := by
      ext v
      simp [FormalMultilinearSeries.partialSum, Finset.sum_apply]
    rw [this]
    exact Subalgebra.sum_mem _ fun j _ => pol_diag _
  have hB : ∀ y, ‖p.partialSum (k + 1) y‖ ≤ (∑ j ∈ Finset.range (k + 1), ‖p j‖) * (1 + ‖y‖) ^ k := fun y => by
    rw [FormalMultilinearSeries.partialSum, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j hj => ((p j).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have := norm_nonneg y
    exact (pow_le_pow_left₀ this (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
  refine ⟨_, pol_comp hP (ContinuousLinearMap.id ℂ V) (-v₀), fun v hv => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, v = v₀ + y := ⟨v - v₀, by abel⟩
  have hZ : {t : ℂ | d (v₀ + t • y) = 0}.Finite :=
    pol_fin (pol_comp hd (ContinuousLinearMap.toSpanSingleton ℂ y) v₀) (t := 1) (by simpa using hv)
  have := liouville_second_form hZ (φ := fun t => f (v₀ + t • y) - p.partialSum (k + 1) (t • y)) (k := k)
    (C := (C + ∑ j ∈ Finset.range (k + 1), ‖p j‖) * (1 + ‖v₀‖ + ‖y‖) ^ k) (fun t ht => ?_) (fun t ht => ?_) ?_ (by simpa using hv)
  · simp only [one_smul] at this
    simpa using (sub_eq_zero.1 this).symm
  · refine DifferentiableAt.sub ?_ ?_
    · exact DifferentiableAt.comp (g := f) (f := fun t : ℂ => v₀ + t • y) t (h1 _ ht).differentiableAt (by fun_prop)
    · exact DifferentiableAt.comp (f := fun t : ℂ => t • y) t (analyticAt_polynomialFunction hP _).differentiableAt (by fun_prop)
  · have a := norm_nonneg v₀
    have b := norm_nonneg y
    have c := norm_nonneg t
    have e1 : ‖t • y‖ = ‖t‖ * ‖y‖ := norm_smul _ _
    have e2 := norm_add_le v₀ (t • y)
    have e3 := mul_nonneg a c
    rw [mul_assoc, ← mul_pow, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ((h2 _ ht).trans ?_) ((hB _).trans ?_))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by nlinarith) _) hC
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by nlinarith) _) (by positivity)
  · have a : Tendsto (fun t : ℂ => t • y) (𝓝 0) (𝓝 0) := by
      have : Continuous fun t : ℂ => t • y := by fun_prop
      simpa using this.tendsto 0
    refine ((hp.isBigO_sub_partialSum_pow (k + 1)).comp_tendsto a).trans (IsBigO.of_bound (‖y‖ ^ (k + 1)) ?_)
    filter_upwards with t
    simp [norm_smul, mul_pow, mul_comm]

end MumfordTateTateForms.LG.LevelRing.E
