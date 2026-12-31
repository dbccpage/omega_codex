import Gln.ForMathlib.NumberTheory.Nagell.Principal

open NumberField Module Finset Filter Topology
open scoped nonZeroDivisors

namespace Science.Nagell

open Science.HeckeCharacters (idealsUpTo)

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
private theorem sum_mul_principal (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) (W : ℝ → ℝ) (x : ℝ) :
    ∑ I ∈ (idealsUpTo K x).filter (fun I => (I * J).IsPrincipal), W (Ideal.absNorm I / x) =
      ∑ I ∈ (idealsUpTo K (x * Ideal.absNorm J)).filter (fun I => I.IsPrincipal ∧ J ∣ I),
        W (Ideal.absNorm I / (x * Ideal.absNorm J)) := by
  have hN : (0 : ℝ) < Ideal.absNorm J := by
    exact_mod_cast Nat.pos_of_ne_zero fun h => hJ (Ideal.absNorm_eq_zero_iff.1 h)
  refine sum_bij (fun I _ => I * J) ?_ ?_ ?_ ?_
  · intro I hI
    obtain ⟨h1, h2⟩ := mem_filter.1 hI
    obtain ⟨h3, h4⟩ := mem_idealsUpTo_iff.1 h1
    refine mem_filter.2 ⟨mem_idealsUpTo_iff.2 ⟨mul_ne_zero h3 hJ, ?_⟩, h2, dvd_mul_left _ _⟩
    rw [map_mul, Nat.cast_mul]
    gcongr
  · intro I _ I' _ h
    exact mul_right_cancel₀ hJ h
  · intro I hI
    obtain ⟨h1, h2, I', rfl⟩ := mem_filter.1 hI
    obtain ⟨h3, h4⟩ := mem_idealsUpTo_iff.1 h1
    refine ⟨I', mem_filter.2 ⟨mem_idealsUpTo_iff.2 ⟨right_ne_zero_of_mul h3, ?_⟩, by rwa [mul_comm]⟩, mul_comm _ _⟩
    rw [map_mul, Nat.cast_mul, mul_comm] at h4
    exact le_of_mul_le_mul_right h4 hN
  · intro I _
    rw [map_mul, Nat.cast_mul, mul_div_mul_right _ _ hN.ne']

private theorem sum_weight (K : Type*) [Field K] [NumberField K]
    (W : ℝ → ℝ) (hW : ContDiff ℝ 1 W) (h0 : ∀ u, u ≤ 1 / 2 ∨ 1 ≤ u → W u = 0) :
    ∃ c C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |∑ I ∈ idealsUpTo K x, W (Ideal.absNorm I / x) - c * x| ≤ C * x ^ (1 - (finrank ℚ K : ℝ)⁻¹) := by
  classical
  choose J hJ using fun C : ClassGroup (𝓞 K) => ClassGroup.mk0_surjective C⁻¹
  have hJ0 : ∀ C, (J C : Ideal (𝓞 K)) ≠ ⊥ := fun C => nonZeroDivisors.coe_ne_zero (J C)
  choose c C hc using fun C : ClassGroup (𝓞 K) => sum_principal K (J C) (hJ0 C) W hW h0
  refine ⟨∑ A, c A * Ideal.absNorm (J A : Ideal (𝓞 K)),
    ∑ A, C A * (Ideal.absNorm (J A : Ideal (𝓞 K)) : ℝ) ^ (1 - (finrank ℚ K : ℝ)⁻¹), fun x hx => ?_⟩
  let g : Ideal (𝓞 K) → ClassGroup (𝓞 K) := fun I =>
    if h : I ≠ ⊥ then ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero h⟩ else 1
  rw [← sum_fiberwise (g := g), sum_mul, sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun A _ => ?_)
  have e : (idealsUpTo K x).filter (fun I => g I = A) =
      (idealsUpTo K x).filter (fun I : Ideal (𝓞 K) => (I * (J A : Ideal (𝓞 K))).IsPrincipal) := by
    refine filter_congr fun I hI => ?_
    have h1 := (mem_idealsUpTo_iff.1 hI).1
    simp only [g, dite_eq_left h1]
    rw [← ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero h1 (hJ0 A)))]
    have : (⟨I * J A, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero h1 (hJ0 A))⟩ : (Ideal (𝓞 K))⁰) =
        ⟨I, mem_nonZeroDivisors_of_ne_zero h1⟩ * J A := rfl
    rw [this, map_mul, hJ, mul_inv_eq_one]
  have hN : (1 : ℝ) ≤ Ideal.absNorm (J A : Ideal (𝓞 K)) := by
    exact_mod_cast Nat.pos_of_ne_zero fun h => hJ0 A (Ideal.absNorm_eq_zero_iff.1 h)
  rw [e, sum_mul_principal _ (hJ0 A)]
  have := hc A (x * Ideal.absNorm (J A : Ideal (𝓞 K))) (by nlinarith)
  rw [Real.mul_rpow (by linarith) (by linarith)] at this
  rw [mul_assoc (c A), mul_comm _ x, mul_assoc (C A), mul_comm _ (x ^ _)]
  exact this

private theorem exists_tendsto_card_idealsUpTo (K : Type*) [Field K] [NumberField K] : ∃ r : ℝ, 0 < r ∧
    Tendsto (fun s : ℝ => ((idealsUpTo K s).card : ℝ) / s) atTop (𝓝 r) := by
  refine ⟨_, ?_, (Ideal.tendsto_norm_le_div_atTop₀ K).congr fun s => ?_⟩
  · have h1 := Units.regulator_pos K
    have h2 := classNumber_pos K
    have h3 := Units.torsionOrder_pos K
    have h4 : (0 : ℝ) < |(discr K : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero K)
    have h5 := Real.pi_pos
    positivity
  · congr 2
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr ⟨fun I => ⟨I.1, mem_idealsUpTo_iff.2 ⟨nonZeroDivisors.coe_ne_zero I.1, I.2⟩⟩,
      fun I => ⟨⟨I.1, mem_nonZeroDivisors_of_ne_zero (mem_idealsUpTo_iff.1 I.2).1⟩, (mem_idealsUpTo_iff.1 I.2).2⟩,
      fun _ => rfl, fun _ => rfl⟩

theorem exists_smooth_count (K : Type*) [Field K] [NumberField K] : ∃ (W : ℝ → ℝ) (c C : ℝ), 0 < c ∧
    (∀ u, 0 ≤ W u) ∧ (∀ u, u ≤ 1 / 2 ∨ 1 ≤ u → W u = 0) ∧ ∀ x : ℝ, 1 ≤ x →
      |∑ I ∈ idealsUpTo K x, W (Ideal.absNorm I / x) - c * x| ≤ C * x ^ (1 - (finrank ℚ K : ℝ)⁻¹) := by
  classical
  let W : ℝ → ℝ := fun u => Real.smoothTransition (8 * u - 4) * Real.smoothTransition (8 - 8 * u)
  have hW : ContDiff ℝ 1 W :=
    (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  have h0 : ∀ u, u ≤ 1 / 2 ∨ 1 ≤ u → W u = 0 := by
    rintro u (h | h)
    · simp only [W, Real.smoothTransition.zero_of_nonpos (show 8 * u - 4 ≤ 0 by linarith), zero_mul]
    · simp only [W, Real.smoothTransition.zero_of_nonpos (show 8 - 8 * u ≤ 0 by linarith), mul_zero]
  have hpos : ∀ u, 0 ≤ W u := fun u =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have h1 : ∀ u, 5 / 8 ≤ u → u ≤ 7 / 8 → W u = 1 := fun u hu hu' => by
    simp only [W, Real.smoothTransition.one_of_one_le (show 1 ≤ 8 * u - 4 by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 8 - 8 * u by linarith), mul_one]
  obtain ⟨c, C, hc⟩ := sum_weight K W hW h0
  refine ⟨W, c, C, ?_, hpos, h0, hc⟩
  obtain ⟨r, hr, ht⟩ := exists_tendsto_card_idealsUpTo K
  have hs : ∀ a : ℝ, 0 < a → Tendsto (fun x : ℝ => ((idealsUpTo K (a * x)).card : ℝ) / x) atTop (𝓝 (a * r)) := by
    intro a ha
    refine ((ht.comp (tendsto_id.const_mul_atTop ha)).const_mul a).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Function.comp, id]
    field_simp
  have hn : (0 : ℝ) < (finrank ℚ K : ℝ)⁻¹ := by
    have : 0 < finrank ℚ K := finrank_pos
    positivity
  have hu : Tendsto (fun x : ℝ => c + C * x ^ (-(finrank ℚ K : ℝ)⁻¹)) atTop (𝓝 (c + C * 0)) :=
    ((tendsto_rpow_neg_atTop hn).const_mul C).const_add c
  have key := le_of_tendsto_of_tendsto ((hs (7 / 8) (by norm_num)).sub (hs (5 / 8) (by norm_num))) hu ?_
  · linarith
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hx0 : 0 < x := by linarith
  have hsub : idealsUpTo K (5 / 8 * x) ⊆ idealsUpTo K (7 / 8 * x) := fun I hI =>
    mem_idealsUpTo_iff.2 ⟨(mem_idealsUpTo_iff.1 hI).1, (mem_idealsUpTo_iff.1 hI).2.trans (by linarith)⟩
  have h2 : ((idealsUpTo K (7 / 8 * x)).card : ℝ) - (idealsUpTo K (5 / 8 * x)).card ≤
      ∑ I ∈ idealsUpTo K x, W (Ideal.absNorm I / x) := by
    rw [← Nat.cast_sub (card_le_card hsub), ← card_sdiff_of_subset hsub, card_eq_sum_ones, Nat.cast_sum]
    refine le_trans (le_of_eq (sum_congr rfl fun I hI => ?_))
      (sum_le_sum_of_subset_of_nonneg (fun I hI => ?_) fun _ _ _ => hpos _)
    · obtain ⟨h3, h4⟩ := mem_sdiff.1 hI
      obtain ⟨h5, h6⟩ := mem_idealsUpTo_iff.1 h3
      have h7 : 5 / 8 * x < Ideal.absNorm I := not_le.1 fun h => h4 (mem_idealsUpTo_iff.2 ⟨h5, h⟩)
      rw [h1 _ ((le_div_iff₀ hx0).2 h7.le) ((div_le_iff₀ hx0).2 h6), Nat.cast_one]
    · obtain ⟨h5, h6⟩ := mem_idealsUpTo_iff.1 (mem_sdiff.1 hI).1
      exact mem_idealsUpTo_iff.2 ⟨h5, h6.trans (by linarith)⟩
  have h3 := (abs_le.1 (hc x hx)).2
  rw [sub_eq_add_neg 1, Real.rpow_add hx0, Real.rpow_one] at h3
  rw [← sub_div, div_le_iff₀ hx0]
  linarith

end Science.Nagell
