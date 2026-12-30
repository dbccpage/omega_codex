import Mathlib.Analysis.Complex.RemovableSingularity
import Gln.ForMathlib.NumberTheory.HeckeL.ClassSum
import Gln.ForMathlib.NumberTheory.HeckeL.Continuation
import Gln.ForMathlib.NumberTheory.HeckeL.Series

open scoped NumberField Topology
open Complex Filter

namespace Science.HeckeL

open Science.HeckeCharacters

variable {K : Type*} [Field K] [NumberField K] {q : Ideal (𝓞 K)} {χ : Ideal (𝓞 K) →*₀ ℂ}

theorem heckeE_eqOn {E : ℂ → ℂ} (h1 : DifferentiableOn ℂ E {s | 0 < s.re})
    (h2 : ∀ s : ℂ, 1 < s.re → E s = (s - 1) * LSeries (idealCoeff χ) s) :
    Set.EqOn (heckeE χ) E {s | 0 < s.re} := by
  have h := Classical.epsilon_spec (p := fun E : ℂ → ℂ => DifferentiableOn ℂ E {s | 0 < s.re} ∧
    ∀ s : ℂ, 1 < s.re → E s = (s - 1) * LSeries (idealCoeff χ) s) ⟨E, h1, h2⟩
  have ho (a : ℝ) : IsOpen {s : ℂ | a < s.re} := isOpen_lt continuous_const continuous_re
  refine (h.1.analyticOnNhd (ho 0)).eqOn_of_preconnected_of_eventuallyEq (h1.analyticOnNhd (ho 0))
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by simp) ?_
  filter_upwards [(ho 1).mem_nhds (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by simp)] with s hs
  exact (h.2 s hs).trans (h2 s hs).symm

open scoped Classical in
private theorem exists_heckeE (hq : q ≠ ⊥) : ∃ (S : Finset (Ideal (𝓞 K))) (κ : ℝ) (A : ℕ), 0 < κ ∧
    (∀ b ∈ S, b ≠ ⊥ ∧ IsCoprime b q) ∧
    (∀ a, a ≠ ⊥ → IsCoprime a q → ∃! b, b ∈ S ∧ RayEquiv q a b) ∧
    ∀ χ, IsRayClassCharacter q χ → ∃ E : ℂ → ℂ, DifferentiableOn ℂ E {s | 0 < s.re} ∧
      (∀ s : ℂ, 1 < s.re → E s = (s - 1) * LSeries (idealCoeff χ) s) ∧
      E 1 = κ * ∑ b ∈ S, χ b ∧
      ∀ θ : ℝ, 0 < θ → ∃ B : ℝ, 1 ≤ B ∧ ∀ s : ℂ, θ ≤ s.re → ‖E s‖ ≤ B * (‖s‖ + 2) ^ A := by
  obtain ⟨S, hS1, hS2⟩ := exists_rayClass_reps hq
  obtain ⟨W, ε, A, hε, hW, hW0, h0, hM⟩ := exists_weight (Module.finrank ℚ K + 1)
  have hM1 : mellin (fun y => (W y : ℂ)) 1 = (∫ y in Set.Ioi (0 : ℝ), W y : ℝ) := by
    simp [mellin, integral_complex_ofReal]
  have hM2 : 0 < ∫ y in Set.Ioi (0 : ℝ), W y := by
    refine lt_of_le_of_ne (MeasureTheory.integral_nonneg hW0) fun h => ?_
    obtain ⟨c, hc, H⟩ := hM 1 one_pos
    have := H 1 le_rfl
    rw [hM1, ← h, ofReal_zero, norm_zero, zero_mul] at this
    linarith
  obtain ⟨κ, hκ, hT⟩ := exists_class_sum hq hW hW0 hε h0 (by
    by_contra H
    push Not at H
    simp [H] at hM2)
  choose! C hC using hT
  refine ⟨S, _, A + 1, div_pos hκ hM2, hS1, hS2, fun χ h => ?_⟩
  have := countable_ideal K
  obtain ⟨E, e1, e2, e3, e4⟩ := exists_continuation (a := χ)
    (N := fun a => (Ideal.absNorm a : ℝ)) (κ := κ * ∑ b ∈ S, χ b) (C := ∑ b ∈ S, C b)
    (fun a ha => by
      have : a ≠ ⊥ := by rintro rfl; exact ha (map_zero χ)
      exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 this))
    (fun σ hσ => summable_norm_mul_rpow (norm_le_one h) hσ) hW.continuous hε h0 hM
    (fun y hy0 hy1 => by
      choose! T hT1 hT2 using fun b (hb : b ∈ S) => hC b (hS1 b hb).1 (hS1 b hb).2 y hy0 hy1
      have H := hasSum_sum fun b (hb : b ∈ S) => (hasSum_ofReal.2 (hT1 b hb)).mul_left (χ b)
      have e (a : Ideal (𝓞 K)) : χ a * W (Ideal.absNorm a * y) =
          ∑ b ∈ S, χ b * ((if RayEquiv q a b then W (Ideal.absNorm a * y) else 0 : ℝ) : ℂ) := by
        by_cases ha : a ≠ ⊥ ∧ IsCoprime a q
        · obtain ⟨b, ⟨hb, hab⟩, hu⟩ := hS2 a ha.1 ha.2
          rw [Finset.sum_eq_single_of_mem b hb fun b' hb' hne => by
            simp [show ¬ RayEquiv q a b' from fun h => hne (hu b' ⟨hb', h⟩)], ite_eq_left hab,
            hab.map_eq h]
        · rw [Finset.sum_eq_zero fun b hb => by
            simp [show ¬ RayEquiv q a b from
              fun h => ha (h.ne_bot_and_isCoprime (hS1 b hb).1 (hS1 b hb).2)]]
          by_cases ha0 : a = ⊥
          · rw [ha0, ← Ideal.zero_eq_bot, map_zero, zero_mul]
          · rw [h.eq_zero a fun h => ha ⟨ha0, h⟩, zero_mul]
      rw [tsum_congr e, H.tsum_eq, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
      rw [show χ b * T b - κ * χ b / y = χ b * (T b - κ / y : ℝ) by push_cast; ring, norm_mul,
        norm_real]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one h b)).trans (hT2 b hb))
  refine ⟨E, e1, fun s hs => ?_, ?_, e4⟩
  · rw [e2 s hs, (hasSum_lSeries_idealCoeff (by rintro rfl; norm_num at hs)
      (summable_mul_cpow (norm_le_one h) hs)).LSeries_eq]
    simp
  · have : ((∫ y in Set.Ioi (0 : ℝ), W y : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hM2.ne'
    rw [hM1] at e3
    rw [ofReal_div, div_mul_eq_mul_div, ← e3, mul_div_cancel_right₀ _ this]

theorem differentiableOn_heckeE (hq : q ≠ ⊥) (h : IsRayClassCharacter q χ) :
    DifferentiableOn ℂ (heckeE χ) {s | 0 < s.re} := by
  obtain ⟨S, κ, A, -, -, -, H⟩ := exists_heckeE hq
  obtain ⟨E, e1, e2, -, -⟩ := H χ h
  exact e1.congr (heckeE_eqOn e1 e2)

theorem heckeE_eq {s : ℂ} (hs : s ≠ 1) : heckeE χ s = (s - 1) * heckeL χ s := by
  have := sub_ne_zero.2 hs
  rw [heckeL, dslope_of_ne _ hs, slope_def_field]
  field_simp
  ring

theorem heckeL_eq_lSeries (hq : q ≠ ⊥) (h : IsRayClassCharacter q χ) {s : ℂ} (hs : 1 < s.re) :
    heckeL χ s = LSeries (idealCoeff χ) s := by
  obtain ⟨S, κ, A, -, -, -, H⟩ := exists_heckeE hq
  obtain ⟨E, e1, e2, -, -⟩ := H χ h
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  refine mul_left_cancel₀ (sub_ne_zero.2 hs1) ?_
  rw [← heckeE_eq hs1, heckeE_eqOn e1 e2 (one_pos.trans hs), e2 s hs]

theorem hasSum_heckeL (hq : q ≠ ⊥) (h : IsRayClassCharacter q χ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun a : Ideal (𝓞 K) => χ a * (Ideal.absNorm a : ℂ) ^ (-s)) (heckeL χ s) := by
  have := summable_mul_cpow (norm_le_one h) hs
  rw [heckeL_eq_lSeries hq h hs,
    (hasSum_lSeries_idealCoeff (by rintro rfl; norm_num at hs) this).LSeries_eq]
  exact this.hasSum

private theorem differentiableOn_dslope_heckeE (hq : q ≠ ⊥) (h : IsRayClassCharacter q χ) :
    DifferentiableOn ℂ (dslope (heckeE χ) 1) {s | 0 < s.re} :=
  (differentiableOn_dslope ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp))).2
    (differentiableOn_heckeE hq h)

theorem differentiableOn_heckeL_compl (hq : q ≠ ⊥) (h : IsRayClassCharacter q χ) :
    DifferentiableOn ℂ (heckeL χ) {s | 0 < s.re ∧ s ≠ 1} :=
  ((differentiableOn_dslope_heckeE hq h).mono fun _ hs => hs.1).add
    ((differentiableOn_const _).div (by fun_prop) fun _ hs => sub_ne_zero.2 hs.2)

theorem heckeE_one_eq_zero (hq : q ≠ ⊥) (h : IsRayClassCharacter q χ) (hχ : χ ≠ principal q) :
    heckeE χ 1 = 0 := by
  obtain ⟨S, κ, A, -, h1, h2, H⟩ := exists_heckeE hq
  obtain ⟨E, e1, e2, e3, -⟩ := H χ h
  rw [heckeE_eqOn e1 e2 (by simp), e3, sum_reps_eq_zero h hχ h1 h2, mul_zero]

theorem heckeE_eq_of_ne_principal (hq : q ≠ ⊥) (h : IsRayClassCharacter q χ)
    (hχ : χ ≠ principal q) (s : ℂ) : heckeE χ s = (s - 1) * heckeL χ s := by
  rcases eq_or_ne s 1 with rfl | hs
  · rw [heckeE_one_eq_zero hq h hχ, sub_self, zero_mul]
  · exact heckeE_eq hs

theorem differentiableOn_heckeL (hq : q ≠ ⊥) (h : IsRayClassCharacter q χ)
    (hχ : χ ≠ principal q) : DifferentiableOn ℂ (heckeL χ) {s | 0 < s.re} :=
  (differentiableOn_dslope_heckeE hq h).congr fun s _ => by
    rw [heckeL, heckeE_one_eq_zero hq h hχ, zero_div, add_zero]

theorem heckeE_principal_one (hq : q ≠ ⊥) : ∃ κ : ℝ, 0 < κ ∧ heckeE (principal q) 1 = κ := by
  obtain ⟨S, κ, A, hκ, h1, h2, H⟩ := exists_heckeE hq
  obtain ⟨E, e1, e2, e3, -⟩ := H _ (isRayClassCharacter_principal q)
  obtain ⟨b, ⟨hb, -⟩, -⟩ := h2 1 one_ne_zero isCoprime_one_left
  refine ⟨κ * S.card, mul_pos hκ (by exact_mod_cast Finset.card_pos.2 ⟨b, hb⟩), ?_⟩
  rw [heckeE_eqOn e1 e2 (by simp), e3,
    Finset.sum_congr rfl fun b hb => principal_apply (h1 b hb).1 (h1 b hb).2]
  simp

theorem norm_heckeE_le (hq : q ≠ ⊥) (h : IsRayClassCharacter q χ) :
    ∃ A : ℕ, ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℂ, θ ≤ s.re →
      ‖heckeE χ s‖ ≤ C * (‖s‖ + 2) ^ A := by
  obtain ⟨S, κ, A, -, -, -, H⟩ := exists_heckeE hq
  obtain ⟨E, e1, e2, -, e4⟩ := H χ h
  refine ⟨A, fun θ hθ => (e4 θ hθ).imp fun C hC => ⟨hC.1, fun s hs => ?_⟩⟩
  rw [heckeE_eqOn e1 e2 (hθ.trans_le hs)]
  exact hC.2 s hs

theorem norm_heckeL_le (hq : q ≠ ⊥) (h : IsRayClassCharacter q χ) (hχ : χ ≠ principal q) :
    ∃ A : ℕ, ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℂ, θ ≤ s.re →
      ‖heckeL χ s‖ ≤ C * (‖s‖ + 2) ^ A := by
  obtain ⟨A, hA⟩ := norm_heckeE_le hq h
  obtain ⟨B, hB⟩ := (isCompact_closedBall (1 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    ((differentiableOn_heckeL hq h hχ).continuousOn.mono fun s hs => by
      have h1 := (abs_re_le_norm (s - 1)).trans (mem_closedBall_iff_norm.1 hs)
      rw [sub_re, one_re] at h1
      change 0 < s.re
      linarith [(abs_le.1 h1).1])
  refine ⟨A, fun θ hθ => ?_⟩
  obtain ⟨C, hC, H⟩ := hA θ hθ
  refine ⟨2 * C + |B|, by linarith [abs_nonneg B], fun s hs => ?_⟩
  have h1 : (1 : ℝ) ≤ (‖s‖ + 2) ^ A := one_le_pow₀ (by linarith [norm_nonneg s])
  have h3 := abs_nonneg B
  by_cases hs1 : s ∈ Metric.closedBall (1 : ℂ) (1 / 2)
  · nlinarith [hB s hs1, le_abs_self B]
  · have h2 := H s hs
    rw [heckeE_eq_of_ne_principal hq h hχ, norm_mul] at h2
    rw [mem_closedBall_iff_norm, not_le] at hs1
    nlinarith [norm_nonneg (heckeL χ s)]

end Science.HeckeL
