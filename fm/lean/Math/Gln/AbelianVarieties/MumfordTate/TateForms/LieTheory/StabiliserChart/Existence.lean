import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.ChartSurjective
import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.StabiliserChart.RationalCurve
import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.StabiliserChart.RationalProducts

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

open Polynomial in
theorem exists_chart (W : Submodule ℚ (Ten ℚ J (g + g))) : ∃ (d C : ℕ) (R₀ : ℝ)
    (γ : (Fin d → ℂ) → Mat ℂ (g + g)), 0 < R₀ ∧
    (∀ z, ‖z‖ ≤ R₀ → γ z ∈ stabG (bc ℂ W) ∧ nm (γ z - 1) ≤ C * ‖z‖ ∧
      ∀ i j, DifferentiableAt ℂ (fun z => γ z i j) z) ∧
    (∀ (m : ℕ) (l : Fin d → ℕ), 2 ≤ m → ‖fun i => (l i : ℂ) / m‖ ≤ R₀ → ∃ (β : Mat ℚ (g + g)) (e : ℕ),
      β ∈ stabG W ∧ Den e β ∧ e ≤ m ^ C ∧ cx (qr β) = γ fun i => (l i : ℂ) / m) ∧
    ∀ R > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ M ∈ stabG (bc ℂ W), nm (M - 1) ≤ ρ →
      ∃ z, ‖z‖ ≤ R ∧ γ z = M := by
  obtain ⟨d, b, hbW, -, -, hli, hsp⟩ := exists_rational_basis_stabilizerLie W
  choose P q c hc hC using fun a => exists_curve (b a)
  choose δ hδ hδ1 K hK0 hK using fun a => exists_nm_rationalCurvePoint_sub_one_le (hC a)
  choose Cf hCf using fun a => exists_den_rationalCurve_eval_le_pow (P a) (q a)
  obtain ⟨δm, hδm, hδle⟩ : ∃ δm > (0 : ℝ), ∀ a, δm ≤ δ a := by
    rcases isEmpty_or_nonempty (Fin d) with h | h
    · exact ⟨1, one_pos, fun a => (IsEmpty.false a).elim⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty δ,
        (Finset.lt_inf'_iff _).2 fun a _ => hδ a, fun a => Finset.inf'_le _ (Finset.mem_univ a)⟩
  set Kt : ℝ := ∑ a, K a with hKt
  have hKt0 : 0 ≤ Kt := Finset.sum_nonneg fun a _ => hK0 a
  have hKa : ∀ a, K a ≤ Kt := fun a =>
    Finset.single_le_sum (f := K) (fun a _ => hK0 a) (Finset.mem_univ a)
  set R₀ : ℝ := min δm (1 / (Kt + 1)) with hR₀
  have hR₀0 : 0 < R₀ := lt_min hδm (by positivity)
  let γ : (Fin d → ℂ) → Mat ℂ (g + g) := fun z =>
    ((List.finRange d).map fun a => rationalCurvePoint (P a) (q a) (z a)).prod
  have hfac : ∀ z : Fin d → ℂ, ‖z‖ ≤ R₀ → ∀ a,
      ((1 / 2 ≤ ‖aeval (z a) (q a)‖ ∧ ‖aeval (z a) (q a)‖ ≤ 3 / 2) ∧
        nm (rationalCurvePoint (P a) (q a) (z a) - 1) ≤ K a * ‖z a‖) := fun z hz a =>
    hK a (z a) ((norm_le_pi_norm z a).trans (hz.trans ((min_le_left _ _).trans (hδle a))))
  have hne : ∀ z : Fin d → ℂ, ‖z‖ ≤ R₀ → ∀ a, aeval (z a) (q a) ≠ 0 := fun z hz a h0 => by
    have := (hfac z hz a).1.1
    rw [h0, norm_zero] at this
    norm_num at this
  have hmem : ∀ z : Fin d → ℂ, ‖z‖ ≤ R₀ → γ z ∈ stabG (bc ℂ W) := fun z hz => by
    refine list_prod_mem_tensorStabiliser _ fun A hA => ?_
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hA
    exact rationalCurvePoint_mem_stabG (hC a) (hbW a) (hne z hz a)
  set C1 : ℕ := ⌈Kt * (nm (1 : Mat ℂ (g + g)) + 1) * 3 ^ d⌉₊ with hC1def
  have hlip : ∀ z : Fin d → ℂ, ‖z‖ ≤ R₀ → nm (γ z - 1) ≤ C1 * ‖z‖ := fun z hz => by
    have hr1 : Kt * ‖z‖ ≤ 1 := by
      have h1 : ‖z‖ ≤ 1 / (Kt + 1) := hz.trans (min_le_right _ _)
      have h2 : Kt * ‖z‖ ≤ Kt * (1 / (Kt + 1)) := mul_le_mul_of_nonneg_left h1 hKt0
      have h3 : Kt * (1 / (Kt + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by linarith)]
        linarith
      linarith
    have h := matrixNorm_list_prod_sub_one_le ((List.finRange d).map fun a => rationalCurvePoint (P a) (q a) (z a))
      (mul_nonneg hKt0 (norm_nonneg z)) hr1 (fun A hA => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hA
        exact (hfac z hz a).2.trans (mul_le_mul (hKa a) (norm_le_pi_norm z a) (norm_nonneg _) hKt0))
    rw [List.length_map, List.length_finRange] at h
    have hC1 : Kt * (nm (1 : Mat ℂ (g + g)) + 1) * 3 ^ d ≤ C1 := Nat.le_ceil _
    calc nm (γ z - 1) ≤ Kt * ‖z‖ * ((nm (1 : Mat ℂ (g + g)) + 1) * 3 ^ d) := h
      _ = Kt * (nm (1 : Mat ℂ (g + g)) + 1) * 3 ^ d * ‖z‖ := by ring
      _ ≤ C1 * ‖z‖ := mul_le_mul_of_nonneg_right hC1 (norm_nonneg z)
  have hdiff : ∀ z : Fin d → ℂ, ‖z‖ ≤ R₀ → ∀ i j, DifferentiableAt ℂ (fun z => γ z i j) z :=
    fun z hz i j => differentiableAt_list_prod_matrix_apply (fun a (z : Fin d → ℂ) => rationalCurvePoint (P a) (q a) (z a)) (x := z)
      (List.finRange d) (fun a _ i j => by
        have h1 := differentiableAt_rationalCurvePoint_apply (P a) (q a) (hne z hz a) i j
        exact h1.comp z (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) a).differentiableAt)
      i j
  set C2 : ℕ := ∑ a, Cf a with hC2def
  have hrat : ∀ (m : ℕ) (l : Fin d → ℕ), 2 ≤ m → ‖fun i => (l i : ℂ) / m‖ ≤ R₀ →
      ∃ (β : Mat ℚ (g + g)) (e : ℕ), β ∈ stabG W ∧ Den e β ∧ e ≤ m ^ C2 ∧
        cx (qr β) = γ fun i => (l i : ℂ) / m := fun m l hm hz => by
    set z : Fin d → ℂ := fun i => (l i : ℂ) / m with hzdef
    have hza : ∀ a, z a = (((l a : ℚ) / m : ℚ) : ℂ) := fun a => by simp [z]
    have hq : ∀ a, aeval (z a) (q a) = (((q a).eval ((l a : ℚ) / m) : ℚ) : ℂ) := fun a => by
      rw [hza, aeval_ratCast_eq_cast_eval]
    have hq0 : ∀ a, (q a).eval ((l a : ℚ) / m) ≠ 0 := fun a h0 =>
      hne z hz a (by rw [hq, h0, Rat.cast_zero])
    have hq1 : ∀ a, |(((q a).eval ((l a : ℚ) / m) : ℚ) : ℝ)| ≤ 3 / 2 := fun a => by
      have := (hfac z hz a).1.2
      rwa [hq, Complex.norm_ratCast] at this
    choose e he heb using fun a => hCf a (l a) m hm (hq0 a) (hq1 a)
    let T : Fin d → Mat ℚ (g + g) := fun a =>
      ((q a).eval ((l a : ℚ) / m))⁻¹ • (P a).map (eval ((l a : ℚ) / m))
    have hcx : cx (qr ((List.finRange d).map T).prod) = γ z := by
      rw [complexify_ratCast_list_prod, List.map_map]
      show _ = ((List.finRange d).map fun a => rationalCurvePoint (P a) (q a) (z a)).prod
      refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
      simp only [Function.comp_apply, T]
      rw [complexify_ratCast_eq_rationalCurvePoint, hza]
    refine ⟨((List.finRange d).map T).prod, ((List.finRange d).map e).prod, ?_,
      den_list_prod T e _ fun a _ => he a, ?_, hcx⟩
    · have h1 : cx (qr ((List.finRange d).map T).prod)
          = (((List.finRange d).map T).prod).map (algebraMap ℚ ℂ) := by
        ext i j
        simp [cx, qr, eq_ratCast]
      have := hmem z hz
      rw [← hcx, h1] at this
      exact map_mem_stabilizerGroup_baseChange_iff.1 this
    · rw [← Fin.prod_univ_def]
      calc ∏ a, e a ≤ ∏ a, m ^ Cf a :=
            Finset.prod_le_prod fun a _ => heb a
        _ = m ^ C2 := by rw [Finset.prod_pow_eq_pow_sum]
  let bb : Fin d → Mat ℂ (g + g) := fun a => ((c a : ℚ) : ℂ) • cx (qr (b a))
  have hc' : ∀ a, ((c a : ℚ) : ℂ) ≠ 0 := fun a => by exact_mod_cast hc a
  have hbli : LinearIndependent ℂ bb := by
    have := hli.units_smul (fun a => Units.mk0 ((c a : ℚ) : ℂ) (hc' a))
    convert this using 1
    funext a
    simp [bb, Units.smul_def]
  have hbsp : (Submodule.span ℂ (Set.range bb) : Set (Mat ℂ (g + g))) = stabL (bc ℂ W) := by
    rw [← hsp]
    congr 1
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨a, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨a, rfl⟩
      have : cx (qr (b a)) = (((c a : ℚ) : ℂ))⁻¹ • bb a := by
        simp only [bb, smul_smul, inv_mul_cancel₀ (hc' a), one_smul]
      show cx (qr (b a)) ∈ _
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have h0 : γ 0 = 1 := list_prod_matrix_eq_one (fun a (z : Fin d → ℂ) => rationalCurvePoint (P a) (q a) (z a)) _
    fun a _ => rationalCurvePoint_zero (hC a)
  have hγ : ∀ᶠ z in nhds (0 : Fin d → ℂ), γ z ∈ stabG (bc ℂ W) := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : Fin d → ℂ) hR₀0] with z hz
    exact hmem z (by simpa using hz)
  have hd : ∀ i j, HasStrictFDerivAt (fun z => γ z i j)
      (∑ a, bb a i j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) a) 0 := by
    intro i j
    have h := hasStrictFDerivAt_list_prod_matrix_apply (fun a (z : Fin d → ℂ) => rationalCurvePoint (P a) (q a) (z a))
      (fun a i j => ((c a * b a i j : ℚ) : ℂ) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) a)
      (x := 0) (List.finRange d) (fun a _ => rationalCurvePoint_zero (hC a))
      (fun a _ i j => by
        have h1 := hasStrictDerivAt_rationalCurvePoint_apply (hC a) i j
        exact h1.comp_hasStrictFDerivAt (0 : Fin d → ℂ)
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) a).hasStrictFDerivAt) i j
    refine h.congr_fderiv ?_
    rw [← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [bb, cx, qr, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    push_cast
    rfl
  refine ⟨d, C1 + C2, R₀, γ, hR₀0, fun z hz => ⟨hmem z hz, ?_, hdiff z hz⟩, fun m l hm hz => ?_,
    fun R hR => chart_onto hbli hbsp h0 hγ hd hR⟩
  · refine (hlip z hz).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg z))
    exact_mod_cast Nat.le_add_right C1 C2
  · obtain ⟨β, e, h1, h2, h3, h4⟩ := hrat m l hm hz
    exact ⟨β, e, h1, h2, h3.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left C2 C1)), h4⟩

end MumfordTateTateForms
