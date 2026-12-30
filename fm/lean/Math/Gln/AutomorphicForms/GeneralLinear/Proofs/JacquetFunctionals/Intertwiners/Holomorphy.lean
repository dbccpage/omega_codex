import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Intertwining.AnnulusIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.TranslationBounds

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.SimpleRootFunctionalHolomorphy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma getD_ofFn {m : ℕ} (f : Fin m → CharacterEntry) (i : ℕ) (h : i < m) : (List.ofFn f).getD i 0 = f ⟨i, h⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]

lemma near_shiftList_smul_of_norm_mul_le (L : List CharacterEntry) (v : Fin n → ℂ) (s : ℂ) (R : ℝ) (h : ‖s‖ * ‖v‖ ≤ R) : IsNearExponentList n L R (auxiliaryItem₄ L (s • v)) := by
  intro i hi
  unfold auxiliaryItem₄
  rw [getD_ofFn _ _ hi]
  refine ⟨rfl, ?_⟩
  show ‖(L.getD i 0).2 + (s • v) ⟨i, hi⟩ - (L.getD i 0).2‖ ≤ R
  rw [add_sub_cancel_left, Pi.smul_apply, norm_smul]
  exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm v _) (norm_nonneg _)).trans h

theorem PBu (h2 : St_k2) (h : ℂ → GL (Fin n) 𝕜 → ℂ) (hHS : HS h) (K : ℕ) (s₀ : ℂ) : ∃ B : ℝ, ∀ s ∈ Metric.closedBall s₀ 1, PBk K (h s) B := by
  have hb : ∀ w : List (Fin n × Fin n × Bool), ∃ B : ℝ, ∀ s ∈ Metric.closedBall s₀ 1, ∀ x, IsUnitaryGL x → ‖wordDerivative w (h s) x‖ ≤ B := fun w => by
    obtain ⟨B, hB⟩ := ((isCompact_closedBall s₀ 1).prod (h2 𝕜 n).1).exists_bound_of_continuousOn (hHS.1 w).2.continuousOn
    exact ⟨B, fun s hs x hx => hB (s, x) ⟨hs, hx⟩⟩
  choose B hB using hb
  have hfin : {w : List (Fin n × Fin n × Bool) | w.length ≤ K}.Finite := List.finite_length_le _ K
  refine ⟨∑ w ∈ hfin.toFinset, |B w|, fun s hs w hw x hx => ?_⟩
  refine ((hB w s hs x hx).trans (le_abs_self _)).trans ?_
  exact Finset.single_le_sum (f := fun w => |B w|) (fun _ _ => abs_nonneg _) (hfin.mem_toFinset.2 hw)

theorem main : St_k2 → St_hint → St_psi → TateZetaBumpEntire → SimpleRootFunctionalEntire := by
  intro h2 hint hpsi htzh 𝕜 _ _ _ μ n c p q ρ hSD hpq hρ L v h hHS hII i z a
  haveI := hSD.1
  have hne : p ≠ q := fun e => by subst e; omega
  obtain ⟨hp1, hp2⟩ := hpsi 𝕜 μ n c p q ρ hSD.1 hpq hρ
  refine htzh 𝕜 μ hSD (fun s => rankOneRadialIntegral μ p q ρ (h s)) i z a (fun s => hp1 (h s) (hHS.2 s)) (fun t s₀ => ?_) (fun K s₀ => ?_)
  · set R : ℝ := (‖s₀‖ + 1) * ‖v‖ with hR
    obtain ⟨B, hB⟩ := PBu h2 h hHS 0 s₀
    obtain ⟨k, hk⟩ := GeneralLinearForms.Proofs₂.SmoothTranslationBounds.base (𝕜 := 𝕜) (n := n) h2 L R
    obtain ⟨Cρ, hCρ⟩ : ∃ C : ℝ, ∀ r, |ρ r| ≤ C := by
      have hcs : HasCompactSupport ρ := HasCompactSupport.intro (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)) fun r hr => by
        by_contra hne'
        exact hr (hρ.2.1 r hne')
      obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous hρ.1.continuous
      exact ⟨C, fun r => hC r⟩
    have hCρ0 : 0 ≤ Cρ := (abs_nonneg _).trans (hCρ 0)
    set W : ℝ := ((n * (n * 8)) ^ k) ^ n with hW
    have hW0 : 0 ≤ W := by positivity
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB s₀ (Metric.mem_closedBall_self zero_le_one) [] le_rfl 1 (by simp [IsUnitaryGL]))
    unfold rankOneRadialIntegral
    refine hint 𝕜 μ (fun y s => h s (iv p q t y) * (ρ √(‖t‖ ^ 2 + ‖y‖ ^ 2) : ℂ)) (fun y => W * B * Cρ * GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral.bb y) s₀ 1 one_pos ((GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral.integrable_fibre_majorant μ).const_mul _)
      (fun s _ => ?_) (fun y => (((hHS.1 []).1 (iv p q t y)).mul (differentiable_const _)).differentiableOn) fun y s hs => ?_
    · have := (GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral.annulusCutoff_mul_of_smooth hne (GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral.annulusCutoff_radial (𝕜 := 𝕜) ρ hρ.1 hρ.2.1) (hHS.2 s)).int μ t
      refine (this.congr (Filter.Eventually.of_forall fun y => ?_)).aestronglyMeasurable
      show (ρ √(‖t‖ ^ 2 + ‖y‖ ^ 2) : ℂ) * h s (iv p q t y) = _
      ring
    · by_cases hr : ρ √(‖t‖ ^ 2 + ‖y‖ ^ 2) = 0
      · rw [hr]
        simp only [Complex.ofReal_zero, mul_zero, norm_zero]
        unfold GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral.bb
        exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      · obtain ⟨r1, r2⟩ := hρ.2.1 _ hr
        have hss0 : 0 ≤ ‖t‖ ^ 2 + ‖y‖ ^ 2 := by positivity
        have s1 : 1 / 4 ≤ ‖t‖ ^ 2 + ‖y‖ ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) r1 2
          rw [Real.sq_sqrt hss0] at this
          linarith
        have s2 : ‖t‖ ^ 2 + ‖y‖ ^ 2 ≤ 4 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) r2 2
          rw [Real.sq_sqrt hss0] at this
          linarith
        have hbn : HasEntriesBoundedBy 8 (iv p q t y) := GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral.Bn_eight_iv_of_ss_mem_annulus hne (t, y) s1 s2
        have hy : y ∈ Metric.closedBall (0 : 𝕜) 2 := by
          rw [mem_closedBall_zero_iff]
          nlinarith [norm_nonneg y, sq_nonneg ‖t‖]
        have hsc : s ∈ Metric.closedBall s₀ 1 := Metric.ball_subset_closedBall hs
        have hsn : ‖s‖ * ‖v‖ ≤ R := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have := norm_le_norm_add_norm_sub' s s₀
          rw [Metric.mem_closedBall, dist_eq_norm] at hsc
          linarith
        have h3 := hk _ (near_shiftList_smul_of_norm_mul_le L v s R hsn) (h s) (hII s) B (fun x hx => hB s hsc [] le_rfl x hx) (iv p q t y) 8 hbn 1 (by simp [IsUnitaryGL])
        rw [one_mul] at h3
        unfold GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral.bb
        rw [Set.indicator_of_mem hy, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul h3 (hCρ _) (abs_nonneg _) (by positivity)
  · set R : ℝ := (‖s₀‖ + 1) * ‖v‖ with hR
    obtain ⟨B, hB⟩ := PBu h2 h hHS K s₀
    obtain ⟨C, hC⟩ := hp2 L R K
    refine ⟨C * B, ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds s₀ one_pos] with s hsc
    have hsn : ‖s‖ * ‖v‖ ≤ R := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := norm_le_norm_add_norm_sub' s s₀
      rw [Metric.mem_closedBall, dist_eq_norm] at hsc
      linarith
    exact hC _ (near_shiftList_smul_of_norm_mul_le L v s R hsn) (h s) (hII s) B (hB s hsc)

end GeneralLinearForms.Proofs₂.SimpleRootFunctionalHolomorphy
