import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.HaarMeasures.BorelTranslates

open MeasureTheory Matrix
open scoped ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.BorelSubgroupHaarMeasure
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.GodementJacquet

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem exists_coordinate_bounds_of_isCompact {K : Set (GL (Fin n) 𝕜)} (hK : IsCompact K) : ∃ M m : ℝ, 0 < m ∧ ∀ (u : UpperEntryIndex n → 𝕜) (t : Fin n → 𝕜), (∀ i, t i ≠ 0) → TriangularCoordinateMap u t ∈ K →
    (∀ i, m ≤ ‖t i‖ ∧ ‖t i‖ ≤ M) ∧ ∀ i, ‖u i‖ ≤ M / m := by
  have hf1 : Continuous fun (g : GL (Fin n) 𝕜) (a b : Fin n) => g.val a b := continuous_pi fun a => continuous_pi fun b => cont_ent a b
  have hf2 : Continuous fun g : GL (Fin n) 𝕜 => (g.val.det)⁻¹ :=
    cont_det.inv₀ fun g => ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  obtain ⟨C1, h1⟩ := hK.exists_bound_of_continuousOn hf1.continuousOn
  obtain ⟨C2, h2⟩ := hK.exists_bound_of_continuousOn hf2.continuousOn
  set M : ℝ := max (max C1 C2) 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := by linarith
  have hm : 0 < 1 / (M * M ^ n) := by positivity
  refine ⟨M, 1 / (M * M ^ n), hm, fun u t ht hk => ?_⟩
  have he : ∀ a b, ‖(TriangularCoordinateMap u t).val a b‖ ≤ M := fun a b =>
    ((norm_le_pi_norm ((fun (g : GL (Fin n) 𝕜) (a b : Fin n) => g.val a b) (TriangularCoordinateMap u t) a) b).trans
      (norm_le_pi_norm ((fun (g : GL (Fin n) 𝕜) (a b : Fin n) => g.val a b) (TriangularCoordinateMap u t)) a)).trans
      ((h1 _ hk).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have ht2 : ∀ i, ‖t i‖ ≤ M := fun i => by simpa [Ph_val_apply u ht, NM_apply_diag] using he i i
  have hdet : (TriangularCoordinateMap u t).val.det = ∏ i, t i := by
    rw [det_eq_prod_diag_of_upper (upperTriangular_Ph u t)]; simp [Ph_val_apply u ht, NM_apply_diag]
  have hd : ‖∏ i, t i‖⁻¹ ≤ M := by
    have := (h2 _ hk).trans ((le_max_right _ _).trans (le_max_left _ _) : C2 ≤ M)
    rwa [hdet, norm_inv] at this
  have hp : 0 < ‖∏ i, t i‖ := norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun i _ => ht i)
  have hd2 : 1 ≤ M * ‖∏ i, t i‖ := by
    have := mul_le_mul_of_nonneg_right hd hp.le
    rwa [inv_mul_cancel₀ hp.ne'] at this
  have ht1 : ∀ i, 1 / (M * M ^ n) ≤ ‖t i‖ := fun a => by
    rw [div_le_iff₀ (by positivity)]
    have h3 : ∏ i ∈ Finset.univ.erase a, ‖t i‖ ≤ M ^ n := by
      calc ∏ i ∈ Finset.univ.erase a, ‖t i‖ ≤ ∏ _i ∈ Finset.univ.erase a, M :=
            Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ht2 i
        _ = M ^ (Finset.univ.erase a).card := Finset.prod_const _
        _ ≤ M ^ n := pow_le_pow_right₀ hM1 ((Finset.card_le_univ _).trans (by simp))
    rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)] at hd2
    calc 1 ≤ M * (‖t a‖ * ∏ i ∈ Finset.univ.erase a, ‖t i‖) := hd2
      _ ≤ M * (‖t a‖ * M ^ n) := by gcongr
      _ = ‖t a‖ * (M * M ^ n) := by ring
  refine ⟨fun i => ⟨ht1 i, ht2 i⟩, fun i => ?_⟩
  rw [le_div_iff₀ hm]
  have h4 := he i.1.1 i.1.2
  rw [Ph_val_apply u ht, NM_apply_of_lt u i.2, norm_mul] at h4
  exact (mul_le_mul_of_nonneg_left (ht1 _) (norm_nonneg _)).trans h4

theorem rpow_bd {x lo hi : ℝ} (h0 : 0 < lo) (h1 : lo ≤ x) (h2 : x ≤ hi) (e : ℝ) : x ^ e ≤ lo ^ e + hi ^ e := by
  have a1 : 0 ≤ lo ^ e := Real.rpow_nonneg h0.le _
  have a2 : 0 ≤ hi ^ e := Real.rpow_nonneg (h0.le.trans (h1.trans h2)) _
  rcases le_total 0 e with he | he
  · have := Real.rpow_le_rpow (h0.le.trans h1) h2 he; linarith
  · have := Real.rpow_le_rpow_of_nonpos h0 h1 he; linarith

theorem exists_wr_le_of_norm_bounds {M m : ℝ} (hm : 0 < m) : ∃ C : ℝ, ∀ t : Fin n → 𝕜, (∀ i, m ≤ ‖t i‖ ∧ ‖t i‖ ≤ M) → wr t ≤ C := by
  refine ⟨∏ i : Fin n, ((m ^ dd 𝕜) ^ (2 * (i.val : ℝ) - n) + (M ^ dd 𝕜) ^ (2 * (i.val : ℝ) - n)), fun t ht => ?_⟩
  unfold wr
  refine Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (modulus_nonneg₅ _) _) fun i _ => ?_
  refine rpow_bd (pow_pos hm _) ?_ ?_ _
  · unfold md; exact pow_le_pow_left₀ hm.le (ht i).1 _
  · unfold md; exact pow_le_pow_left₀ (norm_nonneg _) (ht i).2 _

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure]

theorem box_fin {ι : Type} [Fintype ι] (R : ℝ) : (Measure.pi fun _ : ι => μ) (Set.pi Set.univ fun _ => Metric.closedBall (0 : 𝕜) R) < ⊤ := by
  rw [Measure.pi_pi]; exact ENNReal.prod_lt_top fun i _ => measure_closedBall_lt_top

theorem fin_cpt {K : Set (GL (Fin n) 𝕜)} (hK : IsCompact K) : mB μ n K < ⊤ := by
  obtain ⟨M, m, hm, hb⟩ := exists_coordinate_bounds_of_isCompact hK
  obtain ⟨C, hC⟩ := exists_wr_le_of_norm_bounds (𝕜 := 𝕜) (n := n) (M := M) hm
  have hKm : MeasurableSet K := hK.measurableSet
  set Ub : Set (UpperEntryIndex n → 𝕜) := Set.pi Set.univ fun _ => Metric.closedBall (0 : 𝕜) (M / m)
  set Tb : Set (Fin n → 𝕜) := Set.pi Set.univ fun _ => Metric.closedBall (0 : 𝕜) M
  have hUb : MeasurableSet Ub := MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet
  have hTb : MeasurableSet Tb := MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet
  rw [← lintegral_indicator_one hKm, formula μ (measurable_one.indicator hKm)]
  calc _ ≤ ∫⁻ t, ((Measure.pi fun _ : UpperEntryIndex n => μ) Ub * ENNReal.ofReal C) * Tb.indicator 1 t ∂(Measure.pi fun _ : Fin n => μ) := by
        refine lintegral_mono_ae ((ae_ne μ).mono fun t ht => ?_)
        by_cases hex : ∃ u, TriangularCoordinateMap u t ∈ K
        · obtain ⟨u0, hu0⟩ := hex
          have h1 := (hb u0 t ht hu0).1
          have h2 : t ∈ Tb := fun i _ => by simpa using (h1 i).2
          rw [Set.indicator_of_mem h2, Pi.one_apply, mul_one]
          refine mul_le_mul' ?_ (ENNReal.ofReal_le_ofReal (hC t h1))
          rw [← lintegral_indicator_one hUb]
          refine lintegral_mono fun u => ?_
          by_cases hu : TriangularCoordinateMap u t ∈ K
          · have : u ∈ Ub := fun i _ => by simpa using (hb u t ht hu).2 i
            rw [Set.indicator_of_mem this, Set.indicator_of_mem hu]; exact le_rfl
          · rw [Set.indicator_of_notMem hu]; exact bot_le
        · push Not at hex
          have : ∀ u, K.indicator (1 : GL (Fin n) 𝕜 → ℝ≥0∞) (TriangularCoordinateMap u t) = 0 := fun u => Set.indicator_of_notMem (hex u) _
          simp [this]
    _ < ⊤ := by
        rw [lintegral_const_mul _ (measurable_one.indicator hTb), lintegral_indicator_one hTb]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (box_fin μ _) ENNReal.ofReal_lt_top) (box_fin μ _)

theorem ne_zero : mB μ n ≠ 0 := by
  intro h0
  have h1 := formula μ (n := n) (F := fun _ => 1) measurable_const
  rw [h0, lintegral_zero_measure, eq_comm] at h1
  have hme : Measurable fun t : Fin n → 𝕜 => (∫⁻ _u : UpperEntryIndex n → 𝕜, (1 : ℝ≥0∞) ∂(Measure.pi fun _ : UpperEntryIndex n => μ)) * W t := measurable_const.mul W_meas
  rw [lintegral_eq_zero_iff hme] at h1
  have h2 : ∀ᵐ t : Fin n → 𝕜 ∂(Measure.pi fun _ : Fin n => μ), False := by
    filter_upwards [h1, ae_ne μ] with t h3 ht
    simp only [lintegral_const, one_mul, Pi.zero_apply, mul_eq_zero] at h3
    rcases h3 with h3 | h3
    · exact isOpen_univ.measure_ne_zero _ Set.univ_nonempty h3
    · unfold W at h3
      exact absurd (ENNReal.ofReal_eq_zero.1 h3) (not_le.2 (wr_pos_of_ne_zero ht))
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at h2
  exact isOpen_univ.measure_ne_zero (Measure.pi fun _ : Fin n => μ) Set.univ_nonempty (by rw [h2]; rfl)

theorem main : ArchimedeanWhittakerIntegrals.St_sc → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → UpperTriangularMeasureProperties := by
  intro hsc _ 𝕜 _ _ _ μ hμ n
  have := hμ
  refine ⟨⟨fun K hK => fin_cpt μ hK⟩, ne_zero μ, ?_, fun p hp => inv μ (hsc 𝕜 μ hμ) hp⟩
  rw [borelMeasure_eq_map_prod]
  exact (ae_map_iff measurable_Ph₂.aemeasurable measurableSet_upperTriangular).2 (Filter.Eventually.of_forall fun x => upperTriangular_Ph _ _)

end GeneralLinearForms.Proofs₂.BorelSubgroupHaarMeasure
