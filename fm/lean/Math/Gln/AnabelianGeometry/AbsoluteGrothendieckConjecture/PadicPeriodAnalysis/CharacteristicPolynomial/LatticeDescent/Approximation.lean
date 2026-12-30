import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.ApproximationLemmas

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.TateSliceCompletion MvPowerSeries

noncomputable section

theorem finsupp_fin_one_eq_single₂ (I : Fin 1 →₀ ℕ) : I = Finsupp.single 0 (I 0) := by
  refine Finsupp.ext fun i => ?_
  fin_cases i
  simp

theorem sliceTateApproximation_thm : sliceTateApproximation := by
  intro C' _ _ _ g r hr0 hr1 c hc _ _ F₁ _ _ _ j₁ J F' _ _ ι hj hd hsl hJ hι β hβ ε0 hε
  have hβr : MvPowerSeries.IsRestricted (fun _ : Fin 1 => (1 : ℝ)) (β : MvPowerSeries (Fin 1) F₁) := β.2
  have hb1 : ∀ k, ‖coeff (Finsupp.single 0 k) (β : MvPowerSeries (Fin 1) F₁)‖ ≤ 1 := by
    intro k
    have := norm_coeff_mul_le_polyradiusGaussNorm hβr (Finsupp.single 0 k)
    simp only [Finsupp.prod, one_pow, Finset.prod_const_one, mul_one] at this
    exact this.trans hβ
  have hN : ∃ N, ∀ k, N ≤ k → ‖coeff (Finsupp.single 0 k) (β : MvPowerSeries (Fin 1) F₁)‖ ≤ ε0 := by
    unfold MvPowerSeries.IsRestricted at hβr
    have h1 := hβr.comp (Finsupp.single_injective (0 : Fin 1)).tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at h1
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h1.eventually (ge_mem_nhds hε))
    refine ⟨N, fun k hk => ?_⟩
    have := hN k hk
    simpa [Function.comp, Finsupp.prod, one_pow] using this
  have happ : ∀ k, ∃ x : tateGaussField C' g (fun _ : Fin g => r), ‖x‖ ≤ 1 ∧
      ‖coeff (Finsupp.single 0 k) (β : MvPowerSeries (Fin 1) F₁) - j₁ x‖ ≤ ε0 := by
    intro k
    obtain ⟨x, hx⟩ := hd.exists_dist_lt (coeff (Finsupp.single 0 k) (β : MvPowerSeries (Fin 1) F₁))
      (lt_min hε one_pos)
    rw [dist_eq_norm] at hx
    refine ⟨x, ?_, hx.le.trans (min_le_left _ _)⟩
    rw [← hj]
    have e : j₁ x = coeff (Finsupp.single 0 k) (β : MvPowerSeries (Fin 1) F₁) -
        (coeff (Finsupp.single 0 k) (β : MvPowerSeries (Fin 1) F₁) - j₁ x) := by ring
    rw [e, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [norm_neg]
    exact max_le (hb1 k) (hx.le.trans (min_le_right _ _))
  choose x hx1 hx2 using happ
  choose h s hs1 hxs using fun k => exists_eq_div_of_gaussNorm_denominator_one hr0 c hc (x k)
  obtain ⟨N, hN⟩ := hN
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hc
    linarith
  obtain ⟨T, hT⟩ : ∃ T : polyradiusTateAlgebra C' g (fun _ : Fin g => r), T = ∏ l ∈ Finset.range N, s l :=
    ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → polyradiusTateAlgebra C' g (fun _ : Fin g => r), ∀ k,
      U k = h k * (∏ l ∈ (Finset.range N).erase k, s l) * tateConst (fun _ : Fin g => r) (c ^ k)⁻¹ :=
    ⟨_, fun _ => rfl⟩
  have hT1 : polyradiusGaussNorm (fun _ : Fin g => r) (T : MvPowerSeries (Fin g) C') = 1 := by
    rw [← norm_algebraMap_tateGaussField_eq_gaussNorm, hT, map_prod, norm_prod]
    exact Finset.prod_eq_one fun l _ => by rw [norm_algebraMap_tateGaussField_eq_gaussNorm, hs1]
  have hkey : ∀ k ∈ Finset.range N,
      algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (tateGaussField C' g (fun _ : Fin g => r)) (U k) *
        algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (tateGaussField C' g (fun _ : Fin g => r))
          (tateConst (fun _ : Fin g => r) c) ^ k =
      x k * algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (tateGaussField C' g (fun _ : Fin g => r)) T := by
    intro k hk
    have hsk : algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (tateGaussField C' g (fun _ : Fin g => r))
        (s k) ≠ 0 := by
      rw [← norm_pos_iff, norm_algebraMap_tateGaussField_eq_gaussNorm, hs1]; exact one_pos
    have e1 : h k * (∏ l ∈ (Finset.range N).erase k, s l) * tateConst (fun _ : Fin g => r) (c ^ k)⁻¹ *
        tateConst (fun _ : Fin g => r) c ^ k = h k * (∏ l ∈ (Finset.range N).erase k, s l) := by
      rw [tateConst_pow, mul_assoc, tateConst_mul, inv_mul_cancel₀ (pow_ne_zero k hc0),
        tateConst_one, mul_one]
    rw [hU, ← map_pow, ← map_mul, e1, hT, ← Finset.mul_prod_erase _ _ hk, hxs k, map_mul, map_mul]
    field_simp
  have hUm : ∀ k, seriesMulFirstVarPow k (U k : MvPowerSeries (Fin g) C') ∈
      polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r) := fun k => seriesMulFirstVarPow_mem k (U k).2
  obtain ⟨f, hfc⟩ : ∃ f : polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r),
      (f : MvPowerSeries (Fin (g + 1)) C') =
        ∑ k ∈ Finset.range N, seriesMulFirstVarPow k (U k : MvPowerSeries (Fin g) C') :=
    ⟨∑ k ∈ Finset.range N, ⟨_, hUm k⟩, by rw [AddSubmonoidClass.coe_finsetSum]⟩
  have hslf : ∀ j, seriesSliceFirstVar (f : MvPowerSeries (Fin (g + 1)) C') j =
      if j ∈ Finset.range N then (U j : MvPowerSeries (Fin g) C') else 0 := by
    intro j
    ext I
    rw [hfc]
    change coeff (Finsupp.cons j I) (∑ k ∈ Finset.range N, seriesMulFirstVarPow k (U k : MvPowerSeries (Fin g) C')) = _
    rw [map_sum]
    simp_rw [coeff_shift_cons]
    rw [Finset.sum_ite_eq]
    split_ifs <;> simp
  have hJf : ∀ j, coeff (Finsupp.single 0 j) (J f : MvPowerSeries (Fin 1) F₁) =
      if j ∈ Finset.range N then
        j₁ (x j) * j₁ (algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (tateGaussField C' g (fun _ : Fin g => r)) T)
      else 0 := by
    intro j
    have hk : seriesSliceFirstVar (f : MvPowerSeries (Fin (g + 1)) C') j ∈ polyradiusTateAlgebra C' g (fun _ : Fin g => r) := by
      rw [hslf]; split_ifs; exacts [(U j).2, zero_mem _]
    rw [hsl f j hk]
    by_cases hj' : j ∈ Finset.range N
    · have e : (⟨_, hk⟩ : polyradiusTateAlgebra C' g (fun _ : Fin g => r)) = U j :=
        Subtype.ext (by show seriesSliceFirstVar (f : MvPowerSeries (Fin (g + 1)) C') j = _; rw [hslf, if_pos hj'])
      rw [e, if_pos hj', ← map_pow j₁, ← map_mul j₁, hkey j hj', map_mul]
    · have e : (⟨_, hk⟩ : polyradiusTateAlgebra C' g (fun _ : Fin g => r)) = 0 :=
        Subtype.ext (by show seriesSliceFirstVar (f : MvPowerSeries (Fin (g + 1)) C') j = _; rw [hslf, if_neg hj']; rfl)
      rw [e, if_neg hj', map_zero, map_zero, zero_mul]
  have ht : seriesAddFirstVar (T : MvPowerSeries (Fin g) C') ∈ polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r) :=
    seriesAddFirstVar_mem_tateAlgebra T.2
  obtain ⟨L, hL⟩ : ∃ L : polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r),
      (L : MvPowerSeries (Fin (g + 1)) C') = seriesAddFirstVar (T : MvPowerSeries (Fin g) C') := ⟨⟨_, ht⟩, rfl⟩
  have hLe : (⟨seriesAddFirstVar (T : MvPowerSeries (Fin g) C'), ht⟩ : polyradiusTateAlgebra C' (g + 1) (fun _ : Fin (g + 1) => r)) = L :=
    Subtype.ext hL.symm
  have hJL : (J L : MvPowerSeries (Fin 1) F₁) =
      MvPowerSeries.C (j₁ (algebraMap (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (tateGaussField C' g (fun _ : Fin g => r)) T)) := by
    ext I
    rw [finsupp_fin_one_eq_single₂ I]
    have hk : seriesSliceFirstVar (L : MvPowerSeries (Fin (g + 1)) C') (I 0) ∈ polyradiusTateAlgebra C' g (fun _ : Fin g => r) := by
      rw [hL, seriesAddFirstVar_eq_seriesMulFirstVarPow_zero, slice_shift]; split_ifs; exacts [T.2, zero_mem _]
    rw [hsl L (I 0) hk, MvPowerSeries.coeff_C]
    by_cases h0 : I 0 = 0
    · have e : (⟨_, hk⟩ : polyradiusTateAlgebra C' g (fun _ : Fin g => r)) = T :=
        Subtype.ext (by
          show seriesSliceFirstVar (L : MvPowerSeries (Fin (g + 1)) C') (I 0) = _
          rw [hL, seriesAddFirstVar_eq_seriesMulFirstVarPow_zero, slice_shift, if_pos h0])
      rw [e, h0, pow_zero, mul_one, if_pos (by simp)]
    · have e : (⟨_, hk⟩ : polyradiusTateAlgebra C' g (fun _ : Fin g => r)) = 0 :=
        Subtype.ext (by
          show seriesSliceFirstVar (L : MvPowerSeries (Fin (g + 1)) C') (I 0) = _
          rw [hL, seriesAddFirstVar_eq_seriesMulFirstVarPow_zero, slice_shift, if_neg h0]; rfl)
      rw [e, map_zero, map_zero, zero_mul, if_neg (by simpa using h0)]
  refine ⟨f, T, ht, ?_, hT1, ?_, ?_⟩
  · refine polyradiusGaussNorm_le_of_forall_le zero_le_one fun I => ?_
    obtain ⟨k, J', rfl⟩ : ∃ k J', I = Finsupp.cons k J' :=
      ⟨I 0, Finsupp.tail I, (Finsupp.cons_tail I).symm⟩
    rw [finsupp_cons_prod_pow]
    change ‖coeff J' (seriesSliceFirstVar (f : MvPowerSeries (Fin (g + 1)) C') k)‖ * _ ≤ 1
    rw [hslf]
    split_ifs with hk
    · have h1 := norm_coeff_mul_le_polyradiusGaussNorm (U k).2 J'
      have h2 : polyradiusGaussNorm (fun _ : Fin g => r) (U k : MvPowerSeries (Fin g) C') * r ^ k ≤ 1 := by
        have e3 := congrArg norm (hkey k hk)
        rw [norm_mul, norm_pow, norm_algebraMap_tateConst, hc, norm_algebraMap_tateGaussField_eq_gaussNorm, norm_mul, norm_algebraMap_tateGaussField_eq_gaussNorm, hT1,
          mul_one] at e3
        rw [e3]; exact hx1 k
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0.le k)).trans h2)
      ring_nf
    · simp
  · rw [hLe, hι, hJL, polyradiusGaussNorm_C, hj, norm_algebraMap_tateGaussField_eq_gaussNorm, hT1]
  · rw [hLe, ← map_mul, ← map_sub, hι]
    refine polyradiusGaussNorm_le_of_forall_le hε.le fun I => ?_
    rw [finsupp_fin_one_eq_single₂ I]
    simp only [Finsupp.prod, one_pow, Finset.prod_const_one, mul_one]
    push_cast
    rw [map_sub, hJL, MvPowerSeries.coeff_mul_C, hJf]
    split_ifs with hk
    · rw [← sub_mul, norm_mul, hj, norm_algebraMap_tateGaussField_eq_gaussNorm, hT1, mul_one]; exact hx2 _
    · rw [sub_zero, norm_mul, hj, norm_algebraMap_tateGaussField_eq_gaussNorm, hT1, mul_one]; exact hN _ (by simpa using hk)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
