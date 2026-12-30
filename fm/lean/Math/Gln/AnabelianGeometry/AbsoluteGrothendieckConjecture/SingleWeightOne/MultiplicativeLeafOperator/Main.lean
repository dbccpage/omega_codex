import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.RankZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.OperatorCommutation

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

theorem latticeActionMatrix_one {e : ℕ} {p : ℕ} [Fact p.Prime]
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e)))
    (hint : ∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p (1 + e)), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1)
    (i j : Fin (1 + e)) : latticeActionMatrixEntry p act 1 i j = (1 : Matrix (Fin (1 + e)) (Fin (1 + e)) ℤ_[p]) i j := by
  apply Subtype.ext
  have h := coe_latticeActionMatrix act hint 1 i j
  rw [map_one] at h
  change ((latticeActionMatrixEntry p act 1 i j : ℤ_[p]) : ℚ_[p]) = (Pi.single i (1 : ℚ_[p]) : padicRationalSpace p (1 + e)) j at h
  rw [show ((latticeActionMatrixEntry p act 1 i j : ℤ_[p]) : ℚ_[p]) =
    (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) (latticeActionMatrixEntry p act 1 i j) from rfl] at h
  show (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) (latticeActionMatrixEntry p act 1 i j) =
    (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) ((1 : Matrix (Fin (1 + e)) (Fin (1 + e)) ℤ_[p]) i j)
  rw [h]
  by_cases hij : i = j
  · subst hij; simp
  · rw [Pi.single_eq_of_ne (Ne.symm hij), Matrix.one_apply_ne hij, map_zero]

theorem existsSenOperatorOnMultLeaf_holds : ExistsSenOperatorOnMultLeaf := by
  intro p _ hp3 e act c0 up S L Y hHT hB hN hsD hM hg R H0 U hG
  obtain ⟨hH0, -, hcocG, hcontG, -⟩ := hG
  rcases Nat.eq_zero_or_pos R with hR | hR
  · subst hR
    exact leaf_operator_rank_zero Y hg H0 U hH0
  have hp2 : p ≠ 2 := by omega
  set Cb := AbsoluteGrothendieck.SenDataFromTilt.T1.TiltField p
  set TD := AbsoluteGrothendieck.SenDataFromTilt.Top.padicComplexTiltData p hp2 with hTD
  have hCl : TiltCongruentCocyclesDerivatives p TD :=
    AbsoluteGrothendieck.SenDataFromTilt.Claim.tiltCongruentCocyclesDerivatives_of_pieces AbsoluteGrothendieck.SenDataFromTilt.CharP.charP_tilt_descent_basis (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_three_le hp3)
      (AbsoluteGrothendieck.SenDataFromTilt.Top.derivative_eq_zero_of_fixed_by_open_subgroup p hp3 (AbsoluteGrothendieck.SenDataFromTilt.AlmostSurjectiveTrace₂.tateSenTraceCp_of_tiltData p hp3 TD) (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_three_le hp3))
      hp3 TD
  obtain ⟨hv0, hv1, hcn, -, hmem, hmono, hcof⟩ := AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.tiltRadiiCofinal_holds p hp3 Cb TD
  set vb : Cb := TD.eps 0 - 1 with hvb
  have hιB : ∀ x, S.ι x = (rankOneBaseCp p).ι x := hB.2.2.2.1
  have hιe : S.ι = (rankOneBaseCp p).ι := RingHom.ext hιB
  set aS := leafActionMatrix hg act with haS
  set US := renamedCocycle (finCongr hg.symm) U with hUS
  have ha : ∀ σ τ : padicInertiaSubgroup p, aS (σ * τ) = aS τ * aS σ := fun σ τ =>
    reindexedMatrixFun_mul _ _ (latticeActionMatrix_mul act hHT.1 σ τ)
  have haC : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H0 →
      ∀ i j, (p : ℤ_[p]) ^ k ∣ aS σ i j - (1 : Matrix (Fin S.g) (Fin S.g) ℤ_[p]) i j :=
    reindexedMatrixFun_cont _ _ H0 fun k =>
      (latticeActionMatrix_eventually_congr_one act hHT.1 hHT.2.1 k).mono fun σ hσ _ i j => hσ i j
  have hUcoc : ∀ σ ∈ H0, ∀ τ ∈ H0, US (σ * τ) = US σ * (US τ).map (galoisSubst p aS σ) :=
    fun σ hσ τ hτ => renamedCocycle_mul _ (fun σ => Matrix.of (latticeActionMatrixEntry p act σ)) U (hcocG σ hσ τ hτ)
  have hUC := renamedCocycle_cont (finCongr hg.symm) U H0 hcontG
  have hUeq : ∀ σ, (U σ).map (padicSeriesToLeafSeries hg) = leafModuleMatrix US σ := by
    intro σ
    ext i j : 1
    simp only [Matrix.map_apply, leafModuleMatrix, hUS, renamedCocycle, iwasawaEmbedding_eq_map_rename hg, hιe]
  have hUeqF : (fun σ => (U σ).map (padicSeriesToLeafSeries hg)) = leafModuleMatrix US := funext hUeq
  have hcoc := untiltCocycleMatrix_cocycle_bounds TD H0 aS US vb (fun σ _ τ _ => ha σ τ) haC hUcoc hUC hv0 hv1
  have hcoc1 := untiltCocycleMatrix_cocycle_bounds_one TD H0 aS vb (fun σ _ τ _ => ha σ τ) haC hv0 hv1
  have : Nonempty (Fin R × (Fin S.g →₀ ℕ)) := ⟨(⟨0, hR⟩, 0)⟩
  obtain ⟨cU, hcU⟩ := hCl (Fin R × (Fin S.g →₀ ℕ)) H0 (tiltCocycleMatrix p aS US vb)
    (fun n => untiltCocycleMatrix p TD aS US vb n) hH0 hcoc.1 hcoc.2.1 hcoc.2.2
  obtain ⟨c1, hc1⟩ := hCl (Fin 1 × (Fin S.g →₀ ℕ)) H0
    (tiltCocycleMatrix p aS (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p S.g))) vb)
    (fun n => untiltCocycleMatrix p TD aS (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p S.g))) vb n)
    hH0 hcoc1.1 hcoc1.2.1 hcoc1.2.2
  choose Θ hΘ using hcU
  choose Ε hΕ using hc1
  have hY : ActsBySubstitution Y aS := by
    intro σ f
    rw [Y.act_subst σ f, semilinearSeriesAction_eq]
    congr 1
    funext k
    rw [act_X_eq_map_galoisSubstSeries Y hHT hB hM hg σ k, hιe]
  have hchi := eig_chi hB
  have hsFuF := fun σ => act_leaf_coordinates_eigen Y hB hY σ
  have hsF : ∀ σ, Y.act σ Y.sF = C (S.ι (inertiaCyclotomicCharVal p σ)) * Y.sF := fun σ => (hsFuF σ).1
  have huF : ∀ σ l, Y.act σ (Y.uF l) = Y.uF l := fun σ => (hsFuF σ).2
  set cn : ℕ → ℂ_[p] := fun n => sharpRadiusElement p TD vb n with hcndef
  have hc01 : ∀ n, 0 < ‖cn n‖ ∧ ‖cn n‖ < 1 := fun n =>
    AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.sharpRadiusElement_norm_pos_and_lt_one TD vb n hv0 hv1
  have hrad : ∀ n, ‖cn n‖ ∈ admissibleNormRadii ℂ_[p] p := fun n => by rw [hcn n]; exact hmem n
  have D : ∀ n, leibnizDerivativeData Y aS H0 US (cn n) (Θ n) (Ε n) := fun n =>
    { hR := hR, hY := hY, hι := hιB, hc0 := (hc01 n).1, hc1 := (hc01 n).2,
      hmul := act_mul_of_actsBySubstitution₂ Y hY, h1 := fun σ f hf => act_mem_tateAlgebraEqualRadius₂ Y hY (hc01 n).1 (hc01 n).2 σ f hf,
      hU := fun σ v hv i => eig_memU Y hY (hc01 n).1 (hc01 n).2 US σ v hv i,
      hχ := hchi.1, hχne := hchi.2, hTh := (hΘ n).1, hE := (hΕ n).1, dTh := (hΘ n).2.2,
      dE := (hΕ n).2.2 }
  set Tn : ℕ → Matrix (Fin R) (Fin R) S.PS := fun n => connectionMatrixOfOperator (cn n) (Θ n) with hTn
  have hpin : ∀ n, isSenOperatorAtRadius₃ Y (torsionPointRadius p n) H0 (leafModuleMatrix US) (Tn n) := by
    intro n
    have := connectionMatrixOfOperator_pinned (D n) hH0 (hrad n) hsF huF
    rwa [hcn n] at this
  have hTmem : ∀ n i j, Tn n i j ∈ tateAlgebraEqualRadius ℂ_[p] S.g (torsionPointRadius p n) := by
    intro n i j
    have := (connectionMatrixOfOperator_mem (D n) i j).1
    rwa [hcn n] at this
  have hTg : ∀ n i j, polyradiusGaussNorm (fun _ : Fin S.g => torsionPointRadius p n) (Tn n i j) ≤
      (p : ℝ) ^ ((n : ℝ) + cU) := by
    intro n i j
    have := (connectionMatrixOfOperator_mem (D n) i j).2
    rw [hcn n] at this
    exact this.trans (hΘ n).2.1
  have hrpos : ∀ n, 0 < torsionPointRadius p n := fun n => by rw [← hcn n]; exact (hc01 n).1
  have heq : ∀ n, Tn 0 = Tn n := by
    intro n
    refine pinned_operator_unique Y (hrpos 0) (hmono 0 n (Nat.zero_le n)) H0 (leafModuleMatrix US) ?_
      (hTmem 0) (hTmem n) (hpin 0) (hpin n)
    intro σ v hv i
    rw [← hcn n] at hv ⊢
    exact eig_memU Y hY (hc01 n).1 (hc01 n).2 US σ v hv i
  obtain ⟨k0, n1, hn1, hjt⟩ := leaf_jn_norm_le_gauss hp3 S L Y hM
  have hradpos : ∀ r ∈ admissibleNormRadii ℂ_[p] p, 0 < r := by
    intro r hr
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hp0 _) hr.1
  have hTall : ∀ r ∈ admissibleNormRadii ℂ_[p] p, ∀ i j, Tn 0 i j ∈ tateAlgebraEqualRadius ℂ_[p] S.g r := by
    intro r hr i j
    obtain ⟨n, hn⟩ := hcof r hr
    rw [heq n]
    exact (tateAlgebra_restrict_radius_gaussNorm_le (hradpos r hr) hn (hTmem n i j)).1
  refine ⟨H0, Tn 0, n1, (k0 : ℝ) + cU, hH0, le_rfl, hTall, ?_, hn1, ?_, ?_⟩
  · intro σ hσ
    rw [hUeq σ]
    have hT0 : ∀ i j, Tn 0 i j ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖cn 0‖ := by
      rw [hcn 0]; exact hTmem 0
    have hP0 : isSenOperatorAtRadius₃ Y ‖cn 0‖ H0 (leafModuleMatrix US) (Tn 0) := by rw [hcn 0]; exact hpin 0
    have ha1 : aS 1 = 1 := by
      ext i j
      show latticeActionMatrixEntry p act 1 (Fin.cast hg i) (Fin.cast hg j) = _
      rw [latticeActionMatrix_one act hHT.1]
      exact reindexedMatrixFun_one (finCongr hg.symm) i j
    exact leafModuleMatrix_mul_map_act (D 0) (hrad 0) ha ha1 hUcoc hB.2.2.1 hsF hT0 hP0 σ hσ
  · intro n hn i j
    have h1 := hjt n hn (Tn 0 i j) fun r hr => hTall r hr i j
    refine h1.trans ?_
    rw [heq (n + k0)]
    refine (hTg (n + k0) i j).trans (le_of_eq ?_)
    push_cast
    ring_nf
  · intro n
    rw [hUeqF, heq n]
    exact hpin n

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
