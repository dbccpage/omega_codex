import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.FirstOrderJet

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem three_le_prime_of_ne_two (hp2 : p ≠ 2) : 3 ≤ p := by
  have := (Fact.out : p.Prime).two_le
  omega

theorem hasSenDerivAt_firstJetMap (hp2 : p ≠ 2) {h R : ℕ} (hR : 0 < R) {H : Subgroup (padicInertiaSubgroup p)}
    {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}
    (hM : isSemilinearModuleData p H a U) (n : ℕ) {u w : Fin R × (Fin h →₀ ℕ) → ℂ_[p]} (hu : tendstoZeroCofinite p u)
    (hd : hasSenDerivAt p H (rescaledActionMatrix p hp2 a U n) u w) :
    hasSenDerivAt p H (firstJetAction a U) (firstJetMap (sharpRootEpsilonSubOne p hp2 n) u)
      (firstJetMap (sharpRootEpsilonSubOne p hp2 n) w) := by
  have hp3 := three_le_prime_of_ne_two hp2
  have hne : Nonempty (Fin R × (Fin h →₀ ℕ)) := ⟨(⟨0, hR⟩, 0)⟩
  have hc : sharpRootEpsilonSubOne p hp2 n ≠ 0 := sharpRootEpsilonSubOne_ne p hp3 n
  have hcoc : isIntegralContinuousCocycle p H (rescaledActionMatrix p hp2 a U n) := isIntegralContinuousCocycle_rescaledActionMatrix p hp3 hM n
  obtain ⟨hw, Hv, hHvo, hHvH, hfx, ht⟩ := hd
  have hrho : ∀ σ ∈ H, tendstoZeroCofinite p (semilinearMatrixAction p (rescaledActionMatrix p hp2 a U n) σ u) := fun σ hσ =>
    (op_app_c0 (hcoc.1 σ hσ).1 (tendstoZeroCofinite_smul σ hu)).1
  have hE : ∀ σ, firstJetMap (sharpRootEpsilonSubOne p hp2 n) (semilinearMatrixAction p (rescaledActionMatrix p hp2 a U n) σ u) =
      semilinearMatrixAction p (firstJetAction a U) σ (firstJetMap (sharpRootEpsilonSubOne p hp2 n) u) :=
    fun σ => firstJetMap_rho hp2 a U n hc σ u
  refine ⟨c0_fin _, Hv, hHvo, hHvH, ?_, ?_⟩
  · intro σ hσ hχ
    rw [← hE σ, hfx σ hσ hχ]
  · have hK : 0 ≤ 1 + ‖sharpRootEpsilonSubOne p hp2 n‖⁻¹ := by positivity
    have ht' := ht.const_mul (1 + ‖sharpRootEpsilonSubOne p hp2 n‖⁻¹)
    rw [mul_zero] at ht'
    refine squeeze_zero' (Eventually.of_forall fun σ => op_vnorm_nonneg _) ?_ ht'
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hr := hrho σ (hHvH hσ.1)
    have hq0 : tendstoZeroCofinite p ((cyclotomicCharCp p σ - 1)⁻¹ •
        (semilinearMatrixAction p (rescaledActionMatrix p hp2 a U n) σ u - u) - w) :=
      op_c0_sub (op_c0_smul _ (op_c0_sub hr hu)) hw
    have e : (fun b => (cyclotomicCharCp p σ - 1)⁻¹ *
        (semilinearMatrixAction p (rescaledActionMatrix p hp2 a U n) σ u b - u b) - w b) =
        (cyclotomicCharCp p σ - 1)⁻¹ • (semilinearMatrixAction p (rescaledActionMatrix p hp2 a U n) σ u - u) - w := by
      funext b
      simp [smul_eq_mul]
    have hq : (fun i => (cyclotomicCharCp p σ - 1)⁻¹ *
        (semilinearMatrixAction p (firstJetAction a U) σ (firstJetMap (sharpRootEpsilonSubOne p hp2 n) u) i -
          firstJetMap (sharpRootEpsilonSubOne p hp2 n) u i) - firstJetMap (sharpRootEpsilonSubOne p hp2 n) w i) =
        firstJetMap (sharpRootEpsilonSubOne p hp2 n) ((cyclotomicCharCp p σ - 1)⁻¹ •
          (semilinearMatrixAction p (rescaledActionMatrix p hp2 a U n) σ u - u) - w) := by
      rw [map_sub, map_smul, map_sub, hE σ]
      funext i
      simp [smul_eq_mul]
    rw [hq, e]
    exact op_vnorm_le (mul_nonneg hK (op_vnorm_nonneg _))
      fun i => firstJetMap_le _ hq0 i

theorem exists_matrix_senDeriv_firstJetAction (hp2 : p ≠ 2) {h R : ℕ} (hR : 0 < R) {H : Subgroup (padicInertiaSubgroup p)}
    {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}
    (hM : isSemilinearModuleData p H a U) (n : ℕ)
    (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p])
    (hD : isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U n) Th) :
    ∃ Θ : Fin (R * (h + 1)) → Fin (R * (h + 1)) → ℂ_[p],
      ∀ x y, hasSenDerivAt p H (firstJetAction a U) x y → y = infiniteMatrixMulVec p Θ x := by
  have hp3 := three_le_prime_of_ne_two hp2
  have hc : sharpRootEpsilonSubOne p hp2 n ≠ 0 := sharpRootEpsilonSubOne_ne p hp3 n
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, 1 + ‖sharpRootEpsilonSubOne p hp2 n‖⁻¹ = K := ⟨_, rfl⟩
  have hK : 0 < K := by rw [← hKd]; positivity
  have hJle : ∀ v : Fin R × (Fin h →₀ ℕ) → ℂ_[p], tendstoZeroCofinite p v → ∀ i,
      ‖firstJetMap (sharpRootEpsilonSubOne p hp2 n) v i‖ ≤ K * vectorSupNorm p v := by
    intro v hv i
    rw [← hKd]
    exact firstJetMap_le _ hv i
  let S : Set (Fin (R * (h + 1)) → ℂ_[p]) := {y | ∃ u, tendstoZeroCofinite p u ∧
    (∃ w, hasSenDerivAt p H (rescaledActionMatrix p hp2 a U n) u w) ∧ y = firstJetMap (sharpRootEpsilonSubOne p hp2 n) u}
  have hspan : Submodule.span ℂ_[p] S = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have hcl : IsClosed (Submodule.span ℂ_[p] S : Set (Fin (R * (h + 1)) → ℂ_[p])) :=
      Submodule.closed_of_finiteDimensional _
    rw [← SetLike.mem_coe, ← hcl.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, b, u, hu, hlt⟩ := hD.2 (firstJetLift (sharpRootEpsilonSubOne p hp2 n) y)
      (firstJetLift_c0 _ y) (ε / K) (div_pos hε hK)
    have hC0s : ∀ l ∈ (Finset.univ : Finset (Fin k)), tendstoZeroCofinite p (b l • u l) :=
      fun l _ => op_c0_smul _ (hu l).1
    refine ⟨∑ l, b l • firstJetMap (sharpRootEpsilonSubOne p hp2 n) (u l), Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨u l, (hu l).1, (hu l).2, rfl⟩), ?_⟩
    rw [dist_eq_norm]
    have hd0 := op_c0_sub (firstJetLift_c0 (sharpRootEpsilonSubOne p hp2 n) y) (op_c0_sum _ hC0s)
    have e : y - ∑ l, b l • firstJetMap (sharpRootEpsilonSubOne p hp2 n) (u l) =
        firstJetMap (sharpRootEpsilonSubOne p hp2 n) (firstJetLift (sharpRootEpsilonSubOne p hp2 n) y - ∑ l, b l • u l) := by
      rw [map_sub, map_sum, firstJetMap_lift hc]
      simp only [map_smul]
    rw [e]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg
      (mul_nonneg hK.le (op_vnorm_nonneg _))).2 fun i => hJle _ hd0 i) ?_
    calc K * vectorSupNorm p (firstJetLift (sharpRootEpsilonSubOne p hp2 n) y - ∑ l, b l • u l)
        < K * (ε / K) := mul_lt_mul_of_pos_left hlt hK
      _ = ε := by field_simp
  obtain ⟨bS, hbS, hbspan, hbli⟩ := exists_linearIndependent ℂ_[p] S
  have hbtop : ⊤ ≤ Submodule.span ℂ_[p]
      (Set.range ((↑) : bS → Fin (R * (h + 1)) → ℂ_[p])) := by
    rw [Subtype.range_coe, hbspan, hspan]
  let B := Module.Basis.mk hbli hbtop
  let eqv : bS ≃ Fin (R * (h + 1)) := B.indexEquiv (Pi.basisFun ℂ_[p] (Fin (R * (h + 1))))
  let B' := B.reindex eqv
  have hB' : ∀ l, B' l = ((eqv.symm l : bS) : Fin (R * (h + 1)) → ℂ_[p]) := fun l => by
    simp only [B', B, Module.Basis.reindex_apply, Module.Basis.mk_apply]
  have hmem : ∀ l, ∃ uu, tendstoZeroCofinite p uu ∧ (∃ w, hasSenDerivAt p H (rescaledActionMatrix p hp2 a U n) uu w) ∧
      B' l = firstJetMap (sharpRootEpsilonSubOne p hp2 n) uu := fun l => by
    rw [hB']
    exact hbS (eqv.symm l).2
  choose u hu0 hud huE using hmem
  let L : (Fin (R * (h + 1)) → ℂ_[p]) →ₗ[ℂ_[p]] (Fin (R * (h + 1)) → ℂ_[p]) :=
    B'.constr ℂ_[p] fun l => firstJetMap (sharpRootEpsilonSubOne p hp2 n) (infiniteMatrixMulVec p Th (u l))
  let Θ : Fin (R * (h + 1)) → Fin (R * (h + 1)) → ℂ_[p] := fun i j => LinearMap.toMatrix' L i j
  have hL : ∀ y, infiniteMatrixMulVec p Θ y = L y := by
    intro y
    rw [app_fin, ← LinearMap.toMatrix'_mulVec L y]
    funext i
    simp [Θ, Matrix.mulVec, dotProduct]
  have hLB : ∀ l, L (B' l) = firstJetMap (sharpRootEpsilonSubOne p hp2 n) (infiniteMatrixMulVec p Th (u l)) := fun l =>
    B'.constr_basis ℂ_[p] _ l
  have hu'd : ∀ l, hasSenDerivAt p H (firstJetAction a U) (B' l) (infiniteMatrixMulVec p Θ (B' l)) := by
    intro l
    obtain ⟨w, hw⟩ := hud l
    have hw' := hD.1 _ _ (hu0 l) hw
    rw [hL, hLB, huE l, ← hw']
    exact hasSenDerivAt_firstJetMap hp2 hR hM n (hu0 l) hw
  exact ⟨Θ, finite_rank_sen_holds p hp3 (R * (h + 1)) H (firstJetAction a U) Θ (⇑B') hM.1 B'.linearIndependent hu'd⟩

theorem firstJetMap_infiniteMatrixMulVec (hp2 : p ≠ 2) {h R : ℕ} (hR : 0 < R) {H : Subgroup (padicInertiaSubgroup p)}
    {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}
    (hM : isSemilinearModuleData p H a U) (Θ : Fin (R * (h + 1)) → Fin (R * (h + 1)) → ℂ_[p])
    (hΘ : ∀ x y, hasSenDerivAt p H (firstJetAction a U) x y → y = infiniteMatrixMulVec p Θ x) (n : ℕ)
    (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]) (hTh : isNullColMatrix Th)
    (hD : isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U n) Th)
    (v : Fin R × (Fin h →₀ ℕ) → ℂ_[p]) (hv : tendstoZeroCofinite p v) :
    firstJetMap (sharpRootEpsilonSubOne p hp2 n) (infiniteMatrixMulVec p Th v) =
      infiniteMatrixMulVec p Θ (firstJetMap (sharpRootEpsilonSubOne p hp2 n) v) := by
  have hne : Nonempty (Fin R × (Fin h →₀ ℕ)) := ⟨(⟨0, hR⟩, 0)⟩
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, 1 + ‖sharpRootEpsilonSubOne p hp2 n‖⁻¹ = K := ⟨_, rfl⟩
  have hK : 0 < K := by rw [← hKd]; positivity
  have hJle : ∀ v : Fin R × (Fin h →₀ ℕ) → ℂ_[p], tendstoZeroCofinite p v → ∀ i,
      ‖firstJetMap (sharpRootEpsilonSubOne p hp2 n) v i‖ ≤ K * vectorSupNorm p v := by
    intro v hv i
    rw [← hKd]
    exact firstJetMap_le _ hv i
  let J := firstJetMap (h := h) (R := R) (sharpRootEpsilonSubOne p hp2 n)
  let L : (Fin (R * (h + 1)) → ℂ_[p]) →ₗ[ℂ_[p]] (Fin (R * (h + 1)) → ℂ_[p]) :=
    Matrix.mulVecLin (Matrix.of Θ)
  have hL : ∀ y, infiniteMatrixMulVec p Θ y = L y := by
    intro y
    rw [app_fin]
    funext i
    simp [L, Matrix.mulVec, dotProduct]
  have hC : ∀ uu, tendstoZeroCofinite p uu → (∃ w, hasSenDerivAt p H (rescaledActionMatrix p hp2 a U n) uu w) →
      J (infiniteMatrixMulVec p Th uu) = L (J uu) := by
    rintro uu huu ⟨w, hw⟩
    have hw' := hD.1 _ _ huu hw
    have := hΘ _ _ (hasSenDerivAt_firstJetMap hp2 hR hM n huu hw)
    rw [hw', hL] at this
    exact this
  show J (infiniteMatrixMulVec p Th v) = infiniteMatrixMulVec p Θ (J v)
  rw [hL]
  have hLc : Continuous L := LinearMap.continuous_of_finiteDimensional L
  refine eq_of_forall_dist_le fun ε hε => ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ0, hδ0, hδ⟩ := Metric.continuous_iff.1 hLc 0 (ε / 2) hε2
  have hT0 : 0 ≤ matrixSupNorm Th :=
    Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _
  have hK1 : 0 < K * (matrixSupNorm Th + 1) := mul_pos hK (by linarith)
  obtain ⟨k, b, uu, huu, hlt⟩ := hD.2 v hv (min (δ0 / K) (ε / 2 / (K * (matrixSupNorm Th + 1))))
    (lt_min (div_pos hδ0 hK) (div_pos hε2 hK1))
  have hC0s : ∀ l ∈ (Finset.univ : Finset (Fin k)), tendstoZeroCofinite p (b l • uu l) :=
    fun l _ => op_c0_smul _ (huu l).1
  have hs := op_c0_sum _ hC0s
  have hr := op_c0_sub hv hs
  have hThr := op_app_c0 hTh hr
  have hsE : J (infiniteMatrixMulVec p Th (∑ l, b l • uu l)) = L (J (∑ l, b l • uu l)) := by
    rw [op_app_sum hTh _ hC0s, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [op_app_smul, map_smul, map_smul, map_smul, hC _ (huu l).1 (huu l).2]
  have e : J (infiniteMatrixMulVec p Th v) - L (J v) =
      J (infiniteMatrixMulVec p Th (v - ∑ l, b l • uu l)) - L (J (v - ∑ l, b l • uu l)) := by
    rw [op_app_sub hTh hv hs, map_sub, map_sub, map_sub, hsE]
    abel
  rw [dist_eq_norm, e]
  have hvr : vectorSupNorm p (v - ∑ l, b l • uu l) <
      min (δ0 / K) (ε / 2 / (K * (matrixSupNorm Th + 1))) := hlt
  have hv0 := op_vnorm_nonneg (v - ∑ l, b l • uu l)
  have h1 : ‖J (infiniteMatrixMulVec p Th (v - ∑ l, b l • uu l))‖ ≤ ε / 2 := by
    refine (pi_norm_le_iff_of_nonneg hε2.le).2 fun i => (hJle _ hThr.1 i).trans ?_
    have hlt2 : vectorSupNorm p (v - ∑ l, b l • uu l) < ε / 2 / (K * (matrixSupNorm Th + 1)) :=
      lt_of_lt_of_le hvr (min_le_right _ _)
    calc K * vectorSupNorm p (infiniteMatrixMulVec p Th (v - ∑ l, b l • uu l))
        ≤ K * (matrixSupNorm Th * vectorSupNorm p (v - ∑ l, b l • uu l)) :=
          mul_le_mul_of_nonneg_left hThr.2 hK.le
      _ ≤ K * (matrixSupNorm Th + 1) * vectorSupNorm p (v - ∑ l, b l • uu l) := by
          nlinarith [mul_nonneg hK.le hv0]
      _ ≤ K * (matrixSupNorm Th + 1) * (ε / 2 / (K * (matrixSupNorm Th + 1))) :=
          mul_le_mul_of_nonneg_left hlt2.le hK1.le
      _ = ε / 2 := by field_simp
  have h2 : ‖L (J (v - ∑ l, b l • uu l))‖ ≤ ε / 2 := by
    have hn : ‖J (v - ∑ l, b l • uu l)‖ < δ0 := by
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (mul_nonneg hK.le hv0)).2
        fun i => hJle _ hr i) ?_
      have hlt1 : vectorSupNorm p (v - ∑ l, b l • uu l) < δ0 / K :=
        lt_of_lt_of_le hvr (min_le_left _ _)
      calc K * vectorSupNorm p (v - ∑ l, b l • uu l) < K * (δ0 / K) :=
            mul_lt_mul_of_pos_left hlt1 hK
        _ = δ0 := by field_simp
    have := hδ (J (v - ∑ l, b l • uu l)) (by rwa [dist_zero_right])
    rw [map_zero, dist_zero_right] at this
    exact this.le
  calc _ ≤ ‖J (infiniteMatrixMulVec p Th (v - ∑ l, b l • uu l))‖ + ‖L (J (v - ∑ l, b l • uu l))‖ :=
        norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := by ring


variable (p) in
theorem senJetIndependence_holds : senJetIndependence p := by
  intro H0 V _ _ _ _ _ _ g gen ρ e hp2 hHyp H a U hFox k Th hMk hDk m Th' hMm hDm
  have hR : 0 < g * 2 := by
    have := hHyp.2.1
    omega
  have hM : isSemilinearModuleData p H a U := hFox.2.2.1
  obtain ⟨Θ, hΘ⟩ := exists_matrix_senDeriv_firstJetAction hp2 hR hM k Th hDk
  have hcol : ∀ (j : Fin (g * 2)) (x : Fin ((g * 2) * (g * 2 + 1))),
      firstJetMap (sharpRootEpsilonSubOne p hp2 k) (fun y => Th y (j, 0)) x =
        firstJetMap (sharpRootEpsilonSubOne p hp2 m) (fun y => Th' y (j, 0)) x := by
    intro j x
    have hs : tendstoZeroCofinite p (Pi.single (j, (0 : Fin (g * 2) →₀ ℕ)) (1 : ℂ_[p])) :=
      op_c0_fin {(j, 0)} (Set.finite_singleton _) fun y hy => by
        rw [Set.mem_singleton_iff] at hy
        rw [Pi.single_apply, if_neg hy]
    have h1 := firstJetMap_infiniteMatrixMulVec hp2 hR hM Θ hΘ k Th hMk hDk _ hs
    have h2 := firstJetMap_infiniteMatrixMulVec hp2 hR hM Θ hΘ m Th' hMm hDm _ hs
    rw [infiniteMatrixMulVec_single] at h1 h2
    rw [h1, h2, firstJetMap_single (sharpRootEpsilonSubOne p hp2 k) (sharpRootEpsilonSubOne p hp2 m)]
  refine ⟨?_, fun l => ?_⟩
  · funext i j
    have := hcol j (finProdFinEquiv (i, 0))
    simpa [firstJetMap_apply, jetBasisIndex, jetMultiIndex_zero, senMatrixConstTerm] using this
  · funext i j
    have := hcol j (finProdFinEquiv (i, l.succ))
    simpa [firstJetMap_apply, jetBasisIndex, jetMultiIndex_succ, senMatrixLinearCoeff, div_eq_mul_inv] using this

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
