import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Factorization.Normalization
namespace AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  MvPowerSeries Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

theorem exists_int_natCast_mul {z : ℂ_[p]} (k : ℕ) (hz : ∃ r : ℤ, z = r) : ∃ r : ℤ, (k : ℂ_[p]) * z = r := by
  obtain ⟨r, rfl⟩ := hz
  exact ⟨k * r, by push_cast; ring⟩

theorem factorisationProperty_of_cocycle_properties (hGR : GroupElementLinearTermRules p) (hPU : GroupRingSubstitutionRules p) (hPC : SubstitutionJointContinuity p) (hE : GroupRingEvaluationRules p) (hS : SenWeightRules p)
    (hL : IntegralLogarithmRules p) (hWc : WeightDetermination p) (hSu : CocycleSupportDecomposition p) (hI : IntegralWeightSums p) (hT : LinearTermTorsion p) : FactorisationProperty p := by
  intro hp hLT h n H a x c φ hn ⟨hA, hC, hc, hφ, hW, hZ⟩
  have hH := hA.1
  have ex : ∀ σ : padicInertiaSubgroup p, ∃ ν : padicIntMvPowerSeries p h, σ ∈ H → IsIntegralLogarithm p (c σ) ν ∧ 2 ≤ ν.order := fun σ => by
    by_cases hσ : σ ∈ H
    · obtain ⟨ν, hν⟩ := (hL hp h).1 (c σ) (hc.2.1 σ hσ)
      exact ⟨ν, fun _ => hν⟩
    · exact ⟨0, fun h => absurd h hσ⟩
  choose ν hν using ex
  obtain ⟨hνA, -, hνW⟩ := hWc hp h H a c ν hA hc fun σ hσ => (hν σ hσ).1
  let e0 : Fin n := ⟨0, by omega⟩
  let e1 : Fin n := ⟨1, by omega⟩
  let e2 : Fin n := ⟨2, by omega⟩
  have n01 : e0 ≠ e1 := by simp [e0, e1]
  have n02 : e0 ≠ e2 := by simp [e0, e2]
  have n12 : e1 ≠ e2 := by simp [e1, e2]
  obtain ⟨m, μ, νc, hμ, hνc, hEq⟩ := exists_normalized_cusp_decomposition hp hGR hPU hPC hE hS hSu hI hT hLT hn e0 hA hC hνA
    (fun σ hσ => (((hGR h).2.2.2.2.2 _).1 (hν σ hσ).2).2) hφ ((hνW _).1 hW) hZ
  obtain ⟨f, hf, hfL⟩ := (hL hp h).2.2.2.2.2.1 μ hμ
  have uf : isOrderTwoUnitLog f μ := ⟨((two_le_order_sub_one_iff hGR).1 hf).1, ((two_le_order_sub_one_iff hGR).1 hf).2, hfL⟩
  have I := fun ζ ζ' hζ => hI h n x φ hn hC.1 hφ hZ ζ ζ' hζ
  have t1 : ∀ {ζ : ℂ_[p]} {k : ℕ}, ζ ^ p ^ k = 1 → Tor p ![ζ, ζ] := fun {ζ k} hk =>
    ⟨k, fun i => by fin_cases i <;> exact hk⟩
  have A0 := (hνc e0).1
  have W0 := (hνc e0).2.1
  obtain ⟨J, hJ, uJ⟩ := exists_isIntegralWeightUnitCocycle hp hGR hPU hL hWc hH
    (isAugmentationAddCocycle_add hPU (isAugmentationAddCocycle_add hPU (isAugmentationAddCocycle_push hPU hPC (Matrix.of ![![1, 0]]) A0)
      (isAugmentationAddCocycle_push hPU hPC (Matrix.of ![![0, 1]]) A0)) (isAugmentationAddCocycle_push hPU hPC (Matrix.of ![![-1, -1]]) A0))
    (fun σ _ => by
      rw [lin_map_add, lin_map_add, lin_push_of_rules hPU, lin_push_of_rules hPU, lin_push_of_rules hPU]
      funext i
      fin_cases i <;> simp)
    (hasCocycleWeights_add hp hE hS (hasCocycleWeights_add hp hE hS (hasCocycleWeights_push hGR hE ![![1, 0]] W0)
      (hasCocycleWeights_push hGR hE ![![0, 1]] W0)) (hasCocycleWeights_push hGR hE ![![-1, -1]] W0))
    (fun ξ hξ => by
      have a0 : (![1, 0] : Fin 2 → ℤ_[p]) = Pi.single 0 1 := by funext i; fin_cases i <;> simp
      have a1 : (![0, 1] : Fin 2 → ℤ_[p]) = Pi.single 1 1 := by funext i; fin_cases i <;> simp
      have a2 : (![-1, -1] : Fin 2 → ℤ_[p]) = -(Pi.single 0 1 + Pi.single 1 1) := by
        funext i; fin_cases i <;> simp
      simp only [Matrix.cons_val_zero, a0, a1, a2, ev_grp_neg hGR hE hξ, ev_grp_add hGR hE hξ, ev_grp_single hGR hE hξ,
        ← mul_add]
      refine exists_int_natCast_mul _ ?_
      obtain ⟨k, hk⟩ := hξ
      have hk2 : ((ξ 0 * ξ 1)⁻¹) ^ p ^ k = 1 := by rw [inv_pow, mul_pow, hk, hk, mul_one, inv_one]
      obtain ⟨r1, h1⟩ := (I (ξ 0) (ξ 1) ⟨k, fun i => by fin_cases i <;> exact hk _⟩ e0 e1).2.1 e2 n01 n02 n12
      obtain ⟨r2, h2⟩ := (I _ _ (t1 (hk 1)) e0 e1).2.2
      obtain ⟨r3, h3⟩ := (I _ _ (t1 hk2) e0 e2).2.2
      exact ⟨r1 + r2 + r3, by push_cast; linear_combination h1 + h2 + h3⟩)
  obtain ⟨O, hO, uO⟩ := exists_isIntegralWeightUnitCocycle hp hGR hPU hL hWc hH
    (isAugmentationAddCocycle_add hPU A0 (isAugmentationAddCocycle_push hPU hPC (Matrix.of ![![-1]]) A0))
    (fun σ _ => by
      rw [lin_map_add, lin_push_of_rules hPU]
      funext i
      fin_cases i
      simp)
    (hasCocycleWeights_add hp hE hS W0 (hasCocycleWeights_push hGR hE ![![-1]] W0))
    (fun ξ hξ => by
      have a2 : (![-1] : Fin 1 → ℤ_[p]) = -(Pi.single 0 1) := by funext i; fin_cases i; simp
      simp only [Matrix.cons_val_zero, a2, ev_grp_neg hGR hE hξ, ev_grp_single hGR hE hξ, ← mul_add]
      refine exists_int_natCast_mul _ ?_
      obtain ⟨k, hk⟩ := hξ
      have hk2 : ((ξ 0)⁻¹) ^ p ^ k = 1 := by rw [inv_pow, hk, inv_one]
      obtain ⟨r1, h1⟩ := (I _ _ (t1 (hk 0)) e0 e1).1 n01
      obtain ⟨r2, h2⟩ := (I _ _ (t1 hk2) e0 e1).2.2
      exact ⟨r1 + r2, by push_cast; linear_combination h1 + h2⟩)
  have exO := fun e => exists_isIntegralWeightUnitCocycle hp hGR hPU hL hWc hH (isAugmentationAddCocycle_sub hPU (hνc e).1 A0)
    (fun σ hσ => by rw [lin_map_sub, (hνc e).2.2 σ hσ, sub_self])
    (hasCocycleWeights_sub hp hE hS (hνc e).2.1 W0)
    (fun ξ hξ => by
      simp only [← mul_sub]
      obtain ⟨k, hk⟩ := hξ
      exact exists_int_natCast_mul _ (I _ _ (t1 (hk 0)) e e0).2.2)
  choose Oc hOc uOc using exO
  refine ⟨m, f, νc e0, J, O, Oc, hf, hJ, hO, hOc, A0, fun σ hσ => ⟨⟨(uJ σ hσ).2.2, (uO σ hσ).2.2⟩, ?_⟩⟩
  have u1 := isOrderTwoUnitLog_mul hp hGR hL uf (isOrderTwoUnitLog_prod hp hGR hL
    (Finset.univ.filter fun i : Fin n => 2 ≤ i.val ∧ i.val + 1 < n) _ _
    fun i _ => isOrderTwoUnitLog_push hp hPU hL ![ps p x i] (uO σ hσ))
  have u2 := isOrderTwoUnitLog_mul hp hGR hL (isOrderTwoUnitLog_mul hp hGR hL (isOrderTwoUnitLog_push hp hPU hL (a σ) uf) (isOrderTwoUnitLog_prod hp hGR hL
    (Finset.univ.filter fun i : Fin n => 1 ≤ i.val ∧ i.val + 1 < n) _ _
    fun i _ => isOrderTwoUnitLog_push hp hPU hL ![ps p x i, x i] (uJ σ hσ)))
    (isOrderTwoUnitLog_prod hp hGR hL Finset.univ _ _ fun e _ => isOrderTwoUnitLog_push hp hPU hL ![x e] (uOc e σ hσ))
  have c1 : constantCoeff (c σ ^ p ^ m) = 1 := by rw [map_pow, hc.2.1 σ hσ, one_pow]
  have g1 := (hGR h).2.2.1 (lin p (c σ ^ p ^ m))
  rw [mul_assoc, mul_assoc (grp p _), mul_assoc (grp p _)]
  have L1 := (hL hp h).2.2.1 _ _ _ _ c1 u1.1 (isIntegralLogarithm_pow hp hGR hL (hc.2.1 σ hσ) (hν σ hσ).1 (p ^ m)) u1.2.2
  have L2 := (hL hp h).2.2.1 _ _ _ _ g1.1 u2.1 ((hL hp h).2.2.2.1 _) u2.2.2
  refine (hL hp h).2.2.2.2.2.2.1 _ _ _ (by rw [map_mul, c1, u1.1, mul_one]) (by rw [map_mul, g1.1, u2.1, mul_one])
    ?_ L1 ?_
  · rw [(hGR h).2.2.2.2.1, (hGR h).2.2.2.2.1 (grp p _), u1.1, u1.2.1, u2.1, u2.2.1, g1.2]
    simp
  · convert L2 using 1
    have T := telescoping_sum_partialSums_eq hn (fun z => push p ![z] (νc e0 σ)) x hC.1.1
    have eJ : ∀ u v : Fin h → ℤ_[p], push p ![u, v] (push p (Matrix.of ![![1, 0]]) (νc e0 σ) +
        push p (Matrix.of ![![0, 1]]) (νc e0 σ) + push p (Matrix.of ![![-1, -1]]) (νc e0 σ)) = _ :=
      fun u v => push_pair_three_term_sum hPU u v _
    have eO : ∀ u : Fin h → ℤ_[p], push p ![u] (νc e0 σ + push p (Matrix.of ![![-1]]) (νc e0 σ)) = _ :=
      fun u => push_add_push_neg_one hPU u _
    simp only [eJ, eO, push_sub_of_rules hPU, Finset.sum_sub_distrib, hEq σ hσ]
    rw [← T]
    abel
end
end AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization
