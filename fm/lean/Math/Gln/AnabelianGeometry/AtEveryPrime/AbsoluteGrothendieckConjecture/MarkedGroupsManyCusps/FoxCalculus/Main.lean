import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.FoxCalculus.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorKernelDimension.FreeBasis


namespace AbsoluteGrothendieck.MagnusFoxCusps.FoxCalculus
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps MvPowerSeries Matrix Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem existsFoxData_of_surfaceGeneratorsFreeBasis_atEveryPrime (hPicZeroTorsionFree : AbsoluteGrothendieck.MagnusFoxCusps.Top.SurfaceGeneratorsFreeBasisAtEveryPrime p) : ExistsFoxDataAtEveryPrime p := by
  intro H0 V _ _ _ _ _ _ ρ g m α β x e hP
  have hg := hPicZeroTorsionFree H0 V ρ g m α β x e hP
  obtain ⟨-, hH0, hF1, hM, hAct, hMk, he, he1, hρx, -, -⟩ := hP
  have hK : actionPreservesSubgroup p ρ H0 (⊤ : Subgroup V) := fun _ _ _ =>
    iff_of_true (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hV : IsOpen ((⊤ : Subgroup V) : Set V) := by
    rw [Subgroup.coe_top]; exact isOpen_univ
  refine ⟨H0, fa p hg hK, fU p hg hK, le_rfl, ⟨fmod p hg hK hH0 hAct hMk, fun σ hσ => ?_, ?_⟩,
    fun σ hσ => ?_⟩
  · refine ⟨fun i c => ?_, fun i j => ?_, fun i c => ?_, fun i j M c hMc => ?_,
      fun c => foxMatrix_mulVec_cusp_eigenvector p hg hK hMk ⟨σ, hσ⟩ c⟩
    · simp [fa, ab, cu]
    · rw [fU, Matrix.map_apply, k0_coeff, if_pos (fun c => by simp),
        foxMatrix_apply' hg hK σ hσ hσ, coeff_zero_foxDeriv]
      simp [fa, ab, abelianizationMatrix_apply' hg hK σ hσ hσ]
    · rw [foxMatrix_cusp_column p hg hK hMk ⟨σ, hσ⟩ c, if_neg (handle_index_ne_cusp_index i c)]
      simp
    · rw [fU, Matrix.map_apply, k0_coeff, if_neg (fun h => hMc (h c))]
  · refine ⟨foxRelationVector p g m, symplecticSign g, fun _ _ _ => 0, symplecticIndexSwap g, ?_, ?_, ?_, ?_, ?_,
      fun σ hσ => foxMatrix_mulVec_relation_eigenvector p hg hK hAct hMk hM e he he1 hρx ⟨σ, hσ⟩⟩
    · intro i
      unfold symplecticSign
      split_ifs <;> norm_num
    · intro c
      simp [foxRelationVector, cu]
    · intro i M c hMc
      induction i using Fin.addCases with
      | left i' =>
        have hne : M ≠ Finsupp.single (ab m (symplecticIndexSwap g i')) 1 := by
          intro h
          apply hMc
          rw [h, Finsupp.single_apply, if_neg (handle_index_ne_cusp_index _ _)]
        simp only [foxRelationVector, Fin.addCases_left]
        split_ifs
        · rw [map_neg, coeff_X, if_neg hne, neg_zero]
        · rw [coeff_X, if_neg hne]
      | right c' =>
        have hne : M ≠ 0 := by
          intro h
          apply hMc
          rw [h]
          rfl
        simp only [foxRelationVector, Fin.addCases_right]
        rw [coeff_one, if_neg hne]
    · intro k z hz i
      have hzn : ∀ j, ‖z j‖ < 1 := AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅.norm_lt_one_of_isTorsionPointOfLevel hz
      simp only [ZMod.val_zero, pow_zero, Finset.prod_const_one, mul_one]
      simp only [foxRelationVector, ab, Fin.addCases_left]
      unfold symplecticSign
      split_ifs
      · rw [← seriesEvalRingHom_apply p z hzn, map_neg, seriesEvalRingHom_apply, evalPadicIntSeries_X]
        ring
      · rw [evalPadicIntSeries_X]
        ring
    · intro i l
      show (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι (coeff (Finsupp.single (ab m l) 1) (foxRelationVector p g m (ab m i))) = _
      simp only [foxRelationVector, ab, Fin.addCases_left]
      unfold symplecticSign
      split_ifs <;> simp_all [coeff_X, Finsupp.single_left_inj, Fin.castAdd_inj]
  · refine ⟨fun ψ hψ hψx φ hφ j => ?_, fun μ hμ => ⟨fun l j => ?_, fun k l j => ?_⟩⟩
    · have hev := crossedHom_eq_sum_basis_evalPadicIntSeries p hF1 hV hg (padicFoxDerivative hg) (binomialAbelianization hg) (padicFoxDerivative_crossed hg)
        (padicFoxDerivative_gen hg) (binomialAbelianization_gen hg) (padicFoxDerivative_lc hg) (binomialAbelianization_lc hg) ψ hψ φ hφ
        (restrictedAutomorphism hK σ hσ (bs α β x j))
      have e1 : φ (restrictedAutomorphism hK σ hσ (bs α β x j)) =
          φ ⟨ρ σ (bs α β x j : V), Subgroup.mem_top _⟩ := rfl
      rw [← e1, hev]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hz : ∀ c, (fun k => (ψ (bs α β x k) : ℂ_[p]) - 1) (cu g c) = 0 := by
        intro c
        have hb : bs α β x (cu g c) = ⟨x c.castSucc, Subgroup.mem_top _⟩ := by
          simp [bs, cu]
        simp only [hb, hψx, Units.val_one, sub_self]
      rw [fU, Matrix.map_apply, k0_val p _ hz, foxMatrix_apply hg hK σ hσ]
    · obtain ⟨hμc, hμ0, hμm, hμg⟩ := hμ
      rw [fU, Matrix.map_apply, k0_coeff, if_pos (fun c => by simp), foxMatrix_apply hg hK σ hσ]
      exact coeff_zero_foxDerivative_eq_magnus hg μ hμc hμ0 hμm hμg _ l
    · obtain ⟨hμc, hμ0, hμm, hμg⟩ := hμ
      rw [fU, Matrix.map_apply, k0_coeff,
        if_pos (fun c => by rw [Finsupp.single_apply, if_neg (handle_index_ne_cusp_index k c)]),
        foxMatrix_apply hg hK σ hσ]
      exact coeff_single_foxDerivative_eq_magnus hg μ hμc hμ0 hμm hμg _ (ab m k) l

theorem existsFoxData_holds_atEveryPrime : ExistsFoxDataAtEveryPrime p := existsFoxData_of_surfaceGeneratorsFreeBasis_atEveryPrime p (AbsoluteGrothendieck.MagnusFoxCusps.ExistsTypeProjector.surface_generators_free_basis_atEveryPrime p)

end

end AbsoluteGrothendieck.MagnusFoxCusps.FoxCalculus
