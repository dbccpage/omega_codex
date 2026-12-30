import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.IntegralEigenvectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.GaussNormBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.EigenRelationStatement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo MvPowerSeries Matrix Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem hasSenDerivAt_scaledBasisCoords_self_atEveryPrime (hp2 : 2 ≤ p) {h R : ℕ} {H : Subgroup (padicInertiaSubgroup p)}
    {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}
    (hHo : IsOpen (H : Set (padicInertiaSubgroup p))) (k : ℕ) (v : Fin R → padicIntMvPowerSeries p h)
    (hv : ∀ σ ∈ H, U σ *ᵥ (fun j => galoisSubst p a σ (v j)) = fun i => inertiaCyclotomicCharVal p σ • v i) :
    hasSenDerivAt p H (rescaledActionMatrixAtEveryPrime p hp2 a U k) (scaledBasisCoords p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) v)
      (scaledBasisCoords p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) v) := by
  have hp3 : 2 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hc : sharpRootEpsilonSubOneAtEveryPrime p hp2 k ≠ 0 := sharpRootEpsilonSubOne_ne_atEveryPrime p hp3 k
  have hn : ‖sharpRootEpsilonSubOneAtEveryPrime p hp2 k‖ = torsionPointRadius p k := sharpRootEpsilonSubOne_norm_atEveryPrime p hp3 k
  have hc1 : ‖sharpRootEpsilonSubOneAtEveryPrime p hp2 k‖ < 1 := hn ▸ rho_radius_lt_one p k
  have hrho : ∀ σ ∈ H, semilinearMatrixAction p (rescaledActionMatrixAtEveryPrime p hp2 a U k) σ (scaledBasisCoords p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) v) =
      cyclotomicCharCp p σ • scaledBasisCoords p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) v :=
    fun σ hσ => semilinearMatrixAction_scaledBasisCoords_eq_smul p a U hc v σ (hv σ hσ)
  refine ⟨scaledBasisCoords_c0 p hc1 v, H, hHo, le_rfl, fun σ hσ h1 => ?_, ?_⟩
  · rw [hrho σ hσ]
    have : cyclotomicCharCp p σ = 1 := by
      unfold cyclotomicCharCp
      rw [h1]
      simp
    rw [this, one_smul]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    obtain ⟨hσH, hσ1⟩ := hσ
    have hne : cyclotomicCharCp p σ - 1 ≠ 0 := by
      intro h0
      apply hσ1
      rw [← AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.chi_eq_one_iff_inertiaCyclotomicChar]
      rw [← AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.iota_chi_sub_one] at h0
      have := AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm (p := p) (inertiaCyclotomicCharVal p σ - 1)
      rw [h0, norm_zero] at this
      exact sub_eq_zero.1 (norm_eq_zero.1 this.symm)
    rw [hrho σ hσH]
    have e0 : (fun i => (cyclotomicCharCp p σ - 1)⁻¹ *
        ((cyclotomicCharCp p σ • scaledBasisCoords p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) v) i - scaledBasisCoords p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) v i) -
          scaledBasisCoords p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) v i) = 0 := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      field_simp
      ring
    rw [e0]
    simp [vectorSupNorm]

theorem one_sub_senMatrix_eigenvector_of_leibniz_atEveryPrime : eigenvectorRelationOfLeibnizAtEveryPrime p := by
  intro hp2 h R H a U hMod k Th hIsMat hDer P hL v hv
  have hp3 : 2 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hc : sharpRootEpsilonSubOneAtEveryPrime p hp2 k ≠ 0 := sharpRootEpsilonSubOne_ne_atEveryPrime p hp3 k
  have hn : ‖sharpRootEpsilonSubOneAtEveryPrime p hp2 k‖ = torsionPointRadius p k := sharpRootEpsilonSubOne_norm_atEveryPrime p hp3 k
  have hc1 : ‖sharpRootEpsilonSubOneAtEveryPrime p hp2 k‖ < 1 := hn ▸ rho_radius_lt_one p k
  set c := sharpRootEpsilonSubOneAtEveryPrime p hp2 k with hcdef
  have hu0 : tendstoZeroCofinite p (scaledBasisCoords p c v) := scaledBasisCoords_c0 p hc1 v
  have hThu : infiniteMatrixMulVec p Th (scaledBasisCoords p c v) = scaledBasisCoords p c v :=
    (hDer.1 _ _ hu0 (hasSenDerivAt_scaledBasisCoords_self_atEveryPrime p hp2 hMod.1 k v hv)).symm
  have hf0 : ∀ j, tendstoZeroCofinite p (scaledEntryCoords p c v j) := by
    intro j
    have hinj : Function.Injective (fun x : Fin 1 × (Fin h →₀ ℕ) => ((j, x.2) : Fin R × (Fin h →₀ ℕ))) :=
      fun x y hxy => Prod.ext (Subsingleton.elim _ _) (by have e := congrArg Prod.snd hxy; exact e)
    exact hu0.comp hinj.tendsto_cofinite
  have he0 : ∀ j : Fin R, tendstoZeroCofinite p (scaledBasisVector p (h := h) j) := by
    intro j
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_cofinite_ne ((j, 0) : Fin R × (Fin h →₀ ℕ))] with x hx
    simp [scaledBasisVector, hx]
  have hw0 : ∀ j, tendstoZeroCofinite p (scaledComponentCoords p c v j) := by
    intro j
    unfold tendstoZeroCofinite
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.1 hu0)
    unfold scaledComponentCoords
    split_ifs <;> simp
  have hsum : scaledBasisCoords p c v = ∑ j, scaledComponentCoords p c v j := by
    funext x
    rw [Finset.sum_apply]
    simp [scaledComponentCoords]
  have hde : ∀ (j i : Fin R), sequenceToTateSeries c (scaledBasisVector p (h := h) j) i = if i = j then 1 else 0 := by
    intro j i
    ext M
    rw [sequenceToTateSeries_coeff]
    by_cases hij : i = j
    · subst hij
      by_cases hM : M = 0
      · subst hM
        simp [scaledBasisVector]
      · simp [scaledBasisVector, hM, coeff_one]
    · simp [scaledBasisVector, hij]
  have hfj : ∀ j, sequenceToTateSeries c (scaledEntryCoords p c v j) 0 = seriesToPadicComplex p (v j) := by
    intro j
    ext M
    rw [sequenceToTateSeries_coeff]
    show scaledBasisCoords p c v (j, M) * _ = _
    unfold scaledBasisCoords
    rw [mul_inv_cancel_right₀ (pow_ne_zero _ hc)]
    rfl
  have hdw : ∀ j, sequenceToTateSeries c (scaledComponentCoords p c v j) =
      fun i => sequenceToTateSeries c (scaledEntryCoords p c v j) 0 * sequenceToTateSeries c (scaledBasisVector p (h := h) j) i := by
    intro j
    funext i
    rw [hde]
    ext M
    by_cases hij : i = j
    · subst hij
      simp only [if_true, mul_one, sequenceToTateSeries_coeff, scaledComponentCoords, scaledEntryCoords]
    · simp only [hij, if_false, mul_zero, map_zero, sequenceToTateSeries_coeff, scaledComponentCoords, zero_mul]
  have hTe : ∀ (j i : Fin R), sequenceToTateSeries c (infiniteMatrixMulVec p Th (scaledBasisVector p (h := h) j)) i =
      senMatrixSeries p c Th i j := by
    intro j i
    ext M
    rw [senMatrixSeries_eq, sequenceToTateSeries_coeff, sequenceToTateSeries_coeff]
    congr 1
    unfold infiniteMatrixMulVec
    rw [tsum_eq_single ((j, 0) : Fin R × (Fin h →₀ ℕ)) (fun y hy => by simp [scaledBasisVector, hy])]
    simp [scaledBasisVector]
  have hterm : ∀ (j i : Fin R), sequenceToTateSeries c (infiniteMatrixMulVec p Th (scaledComponentCoords p c v j)) i =
      (if i = j then logDerivation p P (seriesToPadicComplex p (v j)) else 0) +
        senMatrixSeries p c Th i j * seriesToPadicComplex p (v j) := by
    intro j i
    rw [hL (scaledEntryCoords p c v j) (scaledBasisVector p j) (scaledComponentCoords p c v j) (hf0 j) (he0 j) (hw0 j) (hdw j)]
    dsimp only
    rw [hde j i, hTe j i, hfj j]
    split_ifs <;> ring
  have hdu : ∀ i, sequenceToTateSeries c (scaledBasisCoords p c v) i = seriesToPadicComplex p (v i) := by
    intro i
    rw [sequenceToTateSeries_scaledBasisCoords p hc v]
    ext M
    rw [coeff_map]
    rfl
  have key : ∀ i, seriesToPadicComplex p (v i) =
      logDerivation p P (seriesToPadicComplex p (v i)) + ∑ j, senMatrixSeries p c Th i j * seriesToPadicComplex p (v j) := by
    intro i
    rw [← hdu i]
    conv_lhs => rw [← hThu, hsum, AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.op_app_sum hIsMat _ (fun j _ => hw0 j),
      sequenceToTateSeries_sum]
    rw [Finset.sum_apply, hdu i]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  funext i
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  simp only [Matrix.mulVec, dotProduct]
  linear_combination key i

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
