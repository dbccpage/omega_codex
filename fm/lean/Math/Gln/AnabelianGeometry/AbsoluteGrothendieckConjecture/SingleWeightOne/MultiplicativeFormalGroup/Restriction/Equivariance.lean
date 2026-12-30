import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.EquivarianceMatrix

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem sum_smul_multLeafLinMatrixInv_mul_intCoord (hM : IsUnit (multLeafLinMatrix S hgh).det) (σ : G) (j k : Fin S.g) :
    ∑ i, (σ • multLeafLinMatrixInv S hgh j i) * S.ι (multLeafIntCoord S hgh (S.act σ (multLeafBasisVec S hgh i)) k) =
      characterScaling S σ j * multLeafLinMatrixInv S hgh j k := by
  set f := MulSemiringAction.toRingHom G Cp σ with hf
  set A : Matrix (Fin S.g) (Fin S.g) Cp :=
    Matrix.of fun k i => S.ι (multLeafIntCoord S hgh (S.act σ (multLeafBasisVec S hgh i)) k) with hAdef
  set D := Matrix.diagonal (characterScaling S σ) with hD
  have hMN : multLeafLinMatrix S hgh * multLeafLinMatrixInv S hgh = 1 := Matrix.mul_nonsing_inv _ hM
  have hNM : multLeafLinMatrixInv S hgh * multLeafLinMatrix S hgh = 1 := Matrix.nonsing_inv_mul _ hM
  have hNMσ : (multLeafLinMatrixInv S hgh).map f * (multLeafLinMatrix S hgh).map f = 1 := by
    rw [← Matrix.map_mul, hNM, Matrix.map_one f (map_zero f) (map_one f)]
  have hA : A.transpose * multLeafLinMatrix S hgh = (multLeafLinMatrix S hgh).map f * D := by
    ext i j
    rw [hD, Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.map_apply, hAdef, Matrix.of_apply]
    rw [← lin_decomp S hgh _ (act_mem_lat_zero S σ _ (multLeafBasisVec_mem_lat_zero S hgh i)) j]
    induction j using Fin.cases with
    | zero =>
      rw [lin_act0]
      simp [characterScaling, multLeafLinMatrix, hf, mul_comm]
    | succ l =>
      rw [lin_actS]
      simp [characterScaling, multLeafLinMatrix, hf, Function.update_of_ne (Fin.succ_ne_zero l)]
  have key : (multLeafLinMatrixInv S hgh).map f * A.transpose = D * multLeafLinMatrixInv S hgh := by
    calc (multLeafLinMatrixInv S hgh).map f * A.transpose
        = (multLeafLinMatrixInv S hgh).map f * A.transpose * (multLeafLinMatrix S hgh * multLeafLinMatrixInv S hgh) := by
          rw [hMN, Matrix.mul_one]
      _ = (multLeafLinMatrixInv S hgh).map f * (A.transpose * multLeafLinMatrix S hgh) * multLeafLinMatrixInv S hgh := by
          simp only [Matrix.mul_assoc]
      _ = ((multLeafLinMatrixInv S hgh).map f * (multLeafLinMatrix S hgh).map f) * D * multLeafLinMatrixInv S hgh := by
          rw [hA]; simp only [Matrix.mul_assoc]
      _ = D * multLeafLinMatrixInv S hgh := by rw [hNMσ, Matrix.one_mul]
  have := congrFun (congrFun key j) k
  rw [Matrix.mul_apply, hD, Matrix.diagonal_mul] at this
  simpa [Matrix.map_apply, Matrix.transpose_apply, hAdef, hf, Matrix.of_apply] using this

theorem multLeafAct_C (σ : G) (c : Cp) : multLeafAct S hgh σ (C c) = C (σ • c) := by
  rw [multLeafAct, powerSeriesCoeffAction, map_C, subst_C]
  rfl

theorem multLeafAct_multLeafLogCoord (hM : IsUnit (multLeafLinMatrix S hgh).det) (σ : G) (j : Fin S.g) :
    multLeafAct S hgh σ (multLeafLogCoord S hgh j) = C (characterScaling S σ j) * multLeafLogCoord S hgh j := by
  rw [multLeafAct_eq_seriesActionRingHom, multLeafLogCoord, map_sum]
  simp_rw [map_mul, ← multLeafAct_eq_seriesActionRingHom, multLeafAct_C, act_log, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [← mul_assoc, ← map_mul]
  rw [← Finset.sum_mul, ← map_sum, sum_smul_multLeafLinMatrixInv_mul_intCoord S hgh hM σ j k]

theorem act_subst_sig (hM : IsUnit (multLeafLinMatrix S hgh).det) (σ : G) (n : ℕ) (F : S.PS) :
    multLeafAct S hgh σ (subst (scaledLogFamily S hgh n) F) =
      subst (scaledLogFamily S hgh n) (S.semilinearActPowerSeries σ F) := by
  rw [multLeafAct, powerSeriesCoeffAction, map_subst (hasSubst_scaledLogFamily S hgh n),
    subst_comp_subst_apply ((hasSubst_scaledLogFamily S hgh n).map _) (hasSubst_actX S hgh σ),
    ← twistedPowerSeriesActionHom_eq, twistedPowerSeriesActionHom, RingHom.comp_apply, rescale_eq_subst,
    subst_comp_subst_apply (HasSubst.smul_X _) (hasSubst_scaledLogFamily S hgh n)]
  congr 1
  funext j
  have h1 : subst (multLeafActVar S hgh σ) ((scaledLogFamily S hgh n j).map (MulSemiringAction.toRingHom G Cp σ)) =
      multLeafAct S hgh σ (scaledLogFamily S hgh n j) := rfl
  rw [h1, scaledLogFamily, multLeafAct_eq_seriesActionRingHom, map_mul, ← multLeafAct_eq_seriesActionRingHom, ← multLeafAct_eq_seriesActionRingHom, multLeafAct_C,
    multLeafAct_multLeafLogCoord S hgh hM, Pi.smul_apply', smul_eq_C_mul, subst_mul (hasSubst_scaledLogFamily S hgh n),
    subst_C, subst_X (hasSubst_scaledLogFamily S hgh n), scaledLogFamily]
  have : σ • ((p : Cp) ^ n) = (p : Cp) ^ n := by
    rw [← MulSemiringAction.toRingHom_apply G Cp σ, map_pow, map_natCast]
  rw [this]
  ring

theorem ainfExpMapScaled_ainfAction (hM : IsUnit (multLeafLinMatrix S hgh).det) (σ : G) (n : ℕ) (x : S.Ainf) :
    ainfExpMapScaled S hgh n (ainfAction S σ x) = multLeafAct S hgh σ (ainfExpMapScaled S hgh n x) := by
  let F : S.Ainf →+ S.PS := (restrictionRingHom S hgh n).toAddMonoidHom.comp (ainfAction S σ).toAddMonoidHom
  let H : S.Ainf →+ S.PS :=
    (multLeafActRingHom S hgh σ).toAddMonoidHom.comp (restrictionRingHom S hgh n).toAddMonoidHom
  have hFH := ainf_ext S F H (fun a f => ?_) x
  · simpa [F, H, ainfExpMapScaled_eq_restrictionRingHom, multLeafAct_eq_seriesActionRingHom] using hFH
  show restrictionRingHom S hgh n (ainfAction S σ (S.mono a f)) =
    multLeafActRingHom S hgh σ (restrictionRingHom S hgh n (S.mono a f))
  rw [← ainfExpMapScaled_eq_restrictionRingHom, ← ainfExpMapScaled_eq_restrictionRingHom, ← multLeafAct_eq_seriesActionRingHom, ainfAction_mono₂, ainfExpMapScaled_eq_subst_scaledLogFamily,
    ainfExpMapScaled_eq_subst_scaledLogFamily, restriction_Psi_mono, restriction_Psi_mono, act_subst_sig S hgh hM,
    ← semilinearActPowerSeries_expLin, ← twistedPowerSeriesActionHom_eq, ← twistedPowerSeriesActionHom_eq, ← map_mul, twistedPowerSeriesActionHom_eq]

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
