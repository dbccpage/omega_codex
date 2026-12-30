import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.OperatorDecomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.LeafActionProperties

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ} {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)} {L : LeafData S}
  {Y : leafFunctionData S L} {a : padicInertiaSubgroup p → Matrix (Fin S.g) (Fin S.g) ℤ_[p]}

theorem inertia_toRingHom_iota (σ : padicInertiaSubgroup p) (x : ℤ_[p]) :
    (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) ((rankOneBaseCp p).ι x) = (rankOneBaseCp p).ι x := by
  rw [MulSemiringAction.toRingHom_apply]
  exact AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) σ x

theorem map_inertia_map_iota (σ : padicInertiaSubgroup p) (f : MvPowerSeries (Fin S.g) ℤ_[p]) :
    MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)
      (MvPowerSeries.map (rankOneBaseCp p).ι f) = MvPowerSeries.map (rankOneBaseCp p).ι f := by
  ext I
  rw [coeff_map, coeff_map, inertia_toRingHom_iota]

theorem act_map_iota_eq_map_galoisSubst (hY : ActsBySubstitution Y a) (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p S.g) :
    Y.act σ (MvPowerSeries.map (rankOneBaseCp p).ι f) =
      MvPowerSeries.map (rankOneBaseCp p).ι (galoisSubst p a σ f) := by
  rw [hY σ, semilinearSeriesAction, map_inertia_map_iota, galoisSubst,
    MvPowerSeries.map_subst (galoisSubstSeries_hasSubst a σ)]

theorem hasSubst_map_galoisSubstSeries (σ : padicInertiaSubgroup p) :
    HasSubst (fun k => MvPowerSeries.map (rankOneBaseCp p).ι (galoisSubstSeries p a σ k)) :=
  hasSubst_of_constantCoeff_zero (PzC_const _ a σ)

def seriesActionRingHom (a : padicInertiaSubgroup p → Matrix (Fin S.g) (Fin S.g) ℤ_[p]) (σ : padicInertiaSubgroup p) :
    S.PS →+* S.PS :=
  ((substAlgHom (R := ℂ_[p]) (hasSubst_map_galoisSubstSeries (a := a) σ)).toRingHom).comp
    (MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ))

theorem seriesActionRingHom_apply (hY : ActsBySubstitution Y a) (σ : padicInertiaSubgroup p) (f : S.PS) :
    Y.act σ f = seriesActionRingHom a σ f := by
  rw [hY σ]
  unfold seriesActionRingHom semilinearSeriesAction
  rw [RingHom.comp_apply]
  exact (congrFun (coe_substAlgHom (hasSubst_map_galoisSubstSeries (a := a) σ)) _).symm

theorem galoisSubstSeries_mul (ha : ∀ σ τ : padicInertiaSubgroup p, a (σ * τ) = a τ * a σ) (σ τ : padicInertiaSubgroup p)
    (k : Fin S.g) : galoisSubstSeries p a (σ * τ) k = galoisSubst p a σ (galoisSubstSeries p a τ k) := by
  apply mvPowerSeries_map_injective padicIntToPadic_inj
  rw [map_galoisSubstSeries, map_galoisSubst_eq_subst, map_galoisSubstSeries, matrixSubstSeriesOver_comp, ha]

theorem act_mul_of_actsBySubstitution (hY : ActsBySubstitution Y a) (ha : ∀ σ τ : padicInertiaSubgroup p, a (σ * τ) = a τ * a σ)
    (σ τ : padicInertiaSubgroup p) (f : S.PS) : Y.act (σ * τ) f = Y.act σ (Y.act τ f) := by
  rw [hY, hY, hY]
  unfold semilinearSeriesAction
  rw [MvPowerSeries.map_subst (hasSubst_map_galoisSubstSeries τ)]
  simp only [map_inertia_map_iota]
  rw [subst_comp_subst_apply (hasSubst_map_galoisSubstSeries τ) (hasSubst_map_galoisSubstSeries σ)]
  have e1 : MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)
      (MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] τ) f) =
      MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] (σ * τ)) f := by
    ext I
    simp only [coeff_map, MulSemiringAction.toRingHom_apply, mul_smul]
  rw [e1]
  congr 1
  funext k
  rw [galoisSubstSeries_mul ha, galoisSubst, MvPowerSeries.map_subst (galoisSubstSeries_hasSubst a σ)]

theorem galoisSubstSeries_one (ha1 : a 1 = 1) (k : Fin S.g) : galoisSubstSeries p a 1 k = X k := by
  classical
  unfold galoisSubstSeries
  rw [ha1, Finset.prod_eq_single k]
  · rw [Matrix.one_apply_eq, padicBinomialPow_one_eq_one_add_X, add_sub_cancel_left]
  · intro j _ hjk
    rw [Matrix.one_apply_ne (Ne.symm hjk), padicBinomialPow_zero_eq_one]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem act_one_of_actsBySubstitution (hY : ActsBySubstitution Y a) (ha1 : a 1 = 1) (f : S.PS) : Y.act 1 f = f := by
  rw [hY]
  unfold semilinearSeriesAction
  have e1 : MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] 1) f = f := by
    ext I; simp [coeff_map]
  rw [e1]
  have e2 : (fun k => MvPowerSeries.map (rankOneBaseCp p).ι (galoisSubstSeries p a 1 k)) = X := by
    funext k; rw [galoisSubstSeries_one ha1, map_X]
  rw [e2]
  exact congrFun subst_self f

theorem act_mulVec_leafSeries (hY : ActsBySubstitution Y a) (σ : padicInertiaSubgroup p)
    (A : Matrix (Fin R) (Fin R) S.PS) (x : Fin R → S.PS) :
    (fun i => Y.act σ (A.mulVec x i)) = (A.map (Y.act σ)).mulVec (fun i => Y.act σ (x i)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, seriesActionRingHom_apply hY]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]

theorem leafModuleMatrix_mul (hY : ActsBySubstitution Y a) {H : Subgroup (padicInertiaSubgroup p)}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p S.g)}
    (hcoc : ∀ σ ∈ H, ∀ τ ∈ H, U (σ * τ) = U σ * (U τ).map (galoisSubst p a σ))
    {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ H) (hτ : τ ∈ H) :
    leafModuleMatrix U (σ * τ) = leafModuleMatrix U σ * (leafModuleMatrix U τ).map (Y.act σ) := by
  unfold leafModuleMatrix
  rw [hcoc σ hσ τ hτ]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, act_map_iota_eq_map_galoisSubst hY]

theorem leafModuleAct_mul (hY : ActsBySubstitution Y a) (ha : ∀ σ τ : padicInertiaSubgroup p, a (σ * τ) = a τ * a σ)
    {H : Subgroup (padicInertiaSubgroup p)} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p S.g)}
    (hcoc : ∀ σ ∈ H, ∀ τ ∈ H, U (σ * τ) = U σ * (U τ).map (galoisSubst p a σ))
    {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ H) (hτ : τ ∈ H) (v : Fin R → S.PS) :
    cocycleTwistedAction₂ Y (leafModuleMatrix U) (σ * τ) v = cocycleTwistedAction₂ Y (leafModuleMatrix U) σ (cocycleTwistedAction₂ Y (leafModuleMatrix U) τ v) := by
  unfold cocycleTwistedAction₂
  rw [act_mulVec_leafSeries hY, Matrix.mulVec_mulVec, ← leafModuleMatrix_mul hY hcoc hσ hτ]
  congr 1
  funext i
  exact act_mul_of_actsBySubstitution hY ha σ τ (v i)

theorem leafModuleAct_sub (hY : ActsBySubstitution Y a) (U' : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) S.PS)
    (σ : padicInertiaSubgroup p) (v w : Fin R → S.PS) :
    cocycleTwistedAction₂ Y U' σ (v - w) = cocycleTwistedAction₂ Y U' σ v - cocycleTwistedAction₂ Y U' σ w := by
  unfold cocycleTwistedAction₂
  rw [← Matrix.mulVec_sub]
  congr 1
  funext i
  rw [Pi.sub_apply, seriesActionRingHom_apply hY, map_sub, ← seriesActionRingHom_apply hY,
    ← seriesActionRingHom_apply hY]
  rfl

theorem act_C_of_actsBySubstitution (hY : ActsBySubstitution Y a) (σ : padicInertiaSubgroup p) (c : ℂ_[p]) :
    Y.act σ (C c) = C (σ • c) := by
  rw [hY]
  unfold semilinearSeriesAction
  rw [map_C, subst_C]
  rfl

theorem leafModuleAct_C_mul (hY : ActsBySubstitution Y a) (U' : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) S.PS)
    (σ : padicInertiaSubgroup p) (c : ℂ_[p]) (v : Fin R → S.PS) :
    cocycleTwistedAction₂ Y U' σ (fun i => C c * v i) = fun i => C (σ • c) * cocycleTwistedAction₂ Y U' σ v i := by
  unfold cocycleTwistedAction₂
  have e : (fun i => Y.act σ (C c * v i)) = (C (σ • c) : S.PS) • fun i => Y.act σ (v i) := by
    funext i
    rw [seriesActionRingHom_apply hY, map_mul, ← seriesActionRingHom_apply hY, ← seriesActionRingHom_apply hY,
      act_C_of_actsBySubstitution hY]
    rfl
  rw [e, Matrix.mulVec_smul]
  rfl

theorem vectorGaussNorm_leafModuleAct_le (hR : 0 < R) (hY : ActsBySubstitution Y a) {c : ℂ_[p]} (hc0 : 0 < ‖c‖)
    (hc1 : ‖c‖ < 1) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p S.g)) (σ : padicInertiaSubgroup p)
    (x : Fin R → S.PS) (hx : ∀ i, x i ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖) :
    (∀ i, cocycleTwistedAction₂ Y (leafModuleMatrix U) σ x i ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖) ∧
      vectorGaussNorm ‖c‖ (cocycleTwistedAction₂ Y (leafModuleMatrix U) σ x) ≤ vectorGaussNorm ‖c‖ x := by
  have hc : c ≠ 0 := norm_pos_iff.1 hc0
  refine ⟨fun i => eig_memU Y hY hc0 hc1 U σ x hx i, ?_⟩
  have hu := scaledCoeffFamily_c0 c hc hx
  have h1 := leafModuleAct_sequenceToTateSeries Y hY U c hc σ (scaledCoeffFamily c x)
  rw [sequenceToTateSeries_scaledCoeffFamily c hc] at h1
  obtain ⟨h2, h3⟩ := rho_c0 hR a U c hc0 hc1 σ hu
  rw [h1, vectorGaussNorm_sequenceToTateSeries c hc h2]
  conv_rhs => rw [← sequenceToTateSeries_scaledCoeffFamily c hc x, vectorGaussNorm_sequenceToTateSeries c hc hu]
  exact h3

theorem polyradiusGaussNorm_act_le (hY : ActsBySubstitution Y a) {c : ℂ_[p]} (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1)
    (σ : padicInertiaSubgroup p) (f : S.PS) (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖) :
    Y.act σ f ∈ tateAlgebraEqualRadius ℂ_[p] S.g ‖c‖ ∧
      polyradiusGaussNorm (fun _ : Fin S.g => ‖c‖) (Y.act σ f) ≤ polyradiusGaussNorm (fun _ : Fin S.g => ‖c‖) f := by
  have h := vectorGaussNorm_leafModuleAct_le one_pos hY hc0 hc1
    (fun _ => (1 : Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p S.g))) σ (fun _ => f) (fun _ => hf)
  rw [act_trivial_leafModuleMatrix, vectorGaussNorm_fin_one, vectorGaussNorm_fin_one] at h
  exact ⟨h.1 0, h.2⟩

theorem act_sF_mul_ds (hY : ActsBySubstitution Y a) (hchi : ∀ σ, S.chi σ = inertiaCyclotomicChar p σ)
    (hsF : ∀ σ, Y.act σ Y.sF = C (S.ι (inertiaCyclotomicCharVal p σ)) * Y.sF) (σ : padicInertiaSubgroup p) (f : S.PS) :
    Y.act σ (Y.sF * Y.ds f) = Y.sF * Y.ds (Y.act σ f) := by
  rw [act_mul_of_actsBySubstitution₂ Y hY, hsF σ, Y.leafDeriv_equivariant σ f]
  have e : S.ι (inertiaCyclotomicCharVal p σ) * S.ι (((S.chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    rw [← map_mul, hchi σ]
    have : inertiaCyclotomicCharVal p σ * (((inertiaCyclotomicChar p σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
      show ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) * _ = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [this, map_one]
  calc C (S.ι (inertiaCyclotomicCharVal p σ)) * Y.sF * (C (S.ι (((S.chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) * Y.ds (Y.act σ f))
      = (C (S.ι (inertiaCyclotomicCharVal p σ)) * C (S.ι (((S.chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))) *
          (Y.sF * Y.ds (Y.act σ f)) := by ring
    _ = Y.sF * Y.ds (Y.act σ f) := by rw [← map_mul, e, map_one, one_mul]

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
