import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.Inversion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.MaximalIdealOpen
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.Jets.SubstitutionBaseChange
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.PowerSeries.LogarithmAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.SemilinearReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.TwistedInvariants

namespace AbsoluteGrothendieck.W71.Du
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices MvPowerSeries Matrix
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem rankOneBaseCp_iota_eq : (rankOneBaseCp p).ι = GaussFieldAbelConverse.zc p := RingHom.ext GaussFieldAbelConverse.Ch.rankOneBaseCp_iota

theorem mvPowerSeries_map_coefficients_injective : Function.Injective
    (MvPowerSeries.map (σ := Fin h) (GaussFieldAbelConverse.zc p) : padicIntMvPowerSeries p h → padicComplexPowerSeries p h) := by
  intro f g hfg
  ext1 I
  have := congrArg (coeff I) hfg
  rw [coeff_map, coeff_map] at this
  exact Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective this)

theorem integralInversion_involutive (f : padicIntMvPowerSeries p h) : integralInversionRingHom (integralInversionRingHom f) = f :=
  mvPowerSeries_map_coefficients_injective (by rw [← inversion_map_zc, ← inversion_map_zc, invA_invA])

theorem continuous_integralInversion : Continuous (integralInversionRingHom (p := p) (h := h)) := by
  refine continuous_of_isLocallyConstant_mk_pow fun k => ?_
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [(isLocallyConstant_mk_maximalIdeal_pow (continuous_id (X := padicIntMvPowerSeries p h)) k).eventually_eq x] with y hy
  rw [Ideal.Quotient.eq] at hy ⊢
  rw [← map_sub, integralInversionRingHom, galoisSubstRingHom_apply]
  exact galoisSubst_mem_maximalIdeal_pow p _ _ k hy

theorem powerSeriesAction_map_zc (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p h) :
    powerSeriesActionRingHom act σ (MvPowerSeries.map (GaussFieldAbelConverse.zc p) f) = MvPowerSeries.map (GaussFieldAbelConverse.zc p) (openActionSubst p act σ f) := by
  rw [← action_eq_powerSeriesActionRingHom, ← rankOneBaseCp_iota_eq, semilinearSeriesAction_map_iota]

theorem subst_th_neg_single (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (i : Fin h) :
    openActionSubst p act σ (th p (-Pi.single i 1)) = th p (-openActionMatrixEntry p act σ i) := by
  have h1 : openActionSubst p act σ (th p (Pi.single i 1)) = th p (openActionMatrixEntry p act σ i) := by
    rw [(BinomialCharacter.binomialCharacterProperties_holds p h).2.2.1 i, openActionSubst_add, openActionSubst_map_one, openActionSubst_eq_galoisSubst, AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubst,
      subst_X (AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator.galoisSubstSeries_hasSubst _ _)]
    show 1 + (th p (openActionMatrixEntry p act σ i) - 1) = _
    ring
  have h2 : openActionSubst p act σ (th p (-Pi.single i 1)) * th p (openActionMatrixEntry p act σ i) = 1 := by
    rw [← h1, ← openActionSubst_map_mul, ← (BinomialCharacter.binomialCharacterProperties_holds p h).1, neg_add_cancel, (BinomialCharacter.binomialCharacterProperties_holds p h).2.1, openActionSubst_map_one]
  have h3 : th p (openActionMatrixEntry p act σ i) * th p (-openActionMatrixEntry p act σ i) = 1 := by
    rw [← (BinomialCharacter.binomialCharacterProperties_holds p h).1, add_neg_cancel, (BinomialCharacter.binomialCharacterProperties_holds p h).2.1]
  rw [← mul_one (openActionSubst p act σ _), ← h3, ← mul_assoc, h2, one_mul]

theorem action_comm_inversion (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (f : padicComplexPowerSeries p h) :
    powerSeriesActionRingHom act σ (inversionRingHom f) = inversionRingHom (powerSeriesActionRingHom act σ f) := by
  have hs : ∀ g : padicComplexPowerSeries p h, powerSeriesActionRingHom act σ g = subst (variableActionSeries act σ)
      (MvPowerSeries.map (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) g) := fun g => by
    rw [powerSeriesActionRingHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
  rw [inversionHom_apply_eq_invA, inversionHom_apply_eq_invA, hs, hs]
  unfold groupInversionSubst
  rw [map_subst hasSubst_inversion, subst_comp_subst_apply (hasSubst_inversion.map _) (variableActionSeries_hasSubst act σ),
    subst_comp_subst_apply (variableActionSeries_hasSubst act σ) hasSubst_inversion]
  congr 1
  funext i
  rw [← hs, map_sub, map_one, powerSeriesAction_map_zc, subst_th_neg_single]
  show _ = groupInversionSubst p (MvPowerSeries.map (rankOneBaseCp p).ι (th p (openActionMatrixEntry p act σ i) - 1))
  rw [rankOneBaseCp_iota_eq, inversion_map_zc, map_sub, map_sub, map_one, map_one, integralInversion_th]

theorem substAction_comm_integralInversion (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p h) :
    openActionSubst p act σ (integralInversionRingHom f) = integralInversionRingHom (openActionSubst p act σ f) :=
  mvPowerSeries_map_coefficients_injective (by rw [← powerSeriesAction_map_zc, ← inversion_map_zc, ← inversion_map_zc, ← powerSeriesAction_map_zc, ← inversionHom_apply_eq_invA, ← inversionHom_apply_eq_invA, action_comm_inversion])

section
variable {S : Type} [CommRing S] {g n R : ℕ}

def moduleFormMatrix (ι : S →+* S) (u : ProPSurfaceGroupDuality.Gen g n → Sˣ) (N : Matrix (Fin R) (ProPSurfaceGroupDuality.Gen g n) S) : Matrix (Fin R) (Fin R) S :=
  N.map ι * ProPSurfaceGroupDuality.ChainToCochainMatrix u * Nᵀ

theorem ringHom_comp_vecMul {S' : Type} [CommRing S'] (θ : S →+* S') {κ κ' : Type} [Fintype κ] (x : κ → S)
    (N : Matrix κ κ' S) : θ ∘ (x ᵥ* N) = (θ ∘ x) ᵥ* N.map θ :=
  funext fun i => RingHom.map_vecMul θ N x i

theorem dotProduct_formMatrix_mulVec_eq_bf (ι : S →+* S) (u : ProPSurfaceGroupDuality.Gen g n → Sˣ) (N : Matrix (Fin R) (ProPSurfaceGroupDuality.Gen g n) S) (x x' : Fin R → S) :
    (ι ∘ x') ⬝ᵥ (moduleFormMatrix ι u N *ᵥ x) = ProPSurfaceGroupDuality.bf u (x ᵥ* N) (ι ∘ (x' ᵥ* N)) := by
  rw [ProPSurfaceGroupDuality.bf, ringHom_comp_vecMul, moduleFormMatrix, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

theorem push_alg (θ : S →+* S) (A : Matrix (ProPSurfaceGroupDuality.Gen g n) (Fin R) S) (N : Matrix (Fin R) (ProPSurfaceGroupDuality.Gen g n) S)
    (hN : N * A = 1) (U : Matrix (Fin R) (Fin R) S) (x φ : Fin R → S) :
    ((A.map θ * Uᵀ) *ᵥ φ) ⬝ᵥ (θ ∘ (x ᵥ* N)) = (A *ᵥ φ) ⬝ᵥ ((U *ᵥ (θ ∘ x)) ᵥ* N) := by
  rw [dotProduct_comm, dotProduct_comm (A *ᵥ φ), dotProduct_mulVec, dotProduct_mulVec, ringHom_comp_vecMul,
    vecMul_vecMul, vecMul_vecMul, hN, ← Matrix.mul_assoc, ← Matrix.map_mul, hN,
    Matrix.map_one _ (map_zero θ) (map_one θ), Matrix.one_mul, vecMul_one, vecMul_transpose]
end

end
end AbsoluteGrothendieck.W71.Du
