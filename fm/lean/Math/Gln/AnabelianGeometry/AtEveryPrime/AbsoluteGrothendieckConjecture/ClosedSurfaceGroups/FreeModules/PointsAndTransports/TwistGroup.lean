import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.TwistGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.SymmetryMatrix


section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p]))
    (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])) (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h))

theorem actionMatrix_col_eq_foxDerivative_atEveryPrime (hD : DataAtEveryPrime p M act c up U) {σ : padicInertiaSubgroup p} (hσ : σ ∈ act.G) (r : Fin M.R) :
    (fun i => U σ i r) = M.D (X.ρ ⟨σ, hD.1.1 hσ⟩ (M.b r : X.F)) := by
  rw [hD.2.1.2.2.2.2 ⟨σ, hD.1.1 hσ⟩ hσ _ (M.b r).2, foxDerivative_basis_eq_single_atEveryPrime M act c up U hD r, omv_single_eq_column]
  rfl

theorem boundary_moduleAction_comm_atEveryPrime (hD : DataAtEveryPrime p M act c up U) {σ : padicInertiaSubgroup p} (hσ : σ ∈ act.G) (m : Fin M.R → padicIntMvPowerSeries p M.h) :
    dZ p (delAtEveryPrime p M) (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p (delAtEveryPrime p M) m) := by
  have hV : ∀ r, X.ρ ⟨σ, hD.1.1 hσ⟩ (M.b r : X.F) ∈ M.V := fun r =>
    (hD.1.2.1 ⟨σ, hD.1.1 hσ⟩ hσ _).mpr (M.b r).2
  rw [omv_eq_sum_smul_col, dZ_sum_smul]
  conv_rhs => rw [eq_sum_smul_pi_single m, dZ_sum_smul]
  rw [show ∀ g : Fin M.R → padicIntMvPowerSeries p M.h, openActionSubst p act σ (∑ r, g r) = ∑ r, openActionSubst p act σ (g r) from
    fun g => by rw [openActionSubst_eq_galoisSubstRingHom, map_sum]]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [openActionSubst_map_mul, actionMatrix_col_eq_foxDerivative_atEveryPrime M act c up U hD hσ, boundary_foxDerivative_eq_atEveryPrime M act c up U hD _ (hV r),
    binomialMonomial_action_eq_openActionSubst hD.1 ⟨σ, hD.1.1 hσ⟩ hσ (M.b r).2, dZ_single_one]
  congr 1
  rw [openActionSubst_eq_galoisSubstRingHom, map_sub, map_one]; rfl

theorem foxDerivative_conj_atEveryPrime (hD : DataAtEveryPrime p M act c up U) {u w : X.F} (hu : u ∈ M.V) (hw : w ∈ M.V) :
    M.D (u * w * u⁻¹) = th p (M.ab u) • M.D w - dZ p (delAtEveryPrime p M) (M.D w) • M.D u := by
  have hF := hD.2.1
  have hab := hD.1.2.2.1
  have h1 : M.D (1 : X.F) = 0 := by
    have := hF.1 1 M.V.one_mem 1 M.V.one_mem
    rw [mul_one, abelianCoords_one hab, binomialMonomial_zero, one_smul] at this
    exact add_eq_left.mp this.symm
  have hi : M.D u⁻¹ = th p (-M.ab u) • (-M.D u) := by
    have e := hF.1 u hu u⁻¹ (M.V.inv_mem hu)
    rw [mul_inv_cancel, h1] at e
    have e2 : th p (-M.ab u) * th p (M.ab u) = 1 := by rw [← binomialMonomial_add, neg_add_cancel, binomialMonomial_zero]
    funext r
    have := congrFun e r
    simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at this ⊢
    linear_combination (-(th p (-M.ab u))) * this - M.D u⁻¹ r * e2
  rw [hF.1 _ (M.V.mul_mem hu hw) _ (M.V.inv_mem hu), hF.1 _ hu _ hw, hi,
    boundary_foxDerivative_eq_atEveryPrime M act c up U hD w hw, abelianCoords_mul hab hu hw]
  have e2 : th p (-M.ab u) * th p (M.ab u) = 1 := by rw [← binomialMonomial_add, neg_add_cancel, binomialMonomial_zero]
  funext r
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.sub_apply, binomialMonomial_add]
  linear_combination (-(th p (M.ab w) * M.D u r)) * e2

end

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne.Tra

end
