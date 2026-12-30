import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.InverseTransportMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.SemilinearReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ActionMatrixDefs

namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eq_sum_smul_pi_single {h R : ℕ} (m : Fin R → padicIntMvPowerSeries p h) : m = ∑ r, m r • Pi.single r 1 := by
  funext i; simp [Finset.sum_apply, Pi.single_apply]

theorem dZ_sum_smul {h R : ℕ} (δ : Fin R → Fin h → ℤ_[p]) (m : Fin R → Fin R → padicIntMvPowerSeries p h) (c : Fin R → padicIntMvPowerSeries p h) :
    dZ p δ (∑ r, c r • m r) = ∑ r, c r * dZ p δ (m r) := by
  simp only [dZ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem omv_eq_sum_smul_col {h N : ℕ} (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin N) (Fin N) (padicIntMvPowerSeries p h))
    (σ : padicInertiaSubgroup p) (m : Fin N → padicIntMvPowerSeries p h) :
    auxiliaryActionDatum p act U σ m = ∑ r, openActionSubst p act σ (m r) • fun i => U σ i r := by
  conv_lhs => rw [eq_sum_smul_pi_single m]
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]; unfold auxiliaryActionDatum; funext i; simp only [Pi.zero_apply, openActionSubst_map_zero]
    exact congrFun (Matrix.mulVec_zero _) i
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, omv_add, ih, omv_smul_semilinear,
      omv_single_eq_column]

section
variable {X : Ctx p} (M : Mod X) (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p]))
    (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])) (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h))

theorem col_eq_foxDerivation_rho_basis (hD : Data p M act c up U) {σ : padicInertiaSubgroup p} (hσ : σ ∈ act.G) (r : Fin M.R) :
    (fun i => U σ i r) = M.D (X.ρ ⟨σ, hD.1.1 hσ⟩ (M.b r : X.F)) := by
  rw [hD.2.1.2.2.2.2 ⟨σ, hD.1.1 hσ⟩ hσ _ (M.b r).2, foxDerivation_basis_eq_single₂ M act c up U hD r, omv_single_eq_column]
  rfl

theorem dZ_omv_eq (hD : Data p M act c up U) {σ : padicInertiaSubgroup p} (hσ : σ ∈ act.G) (m : Fin M.R → padicIntMvPowerSeries p M.h) :
    dZ p (del p M) (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p (del p M) m) := by
  have hV : ∀ r, X.ρ ⟨σ, hD.1.1 hσ⟩ (M.b r : X.F) ∈ M.V := fun r =>
    (hD.1.2.1 ⟨σ, hD.1.1 hσ⟩ hσ _).mpr (M.b r).2
  rw [omv_eq_sum_smul_col, dZ_sum_smul]
  conv_rhs => rw [eq_sum_smul_pi_single m, dZ_sum_smul]
  rw [show ∀ g : Fin M.R → padicIntMvPowerSeries p M.h, openActionSubst p act σ (∑ r, g r) = ∑ r, openActionSubst p act σ (g r) from
    fun g => by rw [openActionSubst_eq_galoisSubstRingHom, map_sum]]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [openActionSubst_map_mul, col_eq_foxDerivation_rho_basis M act c up U hD hσ, dZ_foxDerivation_eq_th_sub_one M act c up U hD _ (hV r),
    binomialMonomial_action_eq_openActionSubst hD.1 ⟨σ, hD.1.1 hσ⟩ hσ (M.b r).2, dZ_single_one]
  congr 1
  rw [openActionSubst_eq_galoisSubstRingHom, map_sub, map_one]; rfl

theorem foxDerivation_conj (hD : Data p M act c up U) {u w : X.F} (hu : u ∈ M.V) (hw : w ∈ M.V) :
    M.D (u * w * u⁻¹) = th p (M.ab u) • M.D w - dZ p (del p M) (M.D w) • M.D u := by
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
    dZ_foxDerivation_eq_th_sub_one M act c up U hD w hw, abelianCoords_mul hab hu hw]
  have e2 : th p (-M.ab u) * th p (M.ab u) = 1 := by rw [← binomialMonomial_add, neg_add_cancel, binomialMonomial_zero]
  funext r
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.sub_apply, binomialMonomial_add]
  linear_combination (-(th p (M.ab w) * M.D u r)) * e2
end
