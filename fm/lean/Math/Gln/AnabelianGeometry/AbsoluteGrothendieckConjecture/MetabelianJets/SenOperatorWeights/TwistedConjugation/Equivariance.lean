import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.TwistedConjugation.KernelCocycle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.TwistedConjugation.RelationSpan

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.TwistedConjugation₃
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.W71.Ex AbsoluteGrothendieck.T0
open AbsoluteGrothendieck.L0 (dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X : SurfaceGroupLiftData p} (M : OpenSubgroupAugmentationModule X) (w : X.Ph) (σ : X.H0) {H : Subgroup (padicInertiaSubgroup p)}
  (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hle : H ≤ M.act.G)
  (hu : ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → X.ρt τ w * w⁻¹ ∈ M.V.comap X.pr)
  {π : Fin M.h → Fin M.h → ℤ_[p]} (hV : ∀ y ∈ M.V, X.pr w * X.ρ σ y * (X.pr w)⁻¹ ∈ M.V)
  {τ : X.H0} (hτ : (τ : padicInertiaSubgroup p) ∈ H) (hτ' : ((σ * τ * σ⁻¹ : X.H0) : padicInertiaSubgroup p) ∈ H)
include hV

theorem liftTwistedConj_mem_comap_pr {y : X.Ph} (hy : y ∈ M.V.comap X.pr) : liftTwistedConj X w σ y ∈ M.V.comap X.pr := by
  show X.pr _ ∈ M.V
  rw [pr_liftTwistedConj]; exact hV _ hy

include hτ hτ'
theorem twistJacobian_mul_action_matrix_equivariant {U' : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)}
    (hU : ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → ∀ y ∈ M.V.comap X.pr,
      M.D (conjugatedAction X w τ y) = auxiliaryActionDatum p (restrictToOpenSubgroup M.act H hH hle) U' τ (M.D y))
    (hD : ∀ y ∈ M.V.comap X.pr, M.D (liftTwistedConj X w σ y) = (twistJacobian X M w σ).mulVec fun r => binomialSubstRingHom π (M.D y r)) :
    twistJacobian X M w σ * (M.U τ).map (binomialSubstRingHom π) = U' (σ * τ * σ⁻¹ : X.H0) *
      (twistJacobian X M w σ).map (openActionSubst p (restrictToOpenSubgroup M.act H hH hle) (σ * τ * σ⁻¹ : X.H0)) := by
  have e : ∀ r, M.D (X.ρt τ (M.b r)) = fun i => M.U τ i r := fun r => by
    rw [← omv_single_eq_column M.act, ← foxDerivation_basis_eq_single]
    exact M.foxDerivationMatrix.2.2.2.2 τ (hle hτ) _ (M.b r).2
  refine Matrix.ext fun l r => ?_
  have h1 := hD _ ((act_mem_comap_pr_iff M hle hτ _).2 (M.b r).2)
  rw [← conjugatedAction_conj_liftTwistedConj, hU _ hτ' _ (liftTwistedConj_mem_comap_pr M w σ hV (M.b r).2), e] at h1
  exact (congrFun h1 l).symm

include hu
theorem endomorphismMatrix_action_equivariant (hπ : ∀ z ∈ M.V, M.ab (X.pr w * X.ρ σ z * (X.pr w)⁻¹) = ∑ i, M.ab z i • π i) (i : Fin M.h) :
    ∑ j, openActionMatrixEntry p M.act τ i j • π j = acZ p (restrictToOpenSubgroup M.act H hH hle) (σ * τ * σ⁻¹ : X.H0) (π i) := by
  obtain ⟨z, hz, hi⟩ := (conjugatedAction_pair M w hH hle hu).2.2.2.1 (Pi.single i 1)
  have hi' : M.ab (X.pr z) = Pi.single i 1 := hi
  have e1 : π i = M.ab (X.pr (liftTwistedConj X w σ z)) := by
    rw [pr_liftTwistedConj, hπ _ hz, hi']; simp [Pi.single_apply]
  have e2 : M.ab (X.pr (liftTwistedConj X w σ (X.ρt τ z))) = ∑ j, openActionMatrixEntry p M.act τ i j • π j := by
    rw [pr_liftTwistedConj, hπ _ ((act_mem_comap_pr_iff M hle hτ z).2 hz), X.lift.2.2.2.2.2.2.2.1]
    exact Finset.sum_congr rfl fun j _ => by rw [mat_ab M.pair (hle hτ) hz hi' j]
  rw [← e2, ← conjugatedAction_conj_liftTwistedConj, e1]
  funext j
  exact abelianCoords_action_eq_sum (conjugatedAction_pair M w hH hle hu) _ hτ' (liftTwistedConj_mem_comap_pr M w σ hV hz) j
end

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.TwistedConjugation₃
