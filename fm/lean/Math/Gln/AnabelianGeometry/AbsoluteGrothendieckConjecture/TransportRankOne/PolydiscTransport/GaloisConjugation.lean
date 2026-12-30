import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.ConjugationDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.BaseChange.InertiaConjugation

namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def inertiaConjEquiv (σ : padicAbsGaloisGroup p) : padicInertiaSubgroup p ≃* padicInertiaSubgroup p := by
  haveI := AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport.ps_H_normal p
  exact MulAut.conjNormal σ

theorem κ_coe (σ : padicAbsGaloisGroup p) (τ : padicInertiaSubgroup p) : ((inertiaConjEquiv σ τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = σ * τ * σ⁻¹ := by
  have := AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport.ps_H_normal p
  exact MulAut.conjNormal_apply σ τ

theorem κ_symm_coe (σ : padicAbsGaloisGroup p) (τ : padicInertiaSubgroup p) :
    (((inertiaConjEquiv σ).symm τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = σ⁻¹ * τ * σ := by
  have e := κ_coe σ ((inertiaConjEquiv σ).symm τ)
  rw [MulEquiv.apply_symm_apply] at e
  rw [e]; group

theorem isCj_kappa (σ : padicAbsGaloisGroup p) : IsConjugationBy p σ (inertiaConjEquiv σ) := κ_coe σ

theorem continuous_inertiaConjEquiv (σ : padicAbsGaloisGroup p) : Continuous (inertiaConjEquiv σ) := by
  refine continuous_induced_rng.2 ?_
  have e : ((↑) : padicInertiaSubgroup p → padicAbsGaloisGroup p) ∘ (inertiaConjEquiv σ) = fun τ : padicInertiaSubgroup p => σ * (τ : padicAbsGaloisGroup p) * σ⁻¹ :=
    funext (κ_coe σ)
  rw [e]
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const

theorem κ_symm_cont (σ : padicAbsGaloisGroup p) : Continuous (inertiaConjEquiv σ).symm := by
  refine continuous_induced_rng.2 ?_
  have e : ((↑) : padicInertiaSubgroup p → padicAbsGaloisGroup p) ∘ (inertiaConjEquiv σ).symm = fun τ : padicInertiaSubgroup p => σ⁻¹ * (τ : padicAbsGaloisGroup p) * σ :=
    funext (κ_symm_coe σ)
  rw [e]
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const

def inertiaConjHomeomorph (σ : padicAbsGaloisGroup p) : padicInertiaSubgroup p ≃ₜ padicInertiaSubgroup p where
  toEquiv := (inertiaConjEquiv σ).toEquiv
  continuous_toFun := continuous_inertiaConjEquiv σ
  continuous_invFun := κ_symm_cont σ

theorem isOpen_image_inertiaConjEquiv (σ : padicAbsGaloisGroup p) {S : Set (padicInertiaSubgroup p)} (hS : IsOpen S) : IsOpen (inertiaConjEquiv σ '' S) :=
  (inertiaConjHomeomorph σ).isOpenMap S hS

theorem isOpen_preimage_inertiaConjEquiv (σ : padicAbsGaloisGroup p) {S : Set (padicInertiaSubgroup p)} (hS : IsOpen S) : IsOpen (inertiaConjEquiv σ ⁻¹' S) :=
  hS.preimage (continuous_inertiaConjEquiv σ)
