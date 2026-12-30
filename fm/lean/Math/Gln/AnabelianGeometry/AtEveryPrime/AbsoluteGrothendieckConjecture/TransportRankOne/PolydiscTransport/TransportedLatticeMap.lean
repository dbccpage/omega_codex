import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.TransportedLatticeMap
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.TwistGroup


namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} (y : SymAtEveryPrime M M1) (act : OpenInertiaAction p M.h) (act1 : OpenInertiaAction p M1.h)

theorem exists_twist_of_mem_commonTwistSubgroup_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroupAtEveryPrime y act act1) : y.u τ ∈ M.V ∧ ∃ τ1 : X1.H0,
      ((τ1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = y.σ * (τ : padicAbsGaloisGroup p) * y.σ⁻¹ ∧
      ∀ v ∈ M.V, X1.ρ τ1 (y.φ v) = y.φ (y.u τ * X.ρ ⟨τ, mem_H0_of_commonTwistSubgroup_atEveryPrime y act act1 h⟩ v * (y.u τ)⁻¹) :=
  (symmetryTwistSubgroup_spec_atEveryPrime y).2.2.2 ⟨τ, mem_H0_of_commonTwistSubgroup_atEveryPrime y act act1 h⟩ (mem_symmetryTwistSubgroup_of_common_atEveryPrime y act act1 h)

theorem inertiaConj_mem_H0_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroupAtEveryPrime y act act1) : inertiaConjEquiv y.σ τ ∈ X1.H0 := by
  obtain ⟨-, τ1, e, -⟩ := exists_twist_of_mem_commonTwistSubgroup_atEveryPrime y act act1 h
  have : (τ1 : padicInertiaSubgroup p) = inertiaConjEquiv y.σ τ := Subtype.ext (by rw [e, κ_coe])
  rw [← this]; exact τ1.2

theorem symmetry_twist_mem_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroupAtEveryPrime y act act1) : y.u τ ∈ M.V := (exists_twist_of_mem_commonTwistSubgroup_atEveryPrime y act act1 h).1

theorem rho_inertiaConj_symmetry_eq_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroupAtEveryPrime y act act1) {v : X.F} (hv : v ∈ M.V) :
    X1.ρ ⟨inertiaConjEquiv y.σ τ, inertiaConj_mem_H0_atEveryPrime y act act1 h⟩ (y.φ v) =
      y.φ (y.u τ * X.ρ ⟨τ, mem_H0_of_commonTwistSubgroup_atEveryPrime y act act1 h⟩ v * (y.u τ)⁻¹) := by
  obtain ⟨-, τ1, e, hρ⟩ := exists_twist_of_mem_commonTwistSubgroup_atEveryPrime y act act1 h
  have : τ1 = ⟨inertiaConjEquiv y.σ τ, inertiaConj_mem_H0_atEveryPrime y act act1 h⟩ := Subtype.ext (Subtype.ext (by rw [e, κ_coe]))
  rw [← this]; exact hρ v hv

def transportedLatticeMap₃AtEveryPrime : X1.F → Fin M.h → ℤ_[p] := fun w => y.q.symm (M1.ab w)

theorem transportedLatticeMap_symmetry₃_atEveryPrime {v : X.F} (hv : v ∈ M.V) : transportedLatticeMap₃AtEveryPrime y (y.φ v) = M.ab v := by
  rw [transportedLatticeMap₃AtEveryPrime, y.hq v hv, LinearEquiv.symm_apply_apply]

end
