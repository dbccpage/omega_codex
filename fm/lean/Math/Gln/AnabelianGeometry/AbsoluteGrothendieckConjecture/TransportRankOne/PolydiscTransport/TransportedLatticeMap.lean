import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.TwistGroup

namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X X1 : Ctx p} {M : Mod X} {M1 : Mod X1} (y : Sym M M1) (act : OpenInertiaAction p M.h) (act1 : OpenInertiaAction p M1.h)

theorem exists_twist_of_mem_commonTwistSubgroup {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroup y act act1) : y.u τ ∈ M.V ∧ ∃ τ1 : X1.H0,
      ((τ1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = y.σ * (τ : padicAbsGaloisGroup p) * y.σ⁻¹ ∧
      ∀ v ∈ M.V, X1.ρ τ1 (y.φ v) = y.φ (y.u τ * X.ρ ⟨τ, mem_H0_of_commonTwistSubgroup y act act1 h⟩ v * (y.u τ)⁻¹) :=
  (symmetryTwistSubgroup_spec y).2.2.2 ⟨τ, mem_H0_of_commonTwistSubgroup y act act1 h⟩ (mem_symmetryTwistSubgroup_of_common y act act1 h)

theorem inertiaConj_mem_H0 {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroup y act act1) : inertiaConjEquiv y.σ τ ∈ X1.H0 := by
  obtain ⟨-, τ1, e, -⟩ := exists_twist_of_mem_commonTwistSubgroup y act act1 h
  have : (τ1 : padicInertiaSubgroup p) = inertiaConjEquiv y.σ τ := Subtype.ext (by rw [e, κ_coe])
  rw [← this]; exact τ1.2

theorem symmetry_twist_mem {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroup y act act1) : y.u τ ∈ M.V := (exists_twist_of_mem_commonTwistSubgroup y act act1 h).1

theorem rho_inertiaConj_symmetry_eq {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroup y act act1) {v : X.F} (hv : v ∈ M.V) :
    X1.ρ ⟨inertiaConjEquiv y.σ τ, inertiaConj_mem_H0 y act act1 h⟩ (y.φ v) =
      y.φ (y.u τ * X.ρ ⟨τ, mem_H0_of_commonTwistSubgroup y act act1 h⟩ v * (y.u τ)⁻¹) := by
  obtain ⟨-, τ1, e, hρ⟩ := exists_twist_of_mem_commonTwistSubgroup y act act1 h
  have : τ1 = ⟨inertiaConjEquiv y.σ τ, inertiaConj_mem_H0 y act act1 h⟩ := Subtype.ext (Subtype.ext (by rw [e, κ_coe]))
  rw [← this]; exact hρ v hv

def transportedLatticeMap₃ : X1.F → Fin M.h → ℤ_[p] := fun w => y.q.symm (M1.ab w)

theorem transportedLatticeMap_symmetry₃ {v : X.F} (hv : v ∈ M.V) : transportedLatticeMap₃ y (y.φ v) = M.ab v := by
  rw [transportedLatticeMap₃, y.hq v hv, LinearEquiv.symm_apply_apply]

theorem continuous_padicInt_linearEquiv {h h' : ℕ} (q : (Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin h' → ℤ_[p])) : Continuous q := by
  have e : (q : (Fin h → ℤ_[p]) → Fin h' → ℤ_[p]) = fun a => ∑ j, a j • latticeMapMatrix₂ p q j := by
    funext a
    have ha : a = ∑ j, a j • Pi.single j (1 : ℤ_[p]) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [ha]
    rw [map_sum]; simp only [map_smul, latticeMapMatrix₂]
  rw [e]
  exact continuous_finset_sum _ fun j _ => (continuous_apply j).smul continuous_const

end
