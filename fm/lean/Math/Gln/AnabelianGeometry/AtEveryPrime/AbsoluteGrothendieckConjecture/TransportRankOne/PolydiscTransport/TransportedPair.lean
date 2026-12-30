import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.TransportedPair
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.InverseMap
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.TransportedLatticeMap


namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} (y : SymAtEveryPrime M M1) (act : OpenInertiaAction p M.h) (act1 : OpenInertiaAction p M1.h)

theorem eq_inertiaConj_symm_of_mem_atEveryPrime {s : X1.H0} (hs : (s : padicInertiaSubgroup p) ∈ conjugatedTwistSubgroupAtEveryPrime y act act1) :
    s = ⟨inertiaConjEquiv y.σ ((inertiaConjEquiv y.σ).symm s), inertiaConj_mem_H0_atEveryPrime y act act1 ((mem_conjugatedTwistSubgroup_iff_atEveryPrime y act act1).mp hs)⟩ :=
  Subtype.ext (MulEquiv.apply_symm_apply _ _).symm
variable (hP : Pair p X.ρ M.V act M.ab)
include hP

theorem rho_inertiaConj_mem_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroupAtEveryPrime y act act1) {w : X1.F} (hw : w ∈ M1.V) :
    X1.ρ ⟨inertiaConjEquiv y.σ τ, inertiaConj_mem_H0_atEveryPrime y act act1 h⟩ w ∈ M1.V := by
  rw [← symmetry_apply_symmetryInverse₂_atEveryPrime y hw, rho_inertiaConj_symmetry_eq_atEveryPrime y act act1 h (symmetryInverse_mem₃_atEveryPrime y hw)]
  refine y.bij.mapsTo (M.V.mul_mem (M.V.mul_mem (symmetry_twist_mem_atEveryPrime y act act1 h) ?_) (M.V.inv_mem (symmetry_twist_mem_atEveryPrime y act act1 h)))
  exact (hP.2.1 ⟨τ, mem_H0_of_commonTwistSubgroup_atEveryPrime y act act1 h⟩ (mem_actionGroup_of_commonTwistSubgroup_atEveryPrime y act act1 h) _).mpr (symmetryInverse_mem₃_atEveryPrime y hw)

theorem conjugatedAction_preserves_subgroup₂_atEveryPrime : actionPreservesSubgroup p X1.ρ (conjugatedAction₃AtEveryPrime y act act1).G M1.V := by
  intro s hs w
  have hτ := (mem_conjugatedTwistSubgroup_iff_atEveryPrime y act act1).mp hs
  constructor
  · intro hw
    have hτi : ((inertiaConjEquiv y.σ).symm s)⁻¹ ∈ commonTwistSubgroupAtEveryPrime y act act1 := (commonTwistSubgroupAtEveryPrime y act act1).inv_mem hτ
    have k := rho_inertiaConj_mem_atEveryPrime y act act1 hP hτi hw
    have e : (⟨inertiaConjEquiv y.σ ((inertiaConjEquiv y.σ).symm s)⁻¹, inertiaConj_mem_H0_atEveryPrime y act act1 hτi⟩ : X1.H0) = s⁻¹ :=
      Subtype.ext (by
        show inertiaConjEquiv y.σ ((inertiaConjEquiv y.σ).symm s)⁻¹ = (s : padicInertiaSubgroup p)⁻¹
        rw [map_inv, MulEquiv.apply_symm_apply])
    rw [e, map_inv] at k
    have e2 : (X1.ρ s)⁻¹ (X1.ρ s w) = w := (X1.ρ s).symm_apply_apply w
    rwa [e2] at k
  · intro hw
    rw [eq_inertiaConj_symm_of_mem_atEveryPrime y act act1 hs]
    exact rho_inertiaConj_mem_atEveryPrime y act act1 hP hτ hw

theorem pair_conjugatedAction₂_atEveryPrime (hP1 : Pair p X1.ρ M1.V act1 M1.ab) :
    Pair p X1.ρ M1.V (conjugatedAction₃AtEveryPrime y act act1) (transportedLatticeMap₃AtEveryPrime y) := by
  refine ⟨fun s hs => ?_, conjugatedAction_preserves_subgroup₂_atEveryPrime y act act1 hP, fun i => ⟨?_, fun a ha b hb => ?_⟩, fun a => ?_, ?_⟩
  · have hτ := (mem_conjugatedTwistSubgroup_iff_atEveryPrime y act act1).mp hs
    have := inertiaConj_mem_H0_atEveryPrime y act act1 hτ
    rwa [MulEquiv.apply_symm_apply] at this
  · have hc : ContinuousOn M1.ab M1.V := continuousOn_pi.mpr fun j => (hP1.2.2.1 j).1
    exact ((continuous_apply i).comp (continuous_padicInt_linearEquiv y.q.symm)).comp_continuousOn hc
  · show y.q.symm (M1.ab (a * b)) i = y.q.symm (M1.ab a) i + y.q.symm (M1.ab b) i
    rw [abelianCoords_mul hP1.2.2.1 ha hb, map_add]; rfl
  · obtain ⟨v, hv, e⟩ := hP.2.2.2.1 a
    exact ⟨y.φ v, y.bij.mapsTo hv, by rw [transportedLatticeMap_symmetry₃_atEveryPrime y hv, e]⟩
  · intro s hs w hw i
    have hτ := (mem_conjugatedTwistSubgroup_iff_atEveryPrime y act act1).mp hs
    set τ := (inertiaConjEquiv y.σ).symm s
    rw [eq_inertiaConj_symm_of_mem_atEveryPrime y act act1 hs]
    show _ = conjugatedAction₃AtEveryPrime y act act1 (inertiaConjEquiv y.σ τ) _ i
    rw [conjugatedAction_inertiaConj_atEveryPrime y act act1 hτ, ← symmetry_apply_symmetryInverse₂_atEveryPrime y hw, rho_inertiaConj_symmetry_eq_atEveryPrime y act act1 hτ (symmetryInverse_mem₃_atEveryPrime y hw)]
    have hv := symmetryInverse_mem₃_atEveryPrime y hw
    have hρ := (hP.2.1 ⟨τ, mem_H0_of_commonTwistSubgroup_atEveryPrime y act act1 hτ⟩ (mem_actionGroup_of_commonTwistSubgroup_atEveryPrime y act act1 hτ) _).mpr hv
    rw [transportedLatticeMap_symmetry₃_atEveryPrime y (M.V.mul_mem (M.V.mul_mem (symmetry_twist_mem_atEveryPrime y act act1 hτ) hρ) (M.V.inv_mem (symmetry_twist_mem_atEveryPrime y act act1 hτ))),
      ab_conj_eq_of_isHom (ab := M.ab) hP.2.2.1 (symmetry_twist_mem_atEveryPrime y act act1 hτ) hρ, hP.2.2.2.2 _ (mem_actionGroup_of_commonTwistSubgroup_atEveryPrime y act act1 hτ) _ hv]
    simp only [transportedLatticeMap_symmetry₃_atEveryPrime y hv]

end
