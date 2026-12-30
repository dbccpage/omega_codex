import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.TwistGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses


namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} (y : SymAtEveryPrime M M1) (act : OpenInertiaAction p M.h) (act1 : OpenInertiaAction p M1.h)

def symmetryTwistSubgroupAtEveryPrime : Subgroup (padicInertiaSubgroup p) := y.tw.choose

theorem symmetryTwistSubgroup_spec_atEveryPrime : IsOpen (symmetryTwistSubgroupAtEveryPrime y : Set (padicInertiaSubgroup p)) ∧ symmetryTwistSubgroupAtEveryPrime y ≤ X.H0 ∧ ContinuousOn y.u (symmetryTwistSubgroupAtEveryPrime y) ∧
    ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ symmetryTwistSubgroupAtEveryPrime y → y.u τ ∈ M.V ∧ ∃ τ1 : X1.H0,
      ((τ1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = y.σ * ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * y.σ⁻¹ ∧
      ∀ v ∈ M.V, X1.ρ τ1 (y.φ v) = y.φ (y.u τ * X.ρ τ v * (y.u τ)⁻¹) := y.tw.choose_spec

def commonTwistSubgroupAtEveryPrime : Subgroup (padicInertiaSubgroup p) := symmetryTwistSubgroupAtEveryPrime y ⊓ act.G ⊓ act1.G.comap (inertiaConjEquiv y.σ).toMonoidHom

theorem isOpen_commonTwistSubgroup_atEveryPrime : IsOpen (commonTwistSubgroupAtEveryPrime y act act1 : Set (padicInertiaSubgroup p)) := by
  refine ((symmetryTwistSubgroup_spec_atEveryPrime y).1.inter act.G_open).inter ?_
  exact isOpen_preimage_inertiaConjEquiv y.σ act1.G_open

theorem mem_symmetryTwistSubgroup_of_common_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroupAtEveryPrime y act act1) : τ ∈ symmetryTwistSubgroupAtEveryPrime y := h.1.1

theorem mem_actionGroup_of_commonTwistSubgroup_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroupAtEveryPrime y act act1) : τ ∈ act.G := h.1.2

theorem inertiaConj_mem_actionGroup_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroupAtEveryPrime y act act1) : inertiaConjEquiv y.σ τ ∈ act1.G := h.2

theorem mem_H0_of_commonTwistSubgroup_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroupAtEveryPrime y act act1) : τ ∈ X.H0 := (symmetryTwistSubgroup_spec_atEveryPrime y).2.1 h.1.1

def conjugatedTwistSubgroupAtEveryPrime : Subgroup (padicInertiaSubgroup p) := (commonTwistSubgroupAtEveryPrime y act act1).map (inertiaConjEquiv y.σ).toMonoidHom

theorem mem_conjugatedTwistSubgroup_iff_atEveryPrime {s : padicInertiaSubgroup p} : s ∈ conjugatedTwistSubgroupAtEveryPrime y act act1 ↔ (inertiaConjEquiv y.σ).symm s ∈ commonTwistSubgroupAtEveryPrime y act act1 :=
  Subgroup.mem_map_equiv

theorem isOpen_conjugatedTwistSubgroup_atEveryPrime : IsOpen (conjugatedTwistSubgroupAtEveryPrime y act act1 : Set (padicInertiaSubgroup p)) := by
  have e : (conjugatedTwistSubgroupAtEveryPrime y act act1 : Set (padicInertiaSubgroup p)) = inertiaConjEquiv y.σ '' (commonTwistSubgroupAtEveryPrime y act act1 : Set (padicInertiaSubgroup p)) := by
    ext s; exact Subgroup.mem_map
  rw [e]; exact isOpen_image_inertiaConjEquiv y.σ (isOpen_commonTwistSubgroup_atEveryPrime y act act1)

def conjugatedAction₃AtEveryPrime : OpenInertiaAction p M.h where
  G := conjugatedTwistSubgroupAtEveryPrime y act act1
  G_open := isOpen_conjugatedTwistSubgroup_atEveryPrime y act act1
  hom := act.hom.comp ((((inertiaConjEquiv y.σ).symm.toMonoidHom).comp (conjugatedTwistSubgroupAtEveryPrime y act act1).subtype).codRestrict act.G
    fun s => mem_actionGroup_of_commonTwistSubgroup_atEveryPrime y act act1 ((mem_conjugatedTwistSubgroup_iff_atEveryPrime y act act1).mp s.2))

theorem inertiaConj_mem_conjugatedTwistSubgroup_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroupAtEveryPrime y act act1) : inertiaConjEquiv y.σ τ ∈ conjugatedTwistSubgroupAtEveryPrime y act act1 :=
  (mem_conjugatedTwistSubgroup_iff_atEveryPrime y act act1).mpr (by rwa [MulEquiv.symm_apply_apply])

theorem conjugatedAction_inertiaConj_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroupAtEveryPrime y act act1) : conjugatedAction₃AtEveryPrime y act act1 (inertiaConjEquiv y.σ τ) = act τ := by
  show OpenInertiaAction.fn _ _ = OpenInertiaAction.fn _ _
  unfold OpenInertiaAction.fn
  rw [dif_pos (show inertiaConjEquiv y.σ τ ∈ (conjugatedAction₃AtEveryPrime y act act1).G from inertiaConj_mem_conjugatedTwistSubgroup_atEveryPrime y act act1 h), dif_pos (mem_actionGroup_of_commonTwistSubgroup_atEveryPrime y act act1 h)]
  show act.hom _ = act.hom _
  congr 1
  exact Subtype.ext ((inertiaConjEquiv y.σ).symm_apply_apply τ)

theorem matrix_conjugatedAction_inertiaConj_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroupAtEveryPrime y act act1) :
    openActionMatrixEntry p (conjugatedAction₃AtEveryPrime y act act1) (inertiaConjEquiv y.σ τ) = openActionMatrixEntry p act τ := by
  funext i j; unfold openActionMatrixEntry; rw [conjugatedAction_inertiaConj_atEveryPrime y act act1 h]

theorem subst_conjugatedAction_inertiaConj_atEveryPrime {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroupAtEveryPrime y act act1) :
    openActionSubst p (conjugatedAction₃AtEveryPrime y act act1) (inertiaConjEquiv y.σ τ) = openActionSubst p act τ := by
  funext f; unfold openActionSubst; rw [matrix_conjugatedAction_inertiaConj_atEveryPrime y act act1 h]

end
