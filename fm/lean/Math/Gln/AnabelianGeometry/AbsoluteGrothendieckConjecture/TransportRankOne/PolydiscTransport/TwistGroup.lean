import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.GaloisConjugation

namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X X1 : Ctx p} {M : Mod X} {M1 : Mod X1} (y : Sym M M1) (act : OpenInertiaAction p M.h) (act1 : OpenInertiaAction p M1.h)

def symmetryTwistSubgroup : Subgroup (padicInertiaSubgroup p) := y.tw.choose

theorem symmetryTwistSubgroup_spec : IsOpen (symmetryTwistSubgroup y : Set (padicInertiaSubgroup p)) ∧ symmetryTwistSubgroup y ≤ X.H0 ∧ ContinuousOn y.u (symmetryTwistSubgroup y) ∧
    ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ symmetryTwistSubgroup y → y.u τ ∈ M.V ∧ ∃ τ1 : X1.H0,
      ((τ1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = y.σ * ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * y.σ⁻¹ ∧
      ∀ v ∈ M.V, X1.ρ τ1 (y.φ v) = y.φ (y.u τ * X.ρ τ v * (y.u τ)⁻¹) := y.tw.choose_spec

def commonTwistSubgroup : Subgroup (padicInertiaSubgroup p) := symmetryTwistSubgroup y ⊓ act.G ⊓ act1.G.comap (inertiaConjEquiv y.σ).toMonoidHom

theorem isOpen_commonTwistSubgroup : IsOpen (commonTwistSubgroup y act act1 : Set (padicInertiaSubgroup p)) := by
  refine ((symmetryTwistSubgroup_spec y).1.inter act.G_open).inter ?_
  exact isOpen_preimage_inertiaConjEquiv y.σ act1.G_open

theorem mem_symmetryTwistSubgroup_of_common {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroup y act act1) : τ ∈ symmetryTwistSubgroup y := h.1.1
theorem mem_actionGroup_of_commonTwistSubgroup {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroup y act act1) : τ ∈ act.G := h.1.2
theorem inertiaConj_mem_actionGroup {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroup y act act1) : inertiaConjEquiv y.σ τ ∈ act1.G := h.2
theorem mem_H0_of_commonTwistSubgroup {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroup y act act1) : τ ∈ X.H0 := (symmetryTwistSubgroup_spec y).2.1 h.1.1

def conjugatedTwistSubgroup : Subgroup (padicInertiaSubgroup p) := (commonTwistSubgroup y act act1).map (inertiaConjEquiv y.σ).toMonoidHom

theorem mem_conjugatedTwistSubgroup_iff {s : padicInertiaSubgroup p} : s ∈ conjugatedTwistSubgroup y act act1 ↔ (inertiaConjEquiv y.σ).symm s ∈ commonTwistSubgroup y act act1 :=
  Subgroup.mem_map_equiv

theorem isOpen_conjugatedTwistSubgroup : IsOpen (conjugatedTwistSubgroup y act act1 : Set (padicInertiaSubgroup p)) := by
  have e : (conjugatedTwistSubgroup y act act1 : Set (padicInertiaSubgroup p)) = inertiaConjEquiv y.σ '' (commonTwistSubgroup y act act1 : Set (padicInertiaSubgroup p)) := by
    ext s; exact Subgroup.mem_map
  rw [e]; exact isOpen_image_inertiaConjEquiv y.σ (isOpen_commonTwistSubgroup y act act1)

def conjugatedAction₃ : OpenInertiaAction p M.h where
  G := conjugatedTwistSubgroup y act act1
  G_open := isOpen_conjugatedTwistSubgroup y act act1
  hom := act.hom.comp ((((inertiaConjEquiv y.σ).symm.toMonoidHom).comp (conjugatedTwistSubgroup y act act1).subtype).codRestrict act.G
    fun s => mem_actionGroup_of_commonTwistSubgroup y act act1 ((mem_conjugatedTwistSubgroup_iff y act act1).mp s.2))

theorem inertiaConj_mem_conjugatedTwistSubgroup {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroup y act act1) : inertiaConjEquiv y.σ τ ∈ conjugatedTwistSubgroup y act act1 :=
  (mem_conjugatedTwistSubgroup_iff y act act1).mpr (by rwa [MulEquiv.symm_apply_apply])

theorem conjugatedAction_inertiaConj {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroup y act act1) : conjugatedAction₃ y act act1 (inertiaConjEquiv y.σ τ) = act τ := by
  show OpenInertiaAction.fn _ _ = OpenInertiaAction.fn _ _
  unfold OpenInertiaAction.fn
  rw [dif_pos (show inertiaConjEquiv y.σ τ ∈ (conjugatedAction₃ y act act1).G from inertiaConj_mem_conjugatedTwistSubgroup y act act1 h), dif_pos (mem_actionGroup_of_commonTwistSubgroup y act act1 h)]
  show act.hom _ = act.hom _
  congr 1
  exact Subtype.ext ((inertiaConjEquiv y.σ).symm_apply_apply τ)

theorem matrix_conjugatedAction_inertiaConj {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroup y act act1) :
    openActionMatrixEntry p (conjugatedAction₃ y act act1) (inertiaConjEquiv y.σ τ) = openActionMatrixEntry p act τ := by
  funext i j; unfold openActionMatrixEntry; rw [conjugatedAction_inertiaConj y act act1 h]

theorem subst_conjugatedAction_inertiaConj {τ : padicInertiaSubgroup p} (h : τ ∈ commonTwistSubgroup y act act1) :
    openActionSubst p (conjugatedAction₃ y act act1) (inertiaConjEquiv y.σ τ) = openActionSubst p act τ := by
  funext f; unfold openActionSubst; rw [matrix_conjugatedAction_inertiaConj y act act1 h]
end
