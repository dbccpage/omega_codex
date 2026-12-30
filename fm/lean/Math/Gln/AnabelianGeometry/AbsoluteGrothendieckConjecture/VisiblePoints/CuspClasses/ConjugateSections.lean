import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.Pairs.TwistedInvariants
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.BasisMultiplicitiesAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.Relator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.HomomorphismLinearity

namespace AbsoluteGrothendieck.W80.Ind
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem r2_zero (hCL : ClassesOfPoint p) {X : Ctx p} {M : Mod X} (z : Pt M) {a : M.B} (h : z.β a = 0) : a = 0 := by
  obtain ⟨-, ⟨c, hc, hle⟩, -⟩ := hCL X M z
  have h1 := hle a
  rw [h, norm_zero] at h1
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 hc)

theorem r2_inj (hCL : ClassesOfPoint p) {X : Ctx p} {M : Mod X} (z : Pt M) {a b : M.B} (h : z.β a = z.β b) : a = b := by
  refine sub_eq_zero.1 (r2_zero hCL z ?_)
  have h1 := AbsoluteGrothendieck.W71.Du.dualityForm_beta_add z (a - b) b
  rw [sub_add_cancel, h] at h1
  exact right_eq_add.mp h1

theorem r2_fix (hEx : GenusZeroDataExist p) (hCL : ClassesOfPoint p) {X : Ctx p} (M : Mod X) (H : Subgroup (padicInertiaSubgroup p))
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {w : X.F} (hw : w ∈ M.V)
    (h : ∀ u : X.H0, (u : padicInertiaSubgroup p) ∈ H → M.ab (X.ρ u w) = M.ab w) : M.ab w = 0 := by
  obtain ⟨-, ⟨z⟩, -⟩ := (hEx.2.2.2 X).2.2 M
  obtain ⟨-, -, -, -, -, -, -, ⟨U, hU, -⟩, -⟩ := hCL X M z
  refine r2_zero hCL z (Finset.sum_eq_zero fun j _ => ?_)
  have h0 : form (z.c j) (M.ab w) = 0 := by
    refine Ps.ps_tate X.hyp.1.1 (H ⊓ U) (by rw [Subgroup.coe_inf]; exact hH.inter hU.1) _ fun τ hτ => ?_
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hτ
    have h3 := hU.2.2.2 ⟨τ, hU.2.1 h2⟩ h2 w hw j
    rw [h ⟨τ, hU.2.1 h2⟩ h1] at h3
    exact h3.symm
  rw [h0, map_zero, mul_zero]

theorem r2_main (p : ℕ) [Fact p.Prime] : ConjugateSectionReduction p := by
  intro hEx hCL X M M' k W z L x0 F hL A res cc cc' m x x' hF hW hle hm hmW hio hres hU hσ
  rintro ⟨b, hb⟩
  have hMV : M'.V ≤ M.V := fun v hv => ((hW v).1 (hle hv)).1
  obtain ⟨π, hπ⟩ := ((hEx.2.2.2 X).2.2 M).2.2.2.1 M' hMV hF
  obtain ⟨-, -, act', -, -, -, hP', -⟩ := M'.ex
  obtain ⟨-, -, act, -, -, -, hP, -⟩ := M.ex
  obtain ⟨v, hv, rfl⟩ := hP'.2.2.2.1 b
  obtain ⟨-, -, -, -, hall⟩ := GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ p z.G.CC (z.G.ext hL) A
  have hop := (hall res hres).2.2.1
  have hOv : ∀ σ : isometricAutFixing A.H, z.G.IsIsometricAutomorphismOver σ.1 ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) := fun σ =>
    ⟨σ.2.1, fun a => hio ▸ hres σ a, fun j => by
      refine σ.2.2 _ ?_
      rw [A.H_eq]
      refine Subfield.subset_closure (Or.inl ?_)
      rw [A.H0_eq]
      exact subset_closure (Subfield.subset_closure (Or.inr ⟨j, rfl⟩))⟩
  have hvM := hMV hv
  have hw : m * v⁻¹ ∈ M.V := M.V.mul_mem hm (M.V.inv_mem hvM)
  have h0 : M.ab (m * v⁻¹) = 0 := by
    refine r2_fix hEx hCL M (A.U.subtype.comp res).range hop hw ?_
    rintro u ⟨σ, hu⟩
    have hu' : (u : padicInertiaSubgroup p) = res σ := hu.symm
    have huU : (u : padicInertiaSubgroup p) ∈ A.U := hu' ▸ (res σ).2
    obtain ⟨h1, h2, h3, h4, h5⟩ := hσ σ
    have h6 := h3 u hu'
    have h7 := AbsoluteGrothendieck.W71.Ch.chi_mul_map_beta_ab₂ z hU u huU (hu' ▸ hOv σ) hv
    rw [hu'] at h7
    have hρv : X.ρ u v ∈ M'.V := (hU.2.2.1 u huU v).2 hv
    have h8 : M'.ab (X.ρ u v) + M'.ab (cc' σ.1) = M'.ab v + M'.ab (cc σ.1) := by
      refine r2_inj hCL z ?_
      rw [AbsoluteGrothendieck.W71.Du.dualityForm_beta_add, AbsoluteGrothendieck.W71.Du.dualityForm_beta_add]
      rw [hb, map_add] at h5
      linear_combination h5 - h4 - h7
    have h9 := congrArg π h8
    rw [map_add, map_add, ← hπ _ hρv, ← hπ _ h2, ← hπ _ hv, ← hπ _ h1] at h9
    have hρm : (X.ρ u m)⁻¹ ∈ M.V := by
      have e : (X.ρ u m)⁻¹ = (m * cc σ.1)⁻¹ * cc' σ.1 := by rw [h6]; group
      rw [e]
      exact M.V.mul_mem (M.V.inv_mem (M.V.mul_mem hm (hMV h1))) (hMV h2)
    have hρm' : X.ρ u m ∈ M.V := M.V.inv_mem_iff.1 hρm
    rw [h6, HodgeTateAction.ht_ab_mul hP.2.2.1 (M.V.mul_mem hm (hMV h1)) hρm, HodgeTateAction.ht_ab_mul hP.2.2.1 hm (hMV h1),
      HodgeTateAction.ht_ab_inv hP.2.2.1 hρm'] at h9
    rw [map_mul, map_inv, HodgeTateAction.ht_ab_mul hP.2.2.1 hρm' (M.V.inv_mem (hMV hρv)), HodgeTateAction.ht_ab_inv hP.2.2.1 (hMV hρv),
      HodgeTateAction.ht_ab_mul hP.2.2.1 hm (M.V.inv_mem hvM), HodgeTateAction.ht_ab_inv hP.2.2.1 hvM]
    linear_combination -h9
  rw [HodgeTateAction.ht_ab_mul hP.2.2.1 hm (M.V.inv_mem hvM), HodgeTateAction.ht_ab_inv hP.2.2.1 hvM, add_neg_eq_zero] at h0
  exact hmW ((hW m).2 ⟨hm, fun i => h0 ▸ ((hW v).1 (hle hv)).2 i⟩)

end
end AbsoluteGrothendieck.W80.Ind
