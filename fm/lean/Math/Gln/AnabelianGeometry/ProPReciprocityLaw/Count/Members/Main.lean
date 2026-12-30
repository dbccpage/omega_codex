import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Members.Curve
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Levels
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.LocalCurve
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Rigid
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Place

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Count
open AnabelianReciprocityLaw Motives

variable {p : ℕ} [Fact p.Prime] [Forms.Rigidity.RiemannExistence]

theorem Members.center_eq_bot {g : ℕ} {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [TotallyDisconnectedSpace P] (Y : Curve p (PadicAlgCl p) P) (hg : 2 ≤ g)
    (hP : IsProSurfaceGroup p g P) : Subgroup.center P = ⊥ :=
  eq_bot_iff.2 fun _ h => Y.eq_one_of_commute hg hP ⊤ fun γ _ => (Subgroup.mem_center_iff.1 h γ).symm

theorem Members.membersAgree_of_curve (odd : p ≠ 2) (agree : CurveMembersAgree p)
    (density : Density.LocalBigMonodromy) : Descent.MembersAgree p := by
  intro g K _ _ X ι Y Ψ hg hΔ geometric hY hΨ
  filter_upwards [Density.eventually_isDeep Y hg hΔ] with V ⟨g', deep⟩
  have := Descent.Levels.compactSpace_openSubgroup V.toOpenSubgroup
  have marking : IsGeometricMarking p ((Marking.id X).restrict V.toSubgroup V.isOpen) :=
    ⟨center_eq_bot Y hg hΔ, geometric.1, fun θ =>
      (Descent.localCurveExists p g K X θ hΔ geometric).elim fun C hC =>
        ⟨C.restrict V.toOpenSubgroup, hC.restrict V.isOpen⟩⟩
  exact agree g' V.toSubgroup K X _ ι (Y.restrict V.toOpenSubgroup) _ (le_trans (by norm_num) deep.six_le)
    deep.surface marking (hY.restrict V.isOpen) (hΨ.restrict V.isOpen) (density p g' _ _ odd deep)

theorem membersAgree_of (odd : p ≠ 2) (count : ∀ ι : ℂ ≃+* ℂ_[p], LocalMapsAreGlobal ι)
    (facts : TateFacts) (curve : CurveMembersAreParts p) (global : GlobalMembersAreParts p)
    (reduction : Reduction.PartsHaveGoodReduction) (density : Density.LocalBigMonodromy) :
    Descent.MembersAgree p :=
  Seeds.Place.nonempty_ringEquiv.elim fun ι => Members.membersAgree_of_curve odd
    (Members.curveMembersAgree_of odd (count ι) facts curve global reduction) density

end MainClauses.AnabelianReciprocity.ProP.Count
