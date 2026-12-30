import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Germs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Towers.Layers
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Towers.LocalCurveStatements

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms
open AnabelianReciprocityLaw

structure WeilLayersToCurveHypotheses (p : ℕ) [Fact p.Prime] : Prop where
  nodeSplitsMembers : NodeSplitsMembers p
  membersAreBig : MembersAreBig p
  bigMembersAreNotNodal : BigMembersAreNotNodal p
  curveOfNoNode : CurveOfNoNode p
  curveOfLocalCurve : CurveOfLocalCurve p

namespace WeilLayersToCurveHypotheses
variable {p g : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {X : Extension K}

theorem not_hasNode (S : WeilLayersToCurveHypotheses p) (h : IsWeil p g X) (ι : AlgebraicClosure K →+* PadicAlgCl p) :
    ¬HasNode X ι := fun node => by
  obtain ⟨Ψ, hΨ⟩ := h.surface.exists_induces ι
  obtain ⟨V, nodal, r, τ, hr, hτ, big⟩ :=
    ((S.nodeSplitsMembers g K X ι Ψ h hΨ node).and_eventually (S.membersAreBig g K X ι Ψ h hΨ)).exists
  obtain ⟨e, he⟩ := S.bigMembersAreNotNodal r hr
  obtain ⟨t, nodal, ht, b, hb⟩ := (nodal.and_eventually (eventually_isOpen_ker.and (big e))).exists
  exact he g K X ι Ψ V t b τ h hΨ ht hτ hb (nodal r b)

theorem isCurve (S : WeilLayersToCurveHypotheses p) (h : IsWeil p g X) : IsCurve p X := by
  obtain ⟨ι⟩ : Nonempty (AlgebraicClosure K →+* PadicAlgCl p) :=
    let _ := (IsAlgClosed.lift (R := ℚ) (S := K) (M := PadicAlgCl p)).toAlgebra
    ⟨(IsAlgClosed.lift (R := K)).toRingHom⟩
  obtain ⟨Y, hY⟩ := S.curveOfNoNode g K X ι h (S.not_hasNode h ι)
  exact S.curveOfLocalCurve g K X ι Y h hY

end WeilLayersToCurveHypotheses

theorem proPReciprocity_of_reciprocityLaw_of_weilLayersToCurve (riemann : TypeOfModel) (galois : GaloisSteps) (law : ReciprocityLaw)
    (steps : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → WeilLayersToCurveHypotheses p) : ProPReciprocity := by
  intro p g _ K _ _ X odd hg hΔ unmarked
  have h : IsCurve p X ↔ HasWeilLayers p X := ⟨Towers.hasWeilLayers_of_isCurve riemann law hg hΔ unmarked,
    fun weil => (steps p odd).isCurve ⟨odd, hg, hΔ, unmarked, weil⟩⟩
  exact ⟨h, h.trans (Towers.hasWeilLayers_iff_hasAutomorphicLayers p X galois)⟩

end MainClauses.AnabelianReciprocity.ProP.Eigenforms
