import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingLayers
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Germs
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.ClosedSurfaces
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.GluingOfFilledLevels.CurveFromFillingsStatement
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Statement
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.WeilLayerStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Towers.Layers

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic

open AnabelianReciprocityLaw

structure WeilLayersToCurveHypotheses (p : ℕ) [Fact p.Prime] : Prop where
  nodeSplitsMembers : NodeSplitsMembers p
  membersAreBig : MembersAreBig p
  bigMembersAreNotNodal : BigMembersAreNotNodal p
  curveOfNoNode : CurveOfNoNode p
  curveOfLocalCurve : CurveOfLocalCurve p

variable {p g : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {X : Extension K}

namespace WeilLayersToCurveHypotheses

theorem not_hasNode (S : WeilLayersToCurveHypotheses p) (h : IsWeil p g X) (ι : AlgebraicClosure K →+* PadicAlgCl p) :
    ¬Eigenforms.HasNode X ι := fun node => by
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

structure Inputs : Prop where
  galois : GaloisSteps
  converse : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (X : Extension K), IsProHyperbolic p X →
    IsPuncturedCurve p X → HasWeilLayers p X
  odd : ProPReciprocity
  two : WeilLayersToCurveHypotheses 2
  glue : ∀ (p : ℕ) [Fact p.Prime], PuncturedCurveOfCurveFillings p
  unique : PuncturedCurveIsUnique

namespace Inputs

theorem isCurve (H : Inputs) (h : IsWeil p g X) : IsCurve p X := by
  obtain rfl | odd := eq_or_ne p 2
  · exact H.two.isCurve h
  · exact (H.odd p g K X odd h.genus h.surface h.unmarked).1.2 h.layers

theorem reciprocity (H : Inputs) : ProPReciprocityAtEveryPrime := by
  intro p _ K _ _ X hX
  have h : IsPuncturedCurve p X ↔ HasWeilLayers p X :=
    ⟨H.converse p K X hX, fun weil => H.glue p K X hX fun _ _ _ F hg surface =>
      H.isCurve ⟨hg, surface, F.cuspGroups, fun _ V => weil _ (AnabelianReciprocityLaw.Weights.Filling.pullbackLayer F V)⟩⟩
  exact ⟨h, h.trans (Eigenforms.Towers.hasWeilLayers_iff_hasAutomorphicLayers p X H.galois),
    fun C C' => H.unique p K X C C' Fact.out hX⟩

theorem closed (H : Inputs) : ClosedProPReciprocityAtEveryPrime := by
  intro p g _ K _ _ X hg surface unmarked
  obtain ⟨weil, automorphic, unique⟩ := H.reciprocity p K X (isProHyperbolic_of_closed hg surface unmarked)
  have h : IsCurve p X ↔ IsPuncturedCurve p X :=
    ⟨fun ⟨C, hC⟩ => ⟨C, isGroupOfCurve_of_isGroupOf unmarked hC⟩, fun h => H.isCurve ⟨hg, surface, unmarked, weil.1 h⟩⟩
  exact ⟨h.trans weil, h.trans automorphic, fun C C' hC hC' =>
    unique C C' (isGroupOfCurve_of_isGroupOf unmarked hC) (isGroupOfCurve_of_isGroupOf unmarked hC')⟩

end Inputs

end MainClauses.AnabelianReciprocity.ProP.Dyadic
