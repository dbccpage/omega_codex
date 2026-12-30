import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.SectionAtPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.QuotientWeights

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.L0 (Qb)
variable (p : ℕ) [Fact p.Prime]

theorem isOpen_and_action_of_curveSurfaceGroup_act {F : Type} [Group F] [TopologicalSpace F] {G : Subgroup (padicAbsGaloisGroup p)} {H : Subgroup (padicInertiaSubgroup p)}
    {ρ1 : G →* MulAut F} {ρ : H →* MulAut F} (ha : CurveSurfaceGroup.Act p ρ1 ρ) : IsOpen (H : Set (padicInertiaSubgroup p)) ∧ isJointlyContinuousAction p H F ρ := by
  constructor
  · have e : (H : Set (padicInertiaSubgroup p)) = Subtype.val ⁻¹' (G : Set (padicAbsGaloisGroup p)) := Set.ext fun τ => ha.2.2.1 τ
    rw [e]
    exact ha.1.preimage continuous_subtype_val
  · let i : H → G := fun τ => ⟨((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (ha.2.2.1 τ).1 τ.2⟩
    have hi : Continuous i := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    refine (ha.2.1.comp (hi.prodMap continuous_id)).congr fun x => ?_
    show ρ1 (i x.1) x.2 = ρ x.1 x.2
    rw [ha.2.2.2 x.1 (i x.1) rfl]

variable (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  [TotallyDisconnectedSpace Q] {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))

theorem hypothesesPassToEquivariantQuotient_holds : hypothesesPassToEquivariantQuotient p Q a b := by
  intro hS E _ _ _ _ _ _ q G H ρ1' ρ' ρ1 hq hs he ha hT hW hL
  let i : H →* G := ((padicInertiaSubgroup p).subtype.comp H.subtype).codRestrict G fun τ => (ha.2.2.1 τ).1 τ.2
  have hQ : Topology.IsQuotientMap (Prod.map id q : G × E → G × Q) :=
    (isProperMap_id.prodMap hq.isProperMap).isClosedMap.isQuotientMap (continuous_id.prodMap hq)
      (Function.surjective_id.prodMap hs)
  have hb : CurveSurfaceGroup.Act p ρ1 (ρ1.comp i) :=
    ⟨ha.1, hQ.continuous_iff.2 ((hq.comp ha.2.1).congr fun x => he x.1 x.2), ha.2.2.1,
      fun τ σ h => congrArg ρ1 (Subtype.ext h)⟩
  have he' : ∀ (τ : H) (z : E), q (ρ' τ z) = (ρ1.comp i) τ (q z) := fun τ z => by
    rw [← ha.2.2.2 τ (i τ) rfl]
    exact he _ z
  obtain ⟨hH, hA⟩ := isOpen_and_action_of_curveSurfaceGroup_act p ha
  exact ⟨ρ1.comp i, hb, ⟨hS.1, hH, hS.2.1, ⟨g, a, b, hS.2.2⟩, (isOpen_and_action_of_curveSurfaceGroup_act p hb).2,
    GenusZeroAndOpenSubgroups.EquivariantQuotient.g1q_G1 ρ' _ q hq hs he' hS.1 (as_g1 hL)⟩, ClosedSurfaceTowers.Cv.weights_zero_one_of_surjective q hq hs he' hW,
    UniformWeights.Jet.metabelianJets_quotient p H E ρ' Q _ q hH hA hq hs he' hT⟩

end ProPGrothendieck
