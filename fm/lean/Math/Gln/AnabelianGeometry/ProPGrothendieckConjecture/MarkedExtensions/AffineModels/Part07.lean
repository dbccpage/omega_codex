import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.DenseActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ZariskiDensity.HyperellipticTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.BadPlacesOverConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.M
open ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
theorem groupOfModel_holds : ProPGrothendieck.MarkedExtensions₂.M.GroupOfModel := by
  intro p _ Y k _ _ _ T hF L _ _ _ B η hB hl
  obtain ⟨E, _, _, _, _, _, j, π, κ, Φ, h5, h6, h7, h9, hκ, ov, -, su⟩ := SurfaceZariskiDensity.tower_isAlgebraic_and_exists_lift_of_Ov T L B hB
  obtain ⟨ε, hε⟩ := (AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupExists_holds p k (RatFunc k) (AlgebraicClosure (RatFunc k)) ∅).1
  have := SurfaceActionWeightCriterion.totallyDisconnectedSpace_of_extension j π h5 h6 h7 h9
  obtain ⟨-, s1, s2⟩ := Y.sf
  have eq : ∀ e (c : Y.Q → Y.Q), (∀ q, j (c q) = e * j q * e⁻¹) → c = κ e := fun e c h => funext fun q => h6 (by rw [h, hκ])
  refine ⟨E, _, _, {}, ⟨⟨Y.a, Y.b, Fin.elim0, Y.pro, by simpa [CuspidalExtension.rel, ProPGrothendieck.rel] using s1, fun D _ _ d u v w h => by
      simpa [funext_iff] using s2 D d u v (by simpa [CuspidalExtension.rel, ProPGrothendieck.rel] using h)⟩, ⟨j, h5⟩, ⟨π, h7⟩, h6, fun s => ?_, SetLike.ext_iff.1 h9, fun e σ h => ⟨fun i => i.elim0, fun l m _ _ => ?_⟩⟩,
    rfl, rfl, fun s c => ⟨?_, ?_⟩⟩
  · obtain ⟨τ, c, o⟩ := hl s
    exact (su s τ c o).imp fun _ => And.left
  · obtain rfl := eq e σ h
    exact (SurfaceActionWeightCriterion.h2_action_iff_forall_om_comp_eq_mul Y.a Y.b (κ e) _).1 (SurfaceZariskiDensity.actsOnSecondHomologyBy_cyclotomicCharacter_of_Ov η T hF hε (σ := (π e).toRingEquiv) ⟨(ov e).1, (ov e).2.1, by simp⟩) l.toMonoidHom m.toMonoidHom l.continuous m.continuous
  · rintro ⟨e, rfl, h⟩
    exact ⟨_, _, ov e, eq e c h⟩
  · rintro ⟨τ, c, o, rfl⟩
    obtain ⟨e, a, rfl⟩ := su s τ c o
    exact ⟨e, a, hκ e⟩
end ProPGrothendieck.MarkedExtensions₂.M
