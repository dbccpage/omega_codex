import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Characters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.KummerCocycle

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
theorem t2_holds : T2 := by
  intro p _ E _ _ _ _ r k hp rc ro kc co
  let f : padicAbsGaloisGroup p → ℂ_[p] := fun σ => k (Function.invFun r σ)
  have e : ∀ a, f (r a) = k a := fun a => by
    have h : r (Function.invFun r (r a)) = r a := Function.invFun_eq ⟨a, rfl⟩
    have := (co a (a⁻¹ * Function.invFun r (r a))).1
    rwa [(co _ a).2 (show r (a⁻¹ * _) = 1 by rw [map_mul, map_inv, h, inv_mul_cancel]), show r a • (0 : ℂ_[p]) = 0 from smul_zero (r a), mul_zero, add_zero, mul_inv_cancel_left] at this
  have c : Continuous r.rangeRestrict := rc.subtype_mk _
  obtain ⟨β, hβ⟩ := tateTwist_cocycle_isCoboundary hp r.range ro f (continuousOn_iff_continuous_domRestrict.2
    ((c.isClosedMap.isQuotientMap c r.rangeRestrict_surjective).continuous_iff.2 (kc.congr fun a => (e a).symm))) (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      rw [← map_mul, e, e, e, (co a b).1])
  refine ⟨-β, fun a => ?_⟩
  have := hβ _ ⟨a, rfl⟩
  rw [e] at this
  rw [show r a • -β = -(r a • β) from smul_neg (r a) β]
  linear_combination this
end ProPGrothendieck.HyperbolicCurves
