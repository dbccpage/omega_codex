import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions

theorem surfaceSystem_top_of_isProPSurfaceGroup {p : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} {a b : Fin g → Q} (h : IsProPSurfaceGroup p a b) :
    SurfSys p ⊤ g (tp a) (tp b) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, fun P _ _ hP α β hr => ?_⟩
  · apply Subtype.ext
    rw [← Subgroup.coe_subtype, map_list_prod, List.map_ofFn]
    exact h2
  · obtain ⟨t, ⟨t1, t2, t3⟩, ht⟩ := h3 P hP α β hr
    refine ⟨t.comp (⊤ : Subgroup Q).subtype, ⟨t1.comp_continuous continuous_subtype_val, congrFun t2, congrFun t3⟩,
      fun u ⟨u1, u2, u3⟩ => ?_⟩
    have := ht (u.comp ((MonoidHom.id Q).codRestrict ⊤ fun _ => trivial))
      ⟨u1.comp_continuous (continuous_id.subtype_mk fun _ => trivial), funext u2, funext u3⟩
    rw [← this]
    rfl

theorem surfaceQuotientIsProfinite_holds : SurfaceQuotientIsProfinite := fun _ _ _ _ _ _ _ _ _ _ L _ _ _ _ _ _ _ _ _ hp hC hS hq =>
  have := hC.2.2.2.1
  have H := compact_totallyDisconnected_proP_of_qt L hq
  ⟨H.1, H.2.1, hp, H.2.2, surfaceSystem_top_of_isProPSurfaceGroup hS⟩
end ProPGrothendieck
