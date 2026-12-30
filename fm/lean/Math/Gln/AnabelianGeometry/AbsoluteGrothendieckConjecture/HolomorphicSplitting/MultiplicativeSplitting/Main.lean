import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.MultiplicativeSplitting.ExponentialProducts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.MultiplicativeSplitting.BoundedHolomorphicAlgebra

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting.MultiplicativeSplitting
open NormedSpace

theorem factorisationProperty_near_one : FactorisationProperty := by
  intro E _ _ _ U V hU hV hS
  haveI := completeSpace_boundedHolomorphic (E := E) U hU
  haveI := completeSpace_boundedHolomorphic (E := E) V hV
  haveI := completeSpace_boundedHolomorphic (E := E) (U ∩ V) (hU.inter hV)
  obtain ⟨δ, hδ, h⟩ := exists_eq_exp_mul_exp_of_near_one (res (E := E) U (U ∩ V) Set.inter_subset_left)
    (res (E := E) V (U ∩ V) Set.inter_subset_right) (by
      intro z
      obtain ⟨l, r, hl, hr, hz⟩ := hS _ (boundedHolomorphic_ex _ z)
      obtain ⟨x, hx⟩ := exists_HH_of_boundedHolomorphic U l hl
      obtain ⟨y, hy⟩ := exists_HH_of_boundedHolomorphic V r hr
      refine ⟨x, y, Subtype.ext (BoundedContinuousFunction.ext fun w => ?_)⟩
      have h1 := hz w.1 w.2
      rw [extendBounded_apply_of_mem _ _ w.1 w.2] at h1
      refine h1.trans ?_
      rw [← hx ⟨w.1, w.2.1⟩, ← hy ⟨w.1, w.2.2⟩]
      rfl)
  refine ⟨δ / 2, half_pos hδ, fun T hT hb => ?_⟩
  obtain ⟨z, hz⟩ := exists_HH_of_boundedHolomorphic (U ∩ V) T ⟨hT, δ / 2 + ‖(1 : E)‖, fun u hu => by
    have h1 := norm_add_le (T u - 1) 1
    rw [sub_add_cancel] at h1
    linarith [hb u hu]⟩
  have hn : ‖z - 1‖ ≤ δ / 2 := by
    refine (BoundedContinuousFunction.norm_le (f := (z - 1).1) (half_pos hδ).le).mpr fun w => ?_
    have h1 : (z - 1).1 w = z.1 w - 1 := rfl
    rw [h1, hz]
    exact hb w.1 w.2
  obtain ⟨x, y, hxy⟩ := h z (by linarith)
  refine ⟨ex U x.1, ex V y.1, boundedHolomorphic_ex U x, boundedHolomorphic_ex V y, fun u hu => ?_⟩
  have h1 : T u = ev (U ∩ V) ⟨u, hu⟩ z := (hz ⟨u, hu⟩).symm
  rw [h1, hxy, map_mul, ringHom_map_banachExp_of_continuous _ (continuous_eval_boundedHolomorphic _ _), ringHom_map_banachExp_of_continuous _ (continuous_eval_boundedHolomorphic _ _),
    ← restrict_boundedHolomorphic_apply U (U ∩ V) Set.inter_subset_left x ⟨u, hu⟩, ← restrict_boundedHolomorphic_apply V (U ∩ V) Set.inter_subset_right y ⟨u, hu⟩]
  rfl

end AbsoluteGrothendieck.BanachHolomorphicSplitting.MultiplicativeSplitting
