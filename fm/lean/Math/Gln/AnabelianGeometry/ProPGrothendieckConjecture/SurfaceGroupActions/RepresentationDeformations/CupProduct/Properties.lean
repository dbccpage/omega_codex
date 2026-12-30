import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.TraceFormula

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open Matrix

theorem ck : CupProductAlgebra := by
  intro A n _ _ _ g
  refine ⟨cup_one_eq_trace_mu, fun r x y hr => ⟨?_, ?_, fun B _ f => cup_map₂ f r x y hr, fun P => cup_ad_comp r x y hr P,
    fun i D => isUnit_du_of_forall_isUnit r D hr i, isLinearMap_snd_cup_du r x y hr, fun x' y' => snd_cup_du_leibniz r x y hr x' y', fun Z => cup_inner_derivation_snd_eq_zero r x y hr Z⟩,
    fun G _ a b r D D' hrel hD hD' => ⟨cy_trace_cup_product r hD hD', cup_eq_cv_trace r hD hD' a b hrel⟩⟩
  · obtain ⟨W, e⟩ := exists_bilinear_eq_cup r hr
    rw [show cup r x = W x from funext (e x)]; exact (W x).isLinear
  · obtain ⟨W, e⟩ := exists_bilinear_eq_cup r hr
    rw [show (cup r · y) = W.flip y from funext fun x => e x y]; exact (W.flip y).isLinear

end ProPGrothendieck.SurfaceGroupOuterActions.B
