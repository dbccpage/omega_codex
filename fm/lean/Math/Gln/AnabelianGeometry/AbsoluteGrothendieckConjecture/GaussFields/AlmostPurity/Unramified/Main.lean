import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Unramified.FirstApproximation

namespace AbsoluteGrothendieck.GaussFields.AlmostPurity₂

theorem almostPurityUnramifiedStep_holds : almostPurityUnramifiedStep := by
  intro N _ p hp v K L F x hKL hxL hx hp0 _ hFc hFx hF' hgen hKδ
  obtain ⟨δ, hδ, hK⟩ := hKδ
  exact unramifiedStep_of_approx_poly_in_pow p hp.out v K L F x hKL hxL hx hp0 hFc hFx hF' hgen δ hδ hK
    (exists_poly_in_pow_approx_simple_root p hp.out v K F x hx hp0 hFc hFx hF')

end AbsoluteGrothendieck.GaussFields.AlmostPurity₂
