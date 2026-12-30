import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CyclotomicCharacterPeriods.ThetaNorms

namespace AbsoluteGrothendieck.CyclotomicCharacterPeriods
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.T1 Polynomial
noncomputable section

theorem cyclotomicWittMapValues_holds (p : ℕ) [Fact p.Prime] (k : ℕ) : cyclotomicWittMapValues p k where
  phi_z := cyclotomicWittFrobenius_root
  frobenius_teichmuller₈ := frobenius_teichmullerLift
  act_z := cyclotomicWittAction_root
  act_of := cyclotomicWittAction_of
  actTeichmuller := action_teichmullerLift
  act_phi := cyclotomicWittAction_frobenius
  red_z := cyclotomicWittReduction_root
  reduction_teichmuller₃ := reduction_teichmullerLift
  red_phi := cyclotomicWittReduction_frobenius
  th_z := cyclotomicWittTheta_root
  th_of := cyclotomicWittTheta_of
  theta_teichmuller₂ := theta_teichmullerLift_eq_untilt
  th_le := norm_cyclotomicWittTheta_le_one
  th_act := fun η hη σ a hσ => cyclotomicWittTheta_action η hη σ a hσ
  pi_norm := primitiveRoot_sub_one_ne_zero_norm_lt_one_norm_eq

end
end AbsoluteGrothendieck.CyclotomicCharacterPeriods
