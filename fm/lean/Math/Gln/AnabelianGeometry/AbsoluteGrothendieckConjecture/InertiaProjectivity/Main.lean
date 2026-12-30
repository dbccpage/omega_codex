import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.ProjectivityFromCohomologyVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Hilbert90.SecondCohomologyVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionConsequences.SpecialLiftConsequence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.GenusZeroExtensions.Main

namespace AbsoluteGrothendieck.InertiaProjectiveLifting
variable (p : ℕ) [Fact p.Prime]

theorem inertiaProjectiveProP_holds : InertiaProjectiveProP p := inertiaProjectiveProP_of_h2Vanishing p (Hilbert90₂.secondCohomologyVanishing_holds p)

theorem marked_extension_has_section_at_cusp : SecAuxiliaryStatement p := SectionConsequences.twistedActionsComparison_of_inertiaProjectiveProP p (inertiaProjectiveProP_holds p)

theorem conditions_independent_of_section : IndependenceStatement₂ p := SectionConsequences.cuspClassesIndependent_holds p

theorem special_lift_exists : LiftingStatement p := special_lift_of_inertiaProjectiveProP p (inertiaProjectiveProP_holds p)

theorem closedCaseCyclotomicH2_holds : ClosedCaseCyclotomicH2 p := SectionConsequences.closedCaseCyclotomicH2_of_special_lift p (special_lift_exists p)

theorem noStableClassCyclotomicH2_holds : UnderNoStableClassCyclotomicH2 p := SectionConsequences.u0h_of p (special_lift_exists p)

theorem markedExtensionGenusZero_of_marked_actions (hG0 : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStatement p) (hDZ : AbsoluteGrothendieck.MagnusFoxCusps.ConditionDOfWCuspidal p) : MarkedExtensionGenusZero p :=
  Ext0.markedExtensionGenusZero_of_weights p (inertiaProjectiveProP_holds p) hG0 hDZ

end AbsoluteGrothendieck.InertiaProjectiveLifting
