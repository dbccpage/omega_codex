import Gln.AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.DivisibleOfFixed
import Gln.AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.FixedOfDivisible

noncomputable section

namespace PadicSections
namespace G

open HE

theorem root_fixed_by_inertia_iff_dvd_divisor : RootInertiaFixedIffDivisorDvd := by
  intro p ka K _ _ _ _ _ L hL hctx
  obtain ⟨hp, -, hK, -, -, hF⟩ := hctx
  letI := SubfieldInclusionAlgebra hL
  haveI := charP_closure_of_algebra (K := K) p ka
  haveI := isAlgebraic_closure_over_subfield L hK
  intro n hn hpn f hf α hα
  constructor
  · intro H
    exact divisor_divisible_of_inertia_fixes_root p hp L hL hK hF hpn f hf α hα H
  · rintro ⟨D, hD⟩ w hw g hg hi
    exact inertia_fixes_root_of_divisor_divisible p hp L hL hF hn f hf α hα D hD w hw g hg hi

end G
end PadicSections

end
