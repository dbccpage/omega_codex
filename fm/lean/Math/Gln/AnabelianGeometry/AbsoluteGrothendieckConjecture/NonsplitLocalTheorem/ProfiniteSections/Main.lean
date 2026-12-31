import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.ProfiniteSections.ContinuousSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.ProfiniteSections.ArtinSurjectivity

namespace AbsoluteGrothendieck.CrossedProductExtension.ProfiniteSections

theorem profinite_surjection_section : Sec_Cut := fun E G _ _ _ _ _ _ _ _ _ _ _ _ π C s0 hπ hs hC hs0 hs0π =>
  exists_continuous_section_extending E G π C s0 hπ hs hC hs0 hs0π

theorem artinSurjectivity_holds : Art_Cut := fun _ _ _ _ _ _ _ Φ hΦ T hT => exists_eq_aut_of_fixes_fixedField Φ hΦ T hT

end AbsoluteGrothendieck.CrossedProductExtension.ProfiniteSections
