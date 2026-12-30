import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.Preliminaries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.Assembly.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.AbelianCover.GaloisOverLine
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CurveQuotient.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineGroupQuotient.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CuspExponent.Main

namespace AbsoluteGrothendieck.LocalLinesDensityOne

theorem uniform_cusp_exponent_holds : Unif_Cut := Un.uniform_cusp_exponent_of_kummer kummer_character_holds₂
theorem w88_T2 : T2_Cut := Un.t2_of_kum kummer_character_holds₂
variable (p : ℕ) [Fact p.Prime]
theorem w88_Kap : Kap_Cut p := AbelianCover.abelianCover_kap p
theorem curve_quotient_is_line_holds : Quo_Cut p := CurveQuotient.curve_quotient_is_line p
theorem cover_galois_over_line_holds : Tw_Cut p := AbelianCover.cover_galois_over_line p (w88_Plc p) (curve_quotient_is_line_holds p)
theorem lineGroupFromField_holds : LineGroupFromField p := LineGroupQuotient.lineGroupFromField_main p
theorem coverToLineLocal_of (h : T1_Cut p) : CoverToLineLocal p :=
  MarkedLineAssembly.as_lp p (localTheoremOpenSubgroup_holds p) (descentTheorem_holds₆ p) (w88_Kap p) (cover_galois_over_line_holds p) (lineGroupFromField_holds p) h uniform_cusp_exponent_holds w88_T2

end AbsoluteGrothendieck.LocalLinesDensityOne
