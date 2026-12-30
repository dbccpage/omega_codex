import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.LinearEstimateStatement
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RankOneStatements
import Gln.AnabelianGeometry.Foundations.Curves.TorsionInjectivity.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.GaloisEquivariance

noncomputable section

namespace PadicSections
namespace G
namespace K



open PadicSections.B PadicSections.V PadicSections.G.V

theorem torsionDiscValues_of_residueDiscExpansion (hD : Api_Disc5G.{0}) : PadicSections.G.Z.DiscParameterValueInMaximalIdeal := by
  intro E _ O F _ _ Fb _ _ hE hP _hall G hND W hW t ht htu V hV hVW
  have htV : V.1.valuation t ≤ 1 := (V.1.valuation_le_one_iff _).2 (ht.2.2 V hVW)
  obtain ⟨a, ha⟩ := exists_value_of_deg_eq_one V hV htV
  obtain ⟨io, hio, -⟩ := hD E O F Fb hE hP G hND W hW t ht htu
  obtain ⟨h1, h2, -⟩ := hio.2.2.2.1 V hV hVW a ha
  exact ⟨a, h1, h2, ha⟩

end K
end G
end PadicSections
