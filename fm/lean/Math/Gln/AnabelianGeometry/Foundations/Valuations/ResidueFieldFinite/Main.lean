import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFieldFinite.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFieldFinite.SmallElement
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFieldFinite.FiniteDegree
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFieldFinite.DimensionBound

namespace PadicSections
namespace G

open B

theorem placeResidueFieldFinite_holds : PlaceResidueFieldFinite := by
  intro ka K _ _ _ hK V
  obtain ⟨x, -, halg⟩ := hK.2.1
  obtain ⟨z, hz, hz0, hzm⟩ := exists_mem_ne_zero_valuation_lt_one V _ halg
  haveI := finiteDimensional_adjoin_of_valuation_lt_one V hK.1 halg hz hz0 hzm
  exact finiteDimensional_quotient_placeMaximalSubmodule V hz0 hzm

end G
end PadicSections
