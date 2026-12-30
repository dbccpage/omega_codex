import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements

namespace PadicSections
namespace G

theorem closedRankOne_of_isClosedEquicharValuedField {E : Type} [Field E] {O : ValuationSubring E} (h : IsClosedEquicharRankOneValuedField E O) :
    ClosedRk1G E O :=
  ⟨h.1, h.2.2.2.2, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem isClosedEquicharValuedField_of_closedRankOne {E : Type} [Field E] {O : ValuationSubring E} (h : ClosedRk1G E O) :
    IsClosedEquicharRankOneValuedField E O :=
  ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, h.2.1⟩

theorem isClosedEquicharValuedField_iff_closedRankOne {E : Type} [Field E] {O : ValuationSubring E} : IsClosedEquicharRankOneValuedField E O ↔ ClosedRk1G E O :=
  ⟨closedRankOne_of_isClosedEquicharValuedField, isClosedEquicharValuedField_of_closedRankOne⟩

end G
end PadicSections
