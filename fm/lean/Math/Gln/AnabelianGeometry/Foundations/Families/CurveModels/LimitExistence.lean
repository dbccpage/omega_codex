import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.Existence
import Gln.AnabelianGeometry.Foundations.Assembly.Ultraproduct.LimitStatements

noncomputable section

namespace PadicSections
namespace G
namespace LimitDataExistence

theorem exists_limit_data_of_sequence : LimitIsomorphismProperties.LimitDataExist :=
  LimitDataExistence₂.limEx_of (fun U _ k L _ _ _ _ hs => UltralimitFunctionField.bounded_subfield_of_standard_family (U := U) (k := k) (L := L) hs)
    (fun U _ _ _ _ _ _ _ hs S hS => UltralimitFunctionField.limit_places_of_standard_family (U := U) hs S hS)
    (fun U _ _ _ A _ _ _ _ _ _ _ g p _ m b _ S nu ze Sf _ _ iota pl As _ _ =>
      UltralimitFunctionField.limitEmbeddingExistsGeneral_holds (U := U) (A := A) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As)
    (fun U _ _ _ _ _ _ _ _ _ _ _ g p _ m b _ S nu ze Sf _ _ iota pl As _ _ =>
      (UltralimitFunctionField.ultralimit_statements (U := U) (g := g) (p := p) (m := m) (b := b) (S := S) (nu := nu) (ze := ze)
        (Sf := Sf) (iota := iota) (pl := pl) (As := As)).2.2.1)

end LimitDataExistence
end G
end PadicSections
