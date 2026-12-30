import Gln.AnabelianGeometry.Foundations.Valuations.RadicalExtension.DirectedUnion
import Gln.AnabelianGeometry.Foundations.Valuations.RadicalExtension.SimpleRadical

namespace PadicSections
namespace G

variable (p : ℕ) (ka E A : Type) [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

theorem placeUniqueOverRadicalField_holds : PlaceUniqueOverRadicalField p ka E A := by
  intro hS W W' _ _ s t ht htv hpar hag x hx
  have hp : p.Prime := hS.1
  have : IsAlgClosed A := hS.2.2.2.2.isAlgClosed
  have hF : ∀ a : A, IsFrobeniusPeriodicConstant p A a → a ∈ ConstantsAdjoinFinset p E A s :=
    fun a ha => IntermediateField.subset_adjoin E _ (Or.inl ha)
  obtain ⟨z, N, hN, hz, hzx⟩ := exists_root_mem_adjoin_of_mem_radicalField hp _ hF hx
  exact mem_iff_mem_on_adjoin_radical W W' _ hag ht htv hpar hN hz hzx

end G
end PadicSections
