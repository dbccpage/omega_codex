import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.ChoiceOfNet

namespace PadicSections
namespace G

open PadicSections.B

variable (k F : Type) [Field k] [Field F] [Algebra k F]

def GeneratorsSeparatePlaces : Prop := IsFunField k F → IsAlgClosed k → ∀ u v : F,
  IntermediateField.adjoin k ({u, v} : Set F) = ⊤ →
    {x : HPlace k F | ∃ x' : HPlace k F, x' ≠ x ∧ ∃ a b : k,
      x.1.valuation (u - algebraMap k F a) < 1 ∧ x.1.valuation (v - algebraMap k F b) < 1 ∧
      x'.1.valuation (u - algebraMap k F a) < 1 ∧ x'.1.valuation (v - algebraMap k F b) < 1}.Finite

end G
end PadicSections
