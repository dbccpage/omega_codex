import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

def PicAny : Prop :=
  ∀ (ka F : Type) [Field ka] [Field F] [Algebra ka F] (p l : ℕ) (g : ℤ),
    IsAlgClosed ka → Countable ka → p.Prime → CharP ka p → l.Prime → l ≠ p →
    B.IsFunField ka F → B.IsGenus ka F g →
      PicHyp ka F ∧ Nat.card (B.Pic0Tors ka F l) = l ^ (2 * g.toNat)

def PicAll : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (p l : ℕ) (g : ℤ),
    IsAlgClosed K → p.Prime → CharP K p → l.Prime → l ≠ p →
    B.IsFunField K F → B.IsGenus K F g →
      PicHyp K F ∧ Nat.card (B.Pic0Tors K F l) = l ^ (2 * g.toNat)

end UltralimitFunctionField
end G
end PadicSections
