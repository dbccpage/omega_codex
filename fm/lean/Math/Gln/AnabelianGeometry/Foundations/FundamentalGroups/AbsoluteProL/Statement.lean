import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.CharTwo

noncomputable section

namespace PadicSections
namespace G

def absHyp (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] : Prop :=
  l.Prime ∧ (l : ka₁) ≠ 0 ∧ (l : ka₂) ≠ 0 ∧ B.IsFunField ka₁ K₁ ∧ B.IsFunField ka₂ K₂

def AbsoluteProLAnabelianFunctionField : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂],
    absHyp l ka₁ ka₂ K₁ K₂ →
    ∀ al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l,
      ∃ th : M ka₂ K₂ l ≃+* M ka₁ K₁ l, ∀ (g : Gal ka₂ K₂ l) (x : M ka₂ K₂ l), al g (th x) = th (g x)

end G
end PadicSections

end
