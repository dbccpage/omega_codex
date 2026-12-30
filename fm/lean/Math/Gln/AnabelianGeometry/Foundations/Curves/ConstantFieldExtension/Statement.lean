import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.Part06

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

def ConstantExtensionsExist : Prop := ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (m : ℕ), B.IsFunField ka K → 1 ≤ m →
  ∃ (ka' K' : Type) (_ : Field ka') (_ : Field K') (_ : Algebra ka' K') (_ : Algebra ka ka') (_ : Algebra K K'), ∃ bl, Cx1 ka K ka' K' m bl
def BC0Gen : Prop := ∀ (ka K ka' K' : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] [Field ka'] [Field K'] [Algebra ka' K'] [Algebra ka ka']
  [Algebra K K'] (m : ℕ) bl (g : ℤ), B.IsFunField ka K → Cx1 ka K ka' K' m bl → 1 ≤ m → B.IsGenus ka K g → B.IsGenus ka' K' g
def ConstantExtensionPlaceDegrees : Prop := ∀ (ka K ka' K' : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] [Field ka'] [Field K'] [Algebra ka' K'] [Algebra ka ka']
  [Algebra K K'] (m : ℕ) bl, B.IsFunField ka K → Cx1 ka K ka' K' m bl → 1 ≤ m →
  ∀ y, y.deg * Nat.gcd m (bl y).deg = (bl y).deg ∧ ∀ t, B.IsUnif (bl y) t → B.IsUnif y (algebraMap K K' t)
def BC0Fib : Prop := ∀ (ka K ka' K' : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] [Field ka'] [Field K'] [Algebra ka' K'] [Algebra ka ka']
  [Algebra K K'] (m : ℕ) bl, B.IsFunField ka K → Cx1 ka K ka' K' m bl → 1 ≤ m → ∀ x, {y | bl y = x}.ncard = Nat.gcd m x.deg

theorem constantExtension_of_exists_of_genus_of_degrees_of_fibre (hE : ConstantExtensionsExist) (hG : BC0Gen) (hP : ConstantExtensionPlaceDegrees) (hF : BC0Fib) : BC0 := by
  intro ka K _ _ _ _ g m hK hg hm
  obtain ⟨ka', K', i1, i2, i3, i4, i5, bl, hC⟩ := hE ka K m hK hm
  exact ⟨ka', K', i1, i2, i3, i4, i5, bl, hC, hG ka K ka' K' m bl g hK hC hm hg,
    hP ka K ka' K' m bl hK hC hm, hF ka K ka' K' m bl hK hC hm⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
