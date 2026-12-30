import Gln.AnabelianGeometry.SectionConjecture.Statement.ConstantReduction

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂

def Canon : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (g : ℕ), IsCurve k F → genus k F = g →
  ∃ π : Place k F → F,
    (∀ w, ord w.1 (π w) = 1 ∧ KaehlerDifferential.D k F (π w) ≠ 0 ∧ (∀ ω : Ω[F⁄k], ∃ c : F, ω = c • KaehlerDifferential.D k F (π w)) ∧
      ∀ b ∈ w.1, ∃ c ∈ w.1, KaehlerDifferential.D k F b = c • KaehlerDifferential.D k F (π w)) ∧
    ∀ ω : Ω[F⁄k], ω ≠ 0 → ∃ W : Place k F →₀ ℤ,
      (∀ w (c : F), ω = c • KaehlerDifferential.D k F (π w) → W w = ord w.1 c) ∧ W.sum (fun _ n => n) = 2 * (g : ℤ) - 2

end SectionsAndComplements.FunctionField₂
