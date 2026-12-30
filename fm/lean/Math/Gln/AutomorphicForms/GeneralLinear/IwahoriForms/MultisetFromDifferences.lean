import Gln.AutomorphicForms.GeneralLinear.WhittakerRays.Statement

open RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.IwahoriForms
open GeneralLinearForms.SatakeSystemBackground

def St_fix : Prop := ∀ (Q : ℝ) (α β : Multiset ℂ), 1 < Q → (0 : ℂ) ∉ α → (0 : ℂ) ∉ β →
  (∀ z : ℂ, z ≠ 0 → (α.count z : ℤ) - α.count (z / Q) = (β.count z : ℤ) - β.count (z / Q)) → α = β

end GeneralLinearForms.IwahoriForms
