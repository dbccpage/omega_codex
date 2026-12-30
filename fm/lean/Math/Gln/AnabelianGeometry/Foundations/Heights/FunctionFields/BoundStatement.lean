import Gln.AnabelianGeometry.Foundations.Heights.FunctionFields.Defs

namespace PadicSections
namespace G
namespace Sa

open B Classical

noncomputable section

def PlaceOrderProperties : Prop := ForallOddCharFunctionField fun _ k F _ _ _ => ∀ V : HPlace k F, (∃ t, IsUnif V t ∧ placeOrder₅ k V t = 1) ∧ (∀ c : k, placeOrder₅ k V (algebraMap k F c) = 0) ∧ ∀ x y : F, x ≠ 0 → y ≠ 0 →
  placeOrder₅ k V (x * y) = placeOrder₅ k V x + placeOrder₅ k V y ∧ placeOrder₅ k V x⁻¹ = -placeOrder₅ k V x ∧ (placeOrder₅ k V x ≤ placeOrder₅ k V y ↔ V.1.valuation y ≤ V.1.valuation x) ∧ (0 ≤ placeOrder₅ k V x ↔ x ∈ V.1) ∧
  (x + y ≠ 0 → min (placeOrder₅ k V x) (placeOrder₅ k V y) ≤ placeOrder₅ k V (x + y)) ∧ (placeOrder₅ k V x < placeOrder₅ k V y → placeOrder₅ k V (x + y) = placeOrder₅ k V x)
def PlaceOrderPropertiesOfDegreeZero : Prop := PrincipalDivisorDegreeZero₇ → PlaceOrderProperties

end

end Sa
end G
end PadicSections
