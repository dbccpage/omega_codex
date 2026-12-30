import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.Part06

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def UnitRootCharacterConstantExtension : Prop := HX1 fun p _ _ _ _ _ _ _ _ _ _ _ m bl Z Z' => ∀ (O : Type) [CommRing O] (π : O) α U, (∀ z ∈ Z, z.deg = 1) → IsHausdorff (Ideal.span {π}) O → π ∣ (p : O) → IsIdeleClassCharacterWithValues π Z α U →
  ∃ U', IsIdeleClassCharacterWithValues π Z' (fun y => α (bl y) ^ (m * y.deg / (bl y).deg)) U' ∧ ∀ y ∈ Z', (bl y).deg = 1 → ∀ ex V, LcV (bl y) ex U V → VCb p V → ∃ ex' V', LcV y ex' U' V' ∧ IsNormTraceLift V V'
def ConstantExtensionReduction : Prop := HeckeCharacterHasGaloisCharacter → BC0 → BCw → UnitRootCharacterConstantExtension → J4 → OEx → TestDataMainReduction

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
