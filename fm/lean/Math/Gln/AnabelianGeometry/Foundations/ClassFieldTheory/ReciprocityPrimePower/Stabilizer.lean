import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityPrimePower.Defs
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.ValuationUnits
import Gln.AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Valuations.KummerInertia.TameCharacter

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

theorem unramifiedCharacterTrivialOnStabilizer_holds : UnramifiedCharacterTrivialOnStabilizer := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK et het hin w hw s hs hsw
  apply hin w hw s
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  haveI hAlg : Algebra.IsAlgebraic (constantExtensionSubfield p K) (Cl K) := isAlgebraic_closure_over_subfield (constantExtensionSubfield p K) (fun a => constantExtensionSubfield_K a)
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  obtain ⟨hAC, hF⟩ := isFunField_constantExtension₂ (ka := ka) hp hK
  haveI := hAC
  have hk : ∀ a, s a ∈ w ↔ a ∈ w := fun a => by
    have h1 : s a ∈ act s w ↔ s a ∈ w := by rw [hsw]
    rw [← h1]
    unfold act
    rw [ValuationSubring.mem_comap]
    simp
  let σ : Cl K ≃ₐ[constantExtensionSubfield p K] Cl K := { s.toRingEquiv with commutes' := fun z => hs (z : Cl K) z.2 }
  exact ⟨hk, fun a ha => valuation_algEquiv_sub_self_lt_one hF w (PlaceBelowValuation p hp (constantExtensionSubfield p K) (constantExtensionSubfield_k p K) w hw)
    (placeBelowValuation_val p hp (constantExtensionSubfield p K) (constantExtensionSubfield_k p K) w hw) σ (fun y => hk y) a ha⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
