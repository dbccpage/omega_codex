import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartGrowth.PullbackCharacter
import Gln.AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.PlaceBelow

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem exists_place_constantExtension_over_subfield {K : Type} [Field K] {p : ℕ} (hp : p.Prime) [CharP (HE.Cl K) p]
    (K1 : IntermediateField K (HE.Cl K)) (hKN : ∀ z ∈ K1, z ∈ constantExtensionSubfield p K) (x : ValuationSubring K1)
    (hx : x ≠ ⊤) :
    letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
    ∃ P : B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K), ∀ z : K1,
      z ∈ x ↔ (⟨(z : HE.Cl K), hKN _ z.2⟩ : constantExtensionSubfield p K) ∈ P.1 := by
  have : Algebra.IsAlgebraic (constantExtensionSubfield p K) (HE.Cl K) := isAlgebraic_closure_over_subfield (constantExtensionSubfield p K) (fun a => constantExtensionSubfield_K a)
  obtain ⟨W, hmem, -⟩ := exists_valuationSubring_closure_extending K1 x
  have hWt : W ≠ ⊤ := by
    intro h
    apply hx
    ext z
    simp only [ValuationSubring.mem_top, iff_true]
    rw [hmem, h]
    trivial
  refine ⟨PlaceBelowValuation p hp (constantExtensionSubfield p K) (constantExtensionSubfield_k p K) W hWt, fun z => ?_⟩
  rw [← placeBelowValuation_val p hp (constantExtensionSubfield p K) (constantExtensionSubfield_k p K) W hWt, ValuationSubring.mem_comap, hmem]
  rfl

end FunctionFieldLFunctionRoots
end G
end PadicSections
