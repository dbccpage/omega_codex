import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPicardDivisibility.ExtensionOfPlaces

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

theorem exists_valuationSubring_algebraic_residue (Om : Type u) [Field Om] [IsAlgClosed Om] [CharZero Om] :
    ∃ O : ValuationSubring Om, (∀ c : Om, IsAlgebraic ℚ c → c ∈ O) ∧
      ∀ z ∈ O, ∃ c : Om, IsAlgebraic ℚ c ∧ O.valuation (z - c) < 1 := by
  have : IsAlgClosed (algebraicClosure ℚ Om) :=
    (algebraicClosure.isAlgClosure (F := ℚ) (E := Om)).isAlgClosed
  obtain ⟨O, h1, h2⟩ := ChevalleyPlaceExtension.chevalleyExtensionOfPlaces_holds (algebraicClosure ℚ Om) Om ⊥
    (Algebra.botEquiv (algebraicClosure ℚ Om) Om).toAlgHom
  refine ⟨O, fun c hc => ?_, fun z hz => ?_⟩
  · have hm : c ∈ algebraicClosure ℚ Om := mem_algebraicClosure_iff.2 hc
    have := (h1 ⟨algebraMap (algebraicClosure ℚ Om) Om ⟨c, hm⟩,
      Subalgebra.algebraMap_mem _ _⟩).1
    simpa using this
  · obtain ⟨c, hc⟩ := h2 z hz
    exact ⟨c, mem_algebraicClosure_iff.1 c.2, hc⟩

end K
end PadicSections

end
