import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaceCount.Statement
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaceCount.IntegralClosure

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open B GeometricTowerFields

theorem placeRestrictsToPlace_holds : PlaceRestrictsToPlace := by
  intro p K _ L' _ h x
  have hLL := GeometricFixesConstants.constantExtension_le_of_algebraMap_coe L' h
  have halg : Algebra.IsAlgebraic K L' :=
    ⟨fun y => (IntermediateField.isAlgebraic_iff).2 (Algebra.IsAlgebraic.isAlgebraic (y : HE.Cl K))⟩
  have hK : x.1.comap (algebraMap K L') ≠ ⊤ := valuationSubring_comap_ne_top_of_isAlgebraic₄ x.1 x.2.2
  refine ⟨?_, hK, ?_⟩
  · intro hT
    apply hK
    have e : x.1.comap (algebraMap K L') =
        (x.1.comap (IntermediateField.inclusion hLL).toRingHom).comap (algebraMap K (LL p K)) := by
      rw [ValuationSubring.comap_comap]; rfl
    rw [e, hT]
    ext a
    simp
  · intro ka _ _ _ c
    show algebraMap K L' (algebraMap ka K c) ∈ x.1
    have : Fintype ka := Fintype.ofFinite ka
    have hq : 1 < Fintype.card ka := Fintype.one_lt_card
    have hy : (algebraMap K L' (algebraMap ka K c)) ^ Fintype.card ka =
        algebraMap K L' (algebraMap ka K c) := by
      rw [← map_pow, ← map_pow, FiniteField.pow_card]
    apply valuationSubring_mem_of_isIntegral
    refine ⟨Polynomial.X ^ Fintype.card ka - Polynomial.X, ?_, ?_⟩
    · apply Polynomial.monic_X_pow_sub
      rw [Polynomial.degree_X]; exact_mod_cast hq
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X]
      rw [sub_eq_zero]
      exact hy

end FunctionFieldLFunctionRoots
end G
end PadicSections
