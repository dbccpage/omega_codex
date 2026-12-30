import Gln.ForMathlib.Field.Point.Specialization
import Gln.ForMathlib.Valuation.Basic
import Gln.ForMathlib.Valuation.IntegralClosure.Basic

namespace FunctionField

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K] {A B : Subalgebra k K}
  {O : ValuationSubring K}

theorem mem_normalization {a : K} : a ∈ normalization A ↔ IsIntegral A a := Iff.rfl

theorem le_normalization (A : Subalgebra k K) : A ≤ normalization A :=
  fun a ha ↦ mem_normalization.2 (isIntegral_algebraMap (x := (⟨a, ha⟩ : A)))

theorem mem_normalization_iff {a : K} :
    a ∈ normalization A ↔ ∀ O : ValuationSubring K, (A : Set K) ⊆ O → a ∈ O := by
  simp [mem_normalization, isIntegral_iff_forall_mem_valuationSubring, Set.subset_def]

theorem normalization_subset_iff : (normalization A : Set K) ⊆ O ↔ (A : Set K) ⊆ O :=
  ⟨fun h _ ha ↦ h (le_normalization A ha), fun h _ ha ↦ mem_normalization_iff.1 ha O h⟩

instance : IsIntegrallyClosedIn (normalization A) K :=
  inferInstanceAs (IsIntegrallyClosedIn (integralClosure A K) K)

theorem normalization_le [IsIntegrallyClosedIn B K] (hAB : A ≤ B) : normalization A ≤ B :=
  fun _ ha ↦ Subring.isIntegrallyClosedIn_iff.1 ‹_›
    (ha.map_of_comp_eq (Subalgebra.inclusion hAB).toRingHom (.id K) rfl)

end FunctionField
