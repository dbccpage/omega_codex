import Mathlib

namespace PadicSections
namespace G

open AdicCompletion in
theorem isPrecomplete_of_finite₂ {R : Type} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] : IsPrecomplete I M := by
  rw [← AdicCompletion.of_surjective_iff]
  intro y
  obtain ⟨t, rfl⟩ := ofTensorProduct_surjective_of_finite I M y
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul r x =>
    obtain ⟨s, rfl⟩ := AdicCompletion.of_surjective I R r
    refine ⟨s • x, ?_⟩
    rw [ofTensorProduct_tmul, map_smul]
    rw [← algebraMap_smul (AdicCompletion I R) s ((of I M) x)]
    rfl
  | add a b ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ⟨u + v, by rw [map_add, hu, hv, map_add]⟩

end G
end PadicSections
