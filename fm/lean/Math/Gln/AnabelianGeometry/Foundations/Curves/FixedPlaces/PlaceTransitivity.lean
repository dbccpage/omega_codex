import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.MatchingLemmas
import Gln.AnabelianGeometry.Foundations.Valuations.GaloisTransitivity.Main

noncomputable section

namespace PadicSections
namespace G

open IntermediateField

theorem exists_mem_conj_of_comap_fixedField_eq {F E : Type} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (H : Subgroup (E ≃ₐ[F] E)) (P Q : ValuationSubring E)
    (h : P.comap (algebraMap (fixedField H) E) = Q.comap (algebraMap (fixedField H) E)) :
    ∃ τ ∈ H, ∀ y, y ∈ Q ↔ τ.symm y ∈ P := by
  have : IsGalois (fixedField H) E := IsGalois.tower_top_of_isGalois F (fixedField H) E
  obtain ⟨σ', hσ'⟩ := galois_transitive_on_valuations_holds (fixedField H) E P Q h
  refine ⟨σ'.restrictScalars F, ?_, fun y => ?_⟩
  · exact (fixingSubgroup_fixedField H).le
      ((mem_fixingSubgroup_iff _ _).2 (fun x hx => σ'.commutes ⟨x, hx⟩))
  · rw [hσ', ValuationSubring.mem_comap]
    rfl

end G
end PadicSections
