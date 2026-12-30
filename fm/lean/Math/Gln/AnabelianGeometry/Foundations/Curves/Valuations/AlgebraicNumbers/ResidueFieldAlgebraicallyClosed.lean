import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.MultiplicationTable

noncomputable section

universe u

namespace PadicSections
namespace V

theorem residueFieldIsAlgClosed_holds : ResidueFieldIsAlgClosed₂.{u} := by
  intro E _ _ O
  refine IsAlgClosed.of_exists_root _ (fun p hmon hirr => ?_)
  obtain ⟨P, hPmap, hPdeg, hPmon⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective IsLocalRing.residue_surjective p) hmon
  have hinj : Function.Injective (algebraMap O E) := fun a b h => Subtype.ext h
  have hdeg : (P.map (algebraMap O E)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective hinj, hPdeg]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (P.map (algebraMap O E)) hdeg
  have hint : IsIntegral O α := ⟨P, hPmon, by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hα⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨IsLocalRing.residue O y, ?_⟩
  have hy0 : P.eval y = 0 := by
    apply hinj
    rw [map_zero, ← Polynomial.eval₂_at_apply, hy]
    rwa [Polynomial.IsRoot, Polynomial.eval_map] at hα
  rw [← hPmap, Polynomial.eval_map, Polynomial.eval₂_at_apply, hy0, map_zero]

end V
end PadicSections
