import Mathlib

namespace PadicSections.G.HR

open Polynomial IsLocalRing

theorem isAlgClosed_residueField_valuationSubring₄ {N : Type*} [Field N] [IsAlgClosed N] (O : ValuationSubring N) :
    IsAlgClosed (ResidueField O) := by
  refine IsAlgClosed.of_exists_root _ fun p hm hirr => ?_
  obtain ⟨q, hq, hdeg, hqm⟩ := lifts_and_degree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => residue_surjective _) hm
  have hinj : Function.Injective (algebraMap O N) := Subtype.val_injective
  have hd : (q.map (algebraMap O N)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective hinj, hdeg]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ hd
  have hint : IsIntegral O y := ⟨q, hqm, by rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hy⟩
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨residue O z, ?_⟩
  have h0 : q.eval z = 0 := by
    apply hinj
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, hz]
    rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hy
  rw [← hq, Polynomial.eval_map, Polynomial.eval₂_hom, h0, map_zero]

end PadicSections.G.HR
