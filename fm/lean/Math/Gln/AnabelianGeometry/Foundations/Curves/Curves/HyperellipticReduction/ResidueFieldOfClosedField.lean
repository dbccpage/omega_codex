import Mathlib

open Polynomial

namespace PadicSections
namespace K

universe u

theorem valuationSubring_mem_of_isIntegral₂ {Om : Type u} [Field Om] (O : ValuationSubring Om) (z : Om)
    (hz : IsIntegral O z) : z ∈ O := by
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := Om)).1 hz
  rw [← hy]; exact y.2

theorem isAlgClosed_residueField_valuationSubring₇ {Om : Type u} [Field Om] [IsAlgClosed Om] (O : ValuationSubring Om) :
    IsAlgClosed (IsLocalRing.ResidueField O) := by
  refine IsAlgClosed.of_exists_root _ fun p hmo hirr => ?_
  have hl : p ∈ Polynomial.lifts (IsLocalRing.residue O) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => IsLocalRing.residue_surjective (p.coeff n)
  obtain ⟨q, hq, hdeg, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hmo
  have hqd : (q.map (algebraMap O Om)).degree ≠ 0 := by
    rw [hqm.degree_map, hdeg]; exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hqd
  have hint : IsIntegral O z := ⟨q, hqm, by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hz⟩
  have hm := valuationSubring_mem_of_isIntegral₂ O z hint
  refine ⟨IsLocalRing.residue O ⟨z, hm⟩, ?_⟩
  have h0 : q.eval (⟨z, hm⟩ : O) = 0 := by
    apply Subtype.ext
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hz
    change algebraMap O Om (q.eval _) = algebraMap O Om 0
    rw [Polynomial.eval, Polynomial.hom_eval₂, map_zero, RingHom.comp_id]
    exact hz
  rw [← hq, Polynomial.eval_map, Polynomial.eval₂_hom, h0, map_zero]

end K
end PadicSections
