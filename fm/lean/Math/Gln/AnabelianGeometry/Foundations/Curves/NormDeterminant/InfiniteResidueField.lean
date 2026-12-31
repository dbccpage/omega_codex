import Mathlib

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem isAlgClosed_residueField_valuationSubring₅ {Ω : Type} [Field Ω] [IsAlgClosed Ω] (O : ValuationSubring Ω) :
    IsAlgClosed (IsLocalRing.ResidueField O) := by
  refine IsAlgClosed.of_exists_root _ fun p hpm hirr => ?_
  have hl : p ∈ Polynomial.lifts (IsLocalRing.residue O) :=
    Polynomial.map_surjective _ IsLocalRing.residue_surjective p
  obtain ⟨q, hqp, hqd, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hpm
  have hdeg : (q.map (algebraMap O Ω)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (hqm.map _).ne_zero, hqm.natDegree_map, hqd]
    have := hirr.natDegree_pos
    exact_mod_cast this.ne'
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root _ hdeg
  have hint : IsIntegral O l := ⟨q, hqm, by rw [Polynomial.eval₂_eq_eval_map]; exact hl⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨IsLocalRing.residue O y, ?_⟩
  have h0 : q.eval y = 0 := by
    apply IsFractionRing.injective O Ω
    rw [map_zero, ← Polynomial.eval₂_at_apply, Polynomial.eval₂_eq_eval_map, hy]; exact hl
  rw [← hqp, Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero]

theorem infinite_residueField_of_isAlgClosed {Ω : Type} [Field Ω] [IsAlgClosed Ω] (O : ValuationSubring Ω) :
    Infinite (IsLocalRing.ResidueField O) := by
  have := isAlgClosed_residueField_valuationSubring₅ O
  infer_instance

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
