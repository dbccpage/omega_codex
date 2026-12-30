import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionAnyRank.Statements

noncomputable section

namespace PadicSections
namespace G

theorem isAlgClosed_residueField_valuationSubring₃ {k : Type} [Field k] [IsAlgClosed k] (O : ValuationSubring k) :
    IsAlgClosed (IsLocalRing.ResidueField O) := by
  refine IsAlgClosed.of_exists_root _ fun P hmon hirr => ?_
  obtain ⟨q, hqmap, hqdeg, hqmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts P).2 (Polynomial.map_surjective _ IsLocalRing.residue_surjective P)) hmon
  have hP : P.natDegree ≠ 0 :=
    (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)).ne'
  have hqk : (q.map (algebraMap O k)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree ((hqmon.map _).ne_zero), hqmon.natDegree_map, hqdeg]
    exact_mod_cast hP
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hqk
  have hint : IsIntegral O α := ⟨q, hqmon, by rw [← Polynomial.eval_map]; exact hα⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨IsLocalRing.residue O y, ?_⟩
  have h0 : q.eval y = 0 := by
    have h1 : algebraMap O k (q.eval y) = 0 := by
      rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, hy]; exact hα
    exact (IsFractionRing.injective O k) (by rw [h1, map_zero])
  rw [← hqmap, Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero]

theorem charP_residueField_valuationSubring₂ {k : Type} [Field k] (p : ℕ) (hp : p.Prime) [CharP k p]
    (O : ValuationSubring k) : CharP (IsLocalRing.ResidueField O) p := by
  rw [CharP.charP_iff_prime_eq_zero hp]
  have h0 : (p : O) = 0 := Subtype.ext (by simp)
  rw [← map_natCast (IsLocalRing.residue O), h0, map_zero]

end G
end PadicSections
