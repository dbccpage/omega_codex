import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.PowersIndependent

noncomputable section

namespace PadicSections
namespace G

open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

theorem linearIndependent_basis_over_constantExtension {k Om L F : Type} [Field k] [Field Om] [Algebra k Om] [Field L]
    [Algebra k L] [Field F] [Algebra Om F] [Algebra L F]
    (hli : ∀ (ι : Type) (b : ι → L), LinearIndependent k b →
      LinearIndependent Om (fun i => algebraMap L F (b i)))
    {x : L} (hx : Transcendental k x) {ι : Type} [Fintype ι] (e : Module.Basis ι k⟮x⟯ L) :
    LinearIndependent Om⟮algebraMap L F x⟯ (fun i => algebraMap L F (e i)) := by
  classical
  rw [← @LinearIndependent.iff_fractionRing (Algebra.adjoin Om {algebraMap L F x})
    (IntermediateField.adjoin Om {algebraMap L F x}) _ _
    (IntermediateField.algebraAdjoinAdjoin.instAlgebraSubtypeMemSubalgebraAdjoinAdjoin Om _)
    (IntermediateField.algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin Om _)]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hp : ∀ i, ∃ p : Om[X], aeval (algebraMap L F x) p = (g i : F) := by
    intro i
    have h2 : (g i : F) ∈ (aeval (R := Om) (algebraMap L F x)).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact (g i).2
    obtain ⟨p, hp⟩ := h2
    exact ⟨p, hp⟩
  choose p hp using hp
  set N := Finset.univ.sup (fun i => (p i).natDegree) + 1
  have hN : ∀ i, (p i).natDegree < N := fun i =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ i))
  have hli2 := linearIndependent_iff'.1 (hli _ _ (linearIndependent_pow_mul_basis_of_transcendental hx e))
  have hsum : ∑ q ∈ Finset.range N ×ˢ (Finset.univ : Finset ι), (p q.2).coeff q.1 •
      algebraMap L F (x ^ q.1 * e q.2) = 0 := by
    rw [Finset.sum_product_right]
    rw [← hg]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Algebra.smul_def]
    change _ = (g i : F) * _
    rw [← hp i, aeval_eq_sum_range' (hN i),
      Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [map_mul, map_pow, smul_mul_assoc]
  intro i
  have hpi : p i = 0 := by
    ext n
    rw [coeff_zero]
    by_cases hn : n < N
    · exact hli2 _ _ hsum (n, i) (Finset.mem_product.2 ⟨Finset.mem_range.2 hn, Finset.mem_univ _⟩)
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hN i) (not_lt.1 hn))
  apply Subtype.ext
  rw [← hp i, hpi, map_zero]; rfl

end G
end PadicSections
