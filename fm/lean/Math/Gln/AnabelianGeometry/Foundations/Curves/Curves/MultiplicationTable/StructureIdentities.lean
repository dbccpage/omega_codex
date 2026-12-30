import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.Statements

noncomputable section

universe u

namespace PadicSections
namespace V

open B

theorem coeff_eq_zero_of_sum_eval_mul_eq_zero {K F' : Type*} [Field K] [Field F'] [Algebra K F'] {m : ℕ} {x : F'}
    {om : Fin (m + 1) → F'}
    (hind : LinearIndependent K (fun a : ℕ × Fin (m + 1) => x ^ a.1 * om a.2))
    (P : Fin (m + 1) → Polynomial K) (h : ∑ k, (P k).eval₂ (algebraMap K F') x * om k = 0) :
    ∀ k, P k = 0 := by
  classical
  let s : Finset (ℕ × Fin (m + 1)) := Finset.univ.biUnion fun k => (P k).support ×ˢ {k}
  let l : ℕ × Fin (m + 1) →₀ K := Finsupp.onFinset s (fun a => (P a.2).coeff a.1) (by
    intro a ha
    exact Finset.mem_biUnion.2 ⟨a.2, Finset.mem_univ _, Finset.mem_product.2
      ⟨Polynomial.mem_support_iff.2 ha, Finset.mem_singleton_self _⟩⟩)
  have hl : Finsupp.linearCombination K (fun a : ℕ × Fin (m + 1) => x ^ a.1 * om a.2) l = 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset l
      Finsupp.support_onFinset_subset _ (fun a _ => zero_smul K (x ^ a.1 * om a.2)), ← h,
      Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_product, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_singleton, Algebra.smul_def, mul_assoc]
      rfl
    · intro k _ k' _ hkk'
      refine Finset.disjoint_left.2 fun a ha ha' => hkk' ?_
      rw [Finset.mem_product, Finset.mem_singleton] at ha ha'
      rw [← ha.2, ← ha'.2]
  have hl0 := linearIndependent_iff.1 hind l hl
  intro k
  ext n
  have := congrArg (fun g => g (n, k)) hl0
  simpa [l] using this

theorem structureIdentitiesOfRelations_holds : StructureIdentitiesOfRelations.{u, u} := by
  intro K _ F' _ _ m c x om hr hind
  have hz := coeff_eq_zero_of_sum_eval_mul_eq_zero hind
  refine ⟨fun i j k => ?_, fun j k => ?_, fun i j l t0 => ?_⟩
  · have key : ∑ k, (c i j k - c j i k).eval₂ (algebraMap K F') x * om k = 0 := by
      simp only [Polynomial.eval₂_sub, sub_mul, Finset.sum_sub_distrib]
      rw [← hr.2 i j, ← hr.2 j i, mul_comm, sub_self]
    exact sub_eq_zero.1 (hz _ key k)
  · have hite : ∀ k, (if j = k then (1 : Polynomial K) else 0).eval₂ (algebraMap K F') x * om k =
        if j = k then om k else 0 := by
      intro k
      split_ifs <;> simp
    have key : ∑ k, (c 0 j k - if j = k then 1 else 0).eval₂ (algebraMap K F') x * om k = 0 := by
      simp only [Polynomial.eval₂_sub, sub_mul, Finset.sum_sub_distrib]
      rw [← hr.2 0 j, hr.1, one_mul, Finset.sum_congr rfl (fun k _ => hite k), Finset.sum_ite_eq,
        if_pos (Finset.mem_univ _), sub_self]
    exact sub_eq_zero.1 (hz _ key k)
  · have h1 : (om i * om j) * om l =
        ∑ t, (∑ k, c i j k * c k l t).eval₂ (algebraMap K F') x * om t := by
      rw [hr.2 i j, Finset.sum_mul]
      simp only [mul_assoc, hr.2 _ l, Finset.mul_sum, Polynomial.eval₂_finsetSum,
        Polynomial.eval₂_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
    have h2 : om i * (om j * om l) =
        ∑ t, (∑ k, c j l k * c i k t).eval₂ (algebraMap K F') x * om t := by
      rw [hr.2 j l, Finset.mul_sum]
      simp only [mul_left_comm (om i), hr.2 i _, Finset.mul_sum, Polynomial.eval₂_finsetSum,
        Polynomial.eval₂_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    have key : ∑ t, (∑ k, c i j k * c k l t - ∑ k, c j l k * c i k t).eval₂ (algebraMap K F') x *
        om t = 0 := by
      simp only [Polynomial.eval₂_sub, sub_mul, Finset.sum_sub_distrib]
      rw [← h1, ← h2, mul_assoc, sub_self]
    exact sub_eq_zero.1 (hz _ key t0)

end V
end PadicSections
