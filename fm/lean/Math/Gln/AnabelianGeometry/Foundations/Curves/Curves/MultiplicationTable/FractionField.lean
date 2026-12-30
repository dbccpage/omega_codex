import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.Statements

noncomputable section

universe u

namespace PadicSections
namespace V

open B

theorem pow_mul_eval_mul_mem_span_monomial {K F' : Type*} [Field K] [Field F'] [Algebra K F'] {m : ℕ} (x : F')
    (om : Fin (m + 1) → F') (p : Polynomial K) (b : ℕ) (k : Fin (m + 1)) :
    x ^ b * p.eval₂ (algebraMap K F') x * om k ∈
      Submodule.span K (Set.range fun a : ℕ × Fin (m + 1) => x ^ a.1 * om a.2) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, mul_add, add_mul]; exact add_mem hp hq
  | monomial n a =>
    rw [Polynomial.eval₂_monomial]
    have : x ^ b * (algebraMap K F' a * x ^ n) * om k = a • (x ^ (b + n) * om k) := by
      rw [Algebra.smul_def, pow_add]; ring
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(b + n, k), rfl⟩)

theorem tableFieldIsFractionField_holds : TableFieldIsFractionField.{u, u} := by
  intro K _ F' _ _ m c x om hr hgen f
  classical
  have hmem : ∀ a : ℕ × Fin (m + 1), x ^ a.1 * om a.2 ∈
      Submodule.span K (Set.range fun a : ℕ × Fin (m + 1) => x ^ a.1 * om a.2) :=
    fun a => Submodule.subset_span ⟨a, rfl⟩
  have hmul : ∀ u v, u ∈ Submodule.span K (Set.range fun a : ℕ × Fin (m + 1) => x ^ a.1 * om a.2) →
      v ∈ Submodule.span K (Set.range fun a : ℕ × Fin (m + 1) => x ^ a.1 * om a.2) →
      u * v ∈ Submodule.span K (Set.range fun a : ℕ × Fin (m + 1) => x ^ a.1 * om a.2) := by
    intro u v hu hv
    have h := Submodule.mul_mem_mul hu hv
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    have : x ^ a.1 * om a.2 * (x ^ b.1 * om b.2) =
        ∑ k, x ^ (a.1 + b.1) * (c a.2 b.2 k).eval₂ (algebraMap K F') x * om k := by
      rw [show x ^ a.1 * om a.2 * (x ^ b.1 * om b.2) = x ^ (a.1 + b.1) * (om a.2 * om b.2) by
        rw [pow_add]; ring, hr.2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    dsimp only
    rw [SetLike.mem_coe, this]
    exact Submodule.sum_mem _ fun k _ => pow_mul_eval_mul_mem_span_monomial x om _ _ _
  have h1 : (1 : F') ∈ Submodule.span K (Set.range fun a : ℕ × Fin (m + 1) => x ^ a.1 * om a.2) := by
    have := hmem (0, 0)
    simpa [hr.1] using this
  let A : Subalgebra K F' := Submodule.toSubalgebra _ h1 hmul
  have hadj : Algebra.adjoin K (insert x (Set.range om)) ≤ A := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    rcases hy with rfl | ⟨i, rfl⟩
    · have := hmem (1, 0)
      change y ∈ Submodule.span K (Set.range fun a : ℕ × Fin (m + 1) => y ^ a.1 * om a.2)
      simpa [hr.1] using this
    · have := hmem (0, i)
      change om i ∈ Submodule.span K (Set.range fun a : ℕ × Fin (m + 1) => x ^ a.1 * om a.2)
      simpa using this
  have hf : f ∈ IntermediateField.adjoin K (insert x (Set.range om)) := by
    rw [hgen]; exact IntermediateField.mem_top
  obtain ⟨r, hr', s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hf
  have hev : ∀ y ∈ A, ∃ p : ℕ × Fin (m + 1) →₀ K, MulTableEval (algebraMap K F') x om p = y := by
    intro y hy
    obtain ⟨p, hp⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
    exact ⟨p, by rw [← hp]; simp only [MulTableEval, Algebra.smul_def]⟩
  obtain ⟨p, hp⟩ := hev r (hadj hr')
  by_cases hs0 : s = 0
  · refine ⟨0, Finsupp.single (0, 0) 1, by simp, ?_⟩
    rw [hs0, div_zero, zero_mul]
    simp [MulTableEval]
  · obtain ⟨q, hq⟩ := hev s (hadj hs)
    refine ⟨p, q, ?_, ?_⟩
    · rintro rfl
      apply hs0
      rw [← hq]
      simp [MulTableEval]
    · rw [hq, hp, div_mul_cancel₀ _ hs0]

end V
end PadicSections
