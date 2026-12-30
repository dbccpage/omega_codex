import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.TensorInclusion
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.Specialisation

noncomputable section

namespace PadicSections
namespace G

open TensorProduct Polynomial

theorem exists_monic_relation_of_isIntegral {K F : Type} [Field K] [Field F] [Algebra K F]
    {A : Subalgebra K F} {w : F} (h : IsIntegral A w) :
    ∃ (N : ℕ) (e : Fin N → F), (∀ n, e n ∈ A) ∧ w ^ N + ∑ n : Fin N, e n * w ^ (n : ℕ) = 0 := by
  obtain ⟨P, hP, hw⟩ := h
  refine ⟨P.natDegree, fun n => (P.coeff n : F), fun n => (P.coeff n).2, ?_⟩
  rw [hP.as_sum] at hw
  simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C] at hw
  rw [Finset.sum_range (fun i => algebraMap A F (P.coeff i) * w ^ i)] at hw
  exact hw

section
variable {k Om L F : Type} [Field k] [Field Om] [Algebra k Om] [Field L] [Algebra k L] [Field F]
  [Algebra Om F] [Algebra L F] [Algebra k F] [IsScalarTower k Om F] [IsScalarTower k L F]

theorem specialisesIntoAdjoin_mono {R R' : Subalgebra k Om} (h : R ≤ R') {y : L} {e : F}
    (he : SpecialisesIntoAdjoin (F := F) R y e) : SpecialisesIntoAdjoin (F := F) R' y e := by
  obtain ⟨t, ht, hs⟩ := he
  refine ⟨TensorInclusion h t, by rw [mu_incl, ht], fun φ => ?_⟩
  rw [tensorSpecialisation_tensorInclusion]
  exact hs _

theorem exists_monic_relation_specialisesIntoAdjoin (y : L) {w : F}
    (hw : IsIntegral (Algebra.adjoin Om ({algebraMap L F y} : Set F)) w) :
    ∃ (A : Finset Om) (N : ℕ) (e : Fin N → F),
      (∀ n, SpecialisesIntoAdjoin (Algebra.adjoin k (A : Set Om)) y (e n)) ∧
        w ^ N + ∑ n : Fin N, e n * w ^ (n : ℕ) = 0 := by
  classical
  obtain ⟨N, e, he, hrel⟩ := exists_monic_relation_of_isIntegral hw
  have hA : ∀ n, ∃ A : Finset Om, SpecialisesIntoAdjoin (k := k) (Algebra.adjoin k (A : Set Om))
      y (e n) := fun n => exists_finset_specialisesIntoAdjoin y (he n)
  choose A hA using hA
  refine ⟨Finset.univ.biUnion A, N, e, fun n => ?_, hrel⟩
  refine specialisesIntoAdjoin_mono (Algebra.adjoin_mono ?_) (hA n)
  intro a ha
  simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion]
  exact ⟨n, ha⟩

end

end G
end PadicSections
