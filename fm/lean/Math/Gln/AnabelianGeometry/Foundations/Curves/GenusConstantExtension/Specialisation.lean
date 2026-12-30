import Mathlib
import Gln.AnabelianGeometry.Foundations.Parts.Const

noncomputable section

namespace PadicSections
namespace G

open TensorProduct Polynomial

section
variable {k Om L F : Type} [Field k] [Field Om] [Algebra k Om] [Field L] [Algebra k L] [Field F]
  [Algebra Om F] [Algebra L F] [Algebra k F] [IsScalarTower k Om F] [IsScalarTower k L F]

def SpecialisesIntoAdjoin (R : Subalgebra k Om) (y : L) (e : F) : Prop :=
  ∃ t : R ⊗[k] L, TensorMulMap (F := F) R t = e ∧
    ∀ φ : R →ₐ[k] k, TensorSpecialisation φ t ∈ Algebra.adjoin k ({y} : Set L)

theorem exists_finset_specialisesIntoAdjoin (y : L) {e : F}
    (he : e ∈ Algebra.adjoin Om ({algebraMap L F y} : Set F)) :
    ∃ A : Finset Om, SpecialisesIntoAdjoin (Algebra.adjoin k (A : Set Om)) y e := by
  classical
  rw [Algebra.adjoin_singleton_eq_range_aeval] at he
  obtain ⟨c, rfl⟩ := he
  refine ⟨c.support.image c.coeff, ?_⟩
  have hmem : ∀ n ∈ c.support, c.coeff n ∈ Algebra.adjoin k
      ((c.support.image c.coeff : Finset Om) : Set Om) := fun n hn =>
    Algebra.subset_adjoin (by simp only [Finset.coe_image]; exact ⟨n, hn, rfl⟩)
  refine ⟨∑ n ∈ c.support.attach, (⟨c.coeff n, hmem n n.2⟩ :
      Algebra.adjoin k ((c.support.image c.coeff : Finset Om) : Set Om)) ⊗ₜ (y ^ (n : ℕ)), ?_, ?_⟩
  · rw [map_sum]
    simp only [tensorMulMap_tmul, map_pow]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def, eval₂_eq_sum, Polynomial.sum]
    rw [← Finset.sum_attach c.support]
  · intro φ
    rw [map_sum]
    apply Subalgebra.sum_mem
    intro n _
    rw [tensorSpecialisation_tmul]
    apply Subalgebra.smul_mem
    apply Subalgebra.pow_mem
    exact Algebra.subset_adjoin (Set.mem_singleton y)

end

end G
end PadicSections
