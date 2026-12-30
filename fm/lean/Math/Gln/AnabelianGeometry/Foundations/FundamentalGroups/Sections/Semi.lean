import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PsiOperator

namespace PadicSections
namespace G
namespace SemilinearSection

open PadicSections.G.PsiSemilinearData

theorem semi_holds : PadicSections.G.PsiSemilinearData.Semi := by
  intro A _ q _ D a a' b
  set e := Equiv.ofBijective _ D.dec with he
  have hf : ∀ c, (∑ i, D.si (e.symm c i) * D.y ^ (i : ℕ)) = c := fun c =>
    Equiv.ofBijective_apply_symm_apply _ D.dec c
  have h1 : e.symm (a + a') = e.symm a + e.symm a' := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    show a + a' = ∑ i, D.si ((e.symm a + e.symm a') i) * D.y ^ (i : ℕ)
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, hf]
  have h2 : e.symm (D.si b * a) = fun i => b * e.symm a i := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    show D.si b * a = ∑ i, D.si (b * e.symm a i) * D.y ^ (i : ℕ)
    simp only [map_mul, mul_assoc, ← Finset.mul_sum, hf]
  refine ⟨?_, ?_⟩
  · show e.symm (a + a') _ = e.symm a _ + e.symm a' _
    rw [h1]; rfl
  · show e.symm (D.si b * a) _ = b * e.symm a _
    rw [h2]

end SemilinearSection
end G
end PadicSections
