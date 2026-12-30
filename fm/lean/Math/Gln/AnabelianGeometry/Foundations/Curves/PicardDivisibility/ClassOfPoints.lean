import Gln.AnabelianGeometry.Foundations.Curves.Divisors.EffectiveDivisorPoints

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def pointsClassDivisible : Prop := ∀ (κ F : Type) [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] (n g : ℕ),
  B.IsFunField κ F → (n : κ) ≠ 0 → B.IsGenus κ F (g : ℤ) → 1 ≤ g →
  ∀ (x0 : B.HPlace κ F) (u : Fin g → B.HPlace κ F), ∃ y ∈ B.DegreeZeroDivisors κ F,
    (∑ i, Finsupp.single (u i) (1 : ℤ)) - Finsupp.single x0 (g : ℤ) - n • y ∈ B.Prin κ F

theorem picZeroDivisible_of_pointsClassDivisible (hC : pointsClassDivisible) : PDv := by
  intro κ F _ _ _ _ n hF hn x
  obtain ⟨⟨g, hg⟩, hu, hd, -, hinf, hdeg, -⟩ := PadicSections.V.CBaseT_base κ F hF
  have := hinf
  obtain ⟨x0⟩ := (inferInstance : Nonempty (B.HPlace κ F))
  obtain ⟨⟨D, hD⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hD0 : D.deg = 0 := hD
  obtain ⟨E, hE0, hdE, hDE⟩ := exists_effective_linearly_equivalent_of_genus_le hF hg hdeg hu hd (D + Finsupp.single x0 (g : ℤ))
    (by rw [deg_add_of_forall_deg_eq_one hdeg, deg_single_of_forall_deg_eq_one₂ hdeg, hD0, zero_add])
  rw [deg_add_of_forall_deg_eq_one hdeg, deg_single_of_forall_deg_eq_one₂ hdeg, hD0, zero_add] at hdE
  obtain ⟨u, hu⟩ := exists_eq_sum_single_of_effective hdeg g E hE0 hdE
  obtain ⟨y, hy, hyP⟩ : ∃ y ∈ B.DegreeZeroDivisors κ F,
      (∑ i, Finsupp.single (u i) (1 : ℤ)) - Finsupp.single x0 (g : ℤ) - n • y ∈ B.Prin κ F := by
    by_cases hg1 : 1 ≤ g
    · exact hC κ F n g hF hn hg hg1 x0 u
    · have hg0 : g = 0 := by omega
      subst hg0
      refine ⟨0, zero_mem _, ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, Finsupp.single_zero, sub_zero,
        smul_zero]
      exact zero_mem _
  refine ⟨QuotientAddGroup.mk ⟨y, hy⟩, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  have e : ((-(n • (⟨y, hy⟩ : B.DegreeZeroDivisors κ F)) + ⟨D, hD⟩ : B.DegreeZeroDivisors κ F) : B.HDiv κ F) =
      (D + Finsupp.single x0 (g : ℤ) - E) +
        ((∑ i, Finsupp.single (u i) (1 : ℤ)) - Finsupp.single x0 (g : ℤ) - n • y) := by
    rw [← hu]
    push_cast
    abel
  rw [e]
  exact add_mem hDE hyP

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
