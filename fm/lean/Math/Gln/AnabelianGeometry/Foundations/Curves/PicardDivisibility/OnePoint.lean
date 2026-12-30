import Gln.AnabelianGeometry.Foundations.Curves.PicardDivisibility.ClassOfPoints

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def pointSubBaseDivisible : Prop := ∀ (κ F : Type) [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] (n : ℕ),
  B.IsFunField κ F → (n : κ) ≠ 0 → ∀ (x0 P : B.HPlace κ F), ∃ y ∈ B.DegreeZeroDivisors κ F,
    Finsupp.single P (1 : ℤ) - Finsupp.single x0 (1 : ℤ) - n • y ∈ B.Prin κ F

theorem pointsClassDivisible_of_pointSubBaseDivisible (h : pointSubBaseDivisible) : pointsClassDivisible := by
  intro κ F _ _ _ _ n g hF hn _ _ x0 u
  choose y hy hP using fun i : Fin g => h κ F n hF hn x0 (u i)
  refine ⟨∑ i, y i, sum_mem fun i _ => hy i, ?_⟩
  have e : (∑ i, Finsupp.single (u i) (1 : ℤ)) - Finsupp.single x0 (g : ℤ) - n • ∑ i, y i =
      ∑ i, (Finsupp.single (u i) (1 : ℤ) - Finsupp.single x0 (1 : ℤ) - n • y i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.smul_sum]
    congr 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finsupp.smul_single, nsmul_eq_mul, mul_one]
  rw [e]
  exact sum_mem fun i _ => hP i

theorem picZeroDivisible_of_pointSubBaseDivisible (h : pointSubBaseDivisible) : PDv := picZeroDivisible_of_pointsClassDivisible (pointsClassDivisible_of_pointSubBaseDivisible h)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
