import Gln.AnabelianGeometry.Foundations.Curves.GenericPoints.IndependentEmbeddings
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoints.NonspecialDivisor
import Gln.AnabelianGeometry.Foundations.Curves.BaseChange.Part01

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def independentPointKeepsH0One : Prop := ∀ (κ₀ L Ω F : Type) [Field κ₀] [IsAlgClosed κ₀] [Field L] [Algebra κ₀ L]
  [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra κ₀ Ω] [Algebra Ω F] [Algebra L F] (g : ℕ),
  IsConstantCompositum κ₀ L Ω F → B.IsGenus κ₀ L (g : ℤ) → ∀ (x0 : L) (i : ℕ), i < g → ∀ (w : Fin (i + 1) → B.HPlace Ω F),
  AlgebraicIndependent κ₀ (fun j => vl (w j) (algebraMap L F x0)) →
  (∀ j, algebraMap L F x0 ∈ (w j).1) →
  Module.finrank Ω (B.LSp (∑ j : Fin i, Finsupp.single (w (Fin.castSucc j)) (1 : ℤ))) = 1 →
  Module.finrank Ω (B.LSp (∑ j, Finsupp.single (w j) (1 : ℤ))) = 1

theorem independentPointsH0One_of_keepsH0One (hS : independentPointKeepsH0One) : independentPointsH0One := by
  intro κ₀ L Ω F _ _ _ _ _ _ _ _ _ _ g hF hg x0 v hind hmem
  have hgF := curveBaseChange_third_part_holds κ₀ L Ω F hF (g : ℤ) hg
  have key : ∀ i (hi : i ≤ g),
      Module.finrank Ω (B.LSp (∑ j : Fin i, Finsupp.single (v (Fin.castLE hi j)) (1 : ℤ))) = 1 := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨u, hu⟩ := exists_points_finrank_sections_eq_one hF.2.1 hgF 0 (Nat.zero_le _)
      rw [Fin.sum_univ_zero] at hu ⊢
      exact hu
    | succ i ih =>
      intro hi
      have h1 := ih (Nat.le_of_succ_le hi)
      refine hS κ₀ L Ω F g hF hg x0 i hi (fun j => v (Fin.castLE hi j))
        (hind.comp _ (Fin.castLE_injective hi)) (fun j => hmem _) ?_
      have e : ∀ j : Fin i, Fin.castLE hi (Fin.castSucc j) = Fin.castLE (Nat.le_of_succ_le hi) j := by
        intro j; ext; simp
      show Module.finrank Ω (B.LSp (∑ j : Fin i, Finsupp.single (v (Fin.castLE hi (Fin.castSucc j))) (1 : ℤ))) = 1
      rw [Finset.sum_congr rfl (fun j _ => by rw [e j])]
      exact h1
  have := key g le_rfl
  simpa using this

theorem picZeroDivisibleReduction_of_keepsH0One (hS : independentPointKeepsH0One) : PicardDivisibilityImplication := of_H0g (independentPointsH0One_of_keepsH0One hS)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
