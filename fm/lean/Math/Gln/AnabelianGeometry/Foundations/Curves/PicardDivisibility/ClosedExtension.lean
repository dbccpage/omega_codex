import Gln.AnabelianGeometry.Foundations.Curves.BaseChange.SubfieldFunctionField
import Gln.AnabelianGeometry.Foundations.FieldTheory.TranscendenceDegree.Chain
import Gln.AnabelianGeometry.Foundations.Curves.PicardDivisibility.OnePoint

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem pointsClassDivisible_of_degZeroDivisible (hD : ∀ (κ F : Type) [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] (n g : ℕ),
    B.IsFunField κ F → (n : κ) ≠ 0 → B.IsGenus κ F (g : ℤ) → 1 ≤ g → degZeroDivisible n κ F) : pointsClassDivisible := by
  intro κ F _ _ _ _ n g hF hn hg hg1 x0 u
  obtain ⟨-, -, -, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base κ F hF
  have e : (∑ i, Finsupp.single (u i) (1 : ℤ)) - Finsupp.single x0 (g : ℤ) =
      ∑ i, (Finsupp.single (u i) (1 : ℤ) - Finsupp.single x0 (1 : ℤ)) := by
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finsupp.smul_single, nsmul_eq_mul, mul_one]
  have hmem : (∑ i, Finsupp.single (u i) (1 : ℤ)) - Finsupp.single x0 (g : ℤ) ∈ B.DegreeZeroDivisors κ F := by
    rw [e]
    refine sum_mem fun i _ => ?_
    show B.HDiv.deg _ = 0
    rw [sub_eq_add_neg, deg_add_of_forall_deg_eq_one hdeg, ← Finsupp.single_neg, deg_single_of_forall_deg_eq_one₂ hdeg, deg_single_of_forall_deg_eq_one₂ hdeg]
    norm_num
  exact hD κ F n g hF hn hg hg1 _ hmem

def divisibleOverExtension : Prop := ∀ (κ₀ L : Type) [Field κ₀] [IsAlgClosed κ₀] [Field L] [Algebra κ₀ L] (n g : ℕ),
  B.IsFunField κ₀ L → (n : κ₀) ≠ 0 → B.IsGenus κ₀ L (g : ℤ) → 1 ≤ g →
  ∃ (κ F : Type) (_ : Field κ) (_ : IsAlgClosed κ) (_ : Field F) (_ : Algebra κ₀ κ) (_ : Algebra κ F)
    (_ : Algebra L F) (m : ℕ), 1 ≤ m ∧ IsConstantCompositum κ₀ L κ F ∧ Algebra.trdeg κ₀ κ = (m : Cardinal) ∧ degZeroDivisible n κ F

theorem picZeroDivisible_of_divisibleOverExtension (h : divisibleOverExtension) : PDv := by
  apply picZeroDivisible_of_pointsClassDivisible
  apply pointsClassDivisible_of_degZeroDivisible
  intro κ₀ L _ _ _ _ n g hL hn hg hg1
  obtain ⟨κ, F, _, _, _, _, _, _, m, hm, hF, htr, hDv⟩ := h κ₀ L n g hL hn hg hg1
  exact degZeroDivisible_descent_of_trdeg constantCompositumIsFunctionField_holds existsClosedIntermediateTrdeg_holds m hm κ₀ L κ F hF htr n hDv

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
