import Gln.AnabelianGeometry.Foundations.Curves.BaseChange.Part01
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.EffectiveDivisorsAndClasses
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusOnDivisors.PreservesPrincipal
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusOnDivisors.PrincipalOfReductions
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusOnDivisors.PlaceInclusion
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassLevel.MatchingPoints
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassLevel.RigidDivisor

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem deg_single_one_of_isAlgClosed {κ F : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] (hF : B.IsFunField κ F)
    (x : B.HPlace κ F) : B.HDiv.deg (Finsupp.single x (1 : ℤ) : B.HDiv κ F) = 1 := by
  simp [B.HDiv.deg, Finsupp.sum_single_index, place_deg_eq_one_of_isAlgClosed₃ hF x]

theorem deg_sum_single_one_of_isAlgClosed {κ F : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] (hF : B.IsFunField κ F)
    (g : ℕ) (x : Fin g → B.HPlace κ F) : B.HDiv.deg (∑ i, Finsupp.single (x i) (1 : ℤ) : B.HDiv κ F) = g := by
  have : B.HDiv.deg (∑ i, Finsupp.single (x i) (1 : ℤ) : B.HDiv κ F) =
      ∑ i, B.HDiv.deg (Finsupp.single (x i) (1 : ℤ) : B.HDiv κ F) := map_sum (B.degHom κ F) _ _
  rw [this]; simp [deg_single_one_of_isAlgClosed hF]

theorem nonneg_sum {α : Type} (g : ℕ) (x : Fin g → α) (y : α) :
    0 ≤ (∑ i, Finsupp.single (x i) (1 : ℤ)) y := by
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun i _ => by rw [Finsupp.single_apply]; split_ifs <;> norm_num

theorem mapDomain_apply_nonneg₂ {α β : Type} (e : α → β) (P : α →₀ ℤ) (hP : ∀ x, 0 ≤ P x) (y : β) :
    0 ≤ Finsupp.mapDomain e P y := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  exact Finset.sum_nonneg fun x _ => by simp only [Finsupp.single_apply]; split_ifs; exacts [hP x, le_rfl]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
