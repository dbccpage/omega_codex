import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.Main
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisorDegree
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem deg_smul_eq_mul_deg (c : ℤ) (D : HDiv K F) : HDiv.deg (c • D) = c * D.deg := by
  unfold HDiv.deg
  rw [Finsupp.sum_smul_index' (by simp), Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [smul_eq_mul]; ring

theorem deg_add_eq_add_deg (D E : HDiv K F) : HDiv.deg (D + E) = D.deg + E.deg := by
  unfold HDiv.deg
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

theorem deg_sum_single_eq_mul_card₂ (S : Finset (HPlace K F)) (hdeg : ∀ V : HPlace K F, V.deg = 1) (c : ℤ) :
    HDiv.deg (∑ V ∈ S, (Finsupp.single V c : HDiv K F)) = c * S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [HDiv.deg]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, deg_add_eq_add_deg, ih, divisor_deg_single₇, hdeg a, Finset.card_insert_of_notMem ha]
    push_cast; ring

end UltralimitFunctionField
end G
end PadicSections
