import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section
namespace PadicSections
namespace G
namespace RiemannRochSpaceMul
open PadicSections.B

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem inL_mul {D E : HDiv K F} {f g : F} (hf : InL D f) (hg : InL E g) : InL (D + E) (f * g) := by
  intro V t ht
  have hne := Voc_unif_ne_zero V ht
  rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ hne]
  exact mul_le_mul' (hf V t ht) (hg V t ht)

theorem riemannRochSpace_mul_mem {D E : HDiv K F} {f g : F} (hf : f ∈ LSp D) (hg : g ∈ LSp E) : f * g ∈ LSp (D + E) :=
  mem_riemannRochSpace_iff_inL₃.2 (inL_mul (mem_riemannRochSpace_iff_inL₃.1 hf) (mem_riemannRochSpace_iff_inL₃.1 hg))

theorem deg_single (V : HPlace K F) (n : ℤ) : HDiv.deg (Finsupp.single V n : HDiv K F) = n * V.deg := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]

theorem deg_add (D E : HDiv K F) : HDiv.deg (D + E) = D.deg + E.deg := by
  unfold HDiv.deg
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

theorem deg_sum {ι : Type} (s : Finset ι) (D : ι → HDiv K F) : HDiv.deg (∑ j ∈ s, D j) = ∑ j ∈ s, (D j).deg := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HDiv.deg]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, deg_add, ih]

theorem deg_sum_single {ι : Type} [Fintype ι] (Q : ι → HPlace K F) (n : ι → ℤ) :
    HDiv.deg (∑ j, (Finsupp.single (Q j) (n j) : HDiv K F)) = ∑ j, n j * (Q j).deg := by
  rw [deg_sum]; simp only [deg_single]

theorem eq_sum_support (D : HDiv K F) :
    D = ∑ v : D.support, (Finsupp.single (v : HPlace K F) (D v) : HDiv K F) := by
  rw [Finset.sum_coe_sort D.support (fun v => Finsupp.single v (D v))]
  exact (Finsupp.sum_single D).symm

end RiemannRochSpaceMul
end G
end PadicSections
