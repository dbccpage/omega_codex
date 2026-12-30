import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.Defs
import Gln.AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.DivisorsAndWeilDifferentials

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem divisor_deg_sub₆ (D E : B.HDiv ka K) : B.HDiv.deg (D - E) = D.deg - E.deg := by
  unfold B.HDiv.deg
  rw [Finsupp.sum_sub_index]
  intro V a b; ring

theorem divisor_deg_single₅ (V : B.HPlace ka K) (n : ℤ) :
    B.HDiv.deg (Finsupp.single V n : B.HDiv ka K) = n * (V.deg : ℤ) := by
  unfold B.HDiv.deg
  rw [Finsupp.sum_single_index]; simp

theorem nonempty_place_of_isFunField₂ (hB : FunctionFieldBasicProperties ka K) (hF : B.IsFunField ka K) : Nonempty (B.HPlace ka K) := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have htop : B.LSp (0 : B.HDiv ka K) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    apply Submodule.subset_span
    intro V
    exact (IsEmpty.false V).elim
  have h1 := hB.2.2.2.1
  rw [htop, finrank_top] at h1
  have hfin : FiniteDimensional ka K := Module.finite_of_finrank_eq_succ h1
  obtain ⟨x, hx, -⟩ := hF.2.1
  exact hx (Algebra.IsIntegral.isIntegral x).isAlgebraic

end FunctionFieldLFunctionRoots
end G
end PadicSections
