import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.GenericPointSpecializes
import Gln.AnabelianGeometry.Foundations.Curves.PicardDivisibility.Specialization

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def divisibleClassSpecializationStep : Prop := ForAllConstantFieldExtensions fun k L κ F _ _ _ _ _ _ _ _ => ∀ (up : B.HPlace k L → B.HPlace κ F),
  (∀ y : B.HPlace k L, (up y).1.comap (algebraMap L F) = y.1) → ∀ (n g : ℕ) (x0 : B.HPlace k L)
  (u0 : Fin g → B.HPlace k L) (j : Fin g) (P : B.HPlace κ F), (∀ f : L, algebraMap L F f ∈ P.1) →
  (∃ y' ∈ B.DegreeZeroDivisors κ F, (∑ i, Finsupp.single (Function.update (fun i => up (u0 i)) j P i) (1 : ℤ)) -
    Finsupp.single (up x0) (g : ℤ) - n • y' ∈ B.Prin κ F) →
  ∃ y ∈ B.DegreeZeroDivisors k L, (∑ i, Finsupp.single (u0 i) (1 : ℤ)) - Finsupp.single x0 (g : ℤ) - n • y ∈ B.Prin k L

theorem divisibleClassSpecializationStep_holds : divisibleClassSpecializationStep := by
  intro k L κ F _ _ _ _ _ _ _ _ _ _ hL hF htr hcomp htop hex up hup n g x0 u0 j P hoff hdiv
  obtain ⟨-, huL, hdL, -, -, hdegL, -⟩ := PadicSections.V.CBaseT_base k L hL
  obtain ⟨-, huF, hdF, -, -, hdegF, -⟩ := PadicSections.V.CBaseT_base κ F hF
  obtain ⟨w, u, rd, rp, hRd, hP⟩ := genericPointReducesToPlace_holds k L κ F hL hF htr hcomp htop hex P (u0 j) hoff
  obtain ⟨y', hy', hP'⟩ := hdiv
  obtain ⟨y, hy, hyP⟩ := divisible_class_specializes_to_reduced_points hRd huF hdF hdL hdegF hdegL n g _ (up x0) y' hy' hP'
  have hrp : ∀ i, rp (Function.update (fun i => up (u0 i)) j P i) = u0 i := by
    intro i
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
      exact hP
    · rw [Function.update_of_ne hij]
      exact reduction_place_eq_of_liesOver hRd huL hdL _ _ (hup (u0 i))
  have hx0 : rp (up x0) = x0 := reduction_place_eq_of_liesOver hRd huL hdL _ _ (hup x0)
  simp only [hrp, hx0] at hyP
  exact ⟨y, hy, hyP⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
