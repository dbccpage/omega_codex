import Gln.AnabelianGeometry.Foundations.Curves.PicardDivisibility.ClassOfPoints
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.PlaceOver

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ]
  [Algebra κ F] [Algebra L F]

theorem divisible_class_specializes_to_reduced_points {w : ValuationSubring κ} {u : ValuationSubring F} {rd : u →+* L}
    {rp : B.HPlace κ F → B.HPlace k L} (hRd : IsConstantReduction (k := k) (L := L) w u rd rp)
    (huF : ∀ V : B.HPlace κ F, ∃ t : F, B.IsUnif V t)
    (hdF : ∀ a : F, a ≠ 0 → ∃ D : B.HDiv κ F, B.IsDivOf κ F a D)
    (hdL : ∀ a : L, a ≠ 0 → ∃ D : B.HDiv k L, B.IsDivOf k L a D)
    (hdegF : ∀ V : B.HPlace κ F, V.deg = 1) (hdegL : ∀ V : B.HPlace k L, V.deg = 1)
    (n g : ℕ) (P : Fin g → B.HPlace κ F) (x0 : B.HPlace κ F) (y' : B.HDiv κ F)
    (hy' : y' ∈ B.DegreeZeroDivisors κ F)
    (h : (∑ i, Finsupp.single (P i) (1 : ℤ)) - Finsupp.single x0 (g : ℤ) - n • y' ∈ B.Prin κ F) :
    ∃ y ∈ B.DegreeZeroDivisors k L, (∑ i, Finsupp.single (rp (P i)) (1 : ℤ)) - Finsupp.single (rp x0) (g : ℤ) -
      n • y ∈ B.Prin k L := by
  refine ⟨Finsupp.mapDomain rp y', ?_, ?_⟩
  · show B.HDiv.deg (Finsupp.mapDomain rp y' : B.HDiv k L) = 0
    rw [deg_mapDomain_of_forall_deg_eq_one hdegF hdegL]
    exact hy'
  · have h2 := reduction_mem_principal hRd huF hdF hdL h
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum,
      Finsupp.mapDomain_single] at h2
    exact h2

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
