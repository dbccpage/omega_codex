import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisor
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable (K F : Type) [Field K] [Field F] [Algebra K F]

theorem fdeg_eq_deg_poleDivisor (g : ℤ) : FunctionDegreeEqDegPoleDivisor K F g := by
  intro hK hF _ f D hf0 hP hD
  have := hK
  obtain ⟨E, hE, rfl⟩ := hP
  have htr : Transcendental K f := by
    intro halg
    have hint : IsIntegral K f := halg.isIntegral
    have h1 : (minpoly K f).degree = 1 :=
      IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hint)
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one K f h1
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hf0 (by rw [← hc, map_zero])
    have hu := (PadicSections.V.CBaseT_base K F hF).2.1
    have hE0 : E = 0 := PadicSections.V.divisor_eq_zero_of_isDivOf_const hu hc0 (by rw [hc]; exact hE)
    subst hE0
    have : poleDiv (K := K) (F := F) 0 = 0 := by
      ext V
      simp [poleDiv]
    rw [this] at hD
    simp [B.HDiv.deg] at hD
  obtain ⟨_, h⟩ := (PadicSections.K.poleDegreeEqFieldDegree_holds K F hF f htr).2 E hE
  rw [h]
  congr 1
  ext V
  simp [poleDiv, PadicSections.O.DivisorPolePart₂, max_comm]

end UltralimitFunctionField
end G
end PadicSections
