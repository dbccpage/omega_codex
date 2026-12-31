import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.Statement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem divisorBaseChange_base : PadicSections.V.CurveBasicProperties.{0} := PadicSections.V.CBaseT_base

theorem principalDivisorDegreeZero_holds₃ : PadicSections.V.PrincipalDivisorDegreeZero₄.{0} := PadicSections.V.principalDegreeZeroOfBaseFacts_holds PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_by_repartitions

theorem divisor_deg_eq_sum_of_place_deg_one {k F : Type} [Field k] [Field F] [Algebra k F] (h1 : ∀ V : HPlace k F, V.deg = 1)
    (D : HDiv k F) : HDiv.deg D = D.sum fun _ n => n := by
  unfold HDiv.deg
  exact Finsupp.sum_congr fun V _ => by rw [h1 V]; simp

theorem divisor_deg_mapDomain₂ {k F Ω E : Type} [Field k] [Field F] [Algebra k F] [Field Ω] [Field E]
    [Algebra Ω E] (h1 : ∀ V : HPlace k F, V.deg = 1) (h2 : ∀ V : HPlace Ω E, V.deg = 1)
    (e : HPlace k F → HPlace Ω E) (D : HDiv k F) :
    HDiv.deg (Finsupp.mapDomain e D : HDiv Ω E) = HDiv.deg D := by
  rw [divisor_deg_eq_sum_of_place_deg_one h1, divisor_deg_eq_sum_of_place_deg_one h2, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

theorem eq_zero_of_effective_of_deg_eq_zero₄ {k F : Type} [Field k] [Field F] [Algebra k F] (h1 : ∀ V : HPlace k F, V.deg = 1)
    (D : HDiv k F) (h0 : 0 ≤ D) (hd : HDiv.deg D = 0) : D = 0 := by
  rw [divisor_deg_eq_sum_of_place_deg_one h1] at hd
  ext V
  by_contra hV
  have hmem : V ∈ D.support := Finsupp.mem_support_iff.2 hV
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun W _ => h0 W)).1 hd V hmem
  exact hV h2

end PadicSections.G.ZarhinThetaJacobians
