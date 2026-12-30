import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.RiemannRoch.DegreeOnePlacesInjective
import Gln.AnabelianGeometry.Foundations.Ordinarity.Torsion.TorsionPlacesFinite
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem place_eq_of_principal_sub_of_curveFacts (hB : PadicSections.V.CurveBasicProperties.{u}) : AbelJacobiInjective.{u} := by
  intro k F _ _ _ _ hF g hg hg1 P P' h
  obtain ⟨-, hu, hdv, -, -, hdeg, -⟩ := hB k F hF
  have hfin : ∀ V : HPlace k F, FiniteDimensional k (V.ring ⧸ (V.max).comap V.ring.subtype) :=
    fun V => Module.finite_of_finrank_eq_succ (hdeg V)
  have hg' : IsGenus k F ((g.toNat : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg (by omega)]; exact hg
  exact eq_of_single_sub_single_mem_prin hF hg' (by omega) hu hdv (finrank_lSp_add_le_add_deg hg' hu hfin) P P'
    (hdeg P) (hdeg P') h

end O
end PadicSections
