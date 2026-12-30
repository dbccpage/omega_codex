import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.ValuationReduction
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.PlaceWithUnits
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.DegreeInvariance
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem finiteDimensional_riemannRochSpace_of_isAlgClosed {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (hF : B.IsFunField k F)
    (D : B.HDiv k F) : FiniteDimensional k (B.LSp D) := by
  obtain ⟨⟨g, hg⟩, -⟩ := PadicSections.V.CBaseT_base k F hF
  exact (hg.1 D).1

theorem place_deg_eq_one_of_isAlgClosed₃ {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (hF : B.IsFunField k F) :
    ∀ V : B.HPlace k F, V.deg = 1 :=
  (PadicSections.V.CBaseT_base k F hF).2.2.2.2.2.1

theorem mem_principal_iff_finrank_pos_of_deg_eq_zero {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (hF : B.IsFunField k F)
    {D : B.HDiv k F} (hD : D.deg = 0) : D ∈ B.Prin k F ↔ 0 < Module.finrank k (B.LSp D) := by
  have := finiteDimensional_riemannRochSpace_of_isAlgClosed hF D
  rw [DegreeZeroPrincipalCriterion.principal_iff_riemannRochSpace_ne_bot hF hD, pos_iff_ne_zero, Ne, Ne, Submodule.finrank_eq_zero]

theorem mem_principal_of_reductions_principal (siegelReductionExists₂ : ConstantReductionExists₂) (hGEN : GenericConstantReduction) {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    [Field κ] [IsAlgClosed κ] [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F]
    (hL : B.IsFunField k L) (hF : B.IsFunField κ F) (htr : Algebra.trdeg k κ = 1)
    (hcomp : ∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a))
    (htop : Subfield.closure (Set.range (algebraMap L F) ∪ Set.range (algebraMap κ F)) = ⊤)
    (hex : ∃ f : L, algebraMap L F f ∉ Set.range (algebraMap κ F))
    (E : B.HDiv κ F) (hE : E.deg = 0)
    (h : ∀ w u rd rp, IsConstantReduction (k := k) (L := L) w u rd rp → Finsupp.mapDomain rp E ∈ B.Prin k L) :
    E ∈ B.Prin κ F := by
  obtain ⟨S, hS0, hS⟩ := hGEN k L κ F hL hF htr hcomp htop hex E
  obtain ⟨w, hw, hk, hSw⟩ := PlaceWithUnits.exists_w htr S hS0
  obtain ⟨u, rd, rp, hR⟩ := (siegelReductionExists₂ k L κ F hL hF htr hcomp htop hex).1 w hw hk
  have hdim := hS w u rd rp hR hSw
  have hP := h w u rd rp hR
  have hdeg : B.HDiv.deg (Finsupp.mapDomain rp E : B.HDiv k L) = 0 := by
    rw [DegreeZeroPrincipalCriterion.deg_mapDomain (place_deg_eq_one_of_isAlgClosed₃ hF) (place_deg_eq_one_of_isAlgClosed₃ hL)]; exact hE
  rw [mem_principal_iff_finrank_pos_of_deg_eq_zero hL hdeg, hdim] at hP
  exact (mem_principal_iff_finrank_pos_of_deg_eq_zero hF hE).2 hP

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
