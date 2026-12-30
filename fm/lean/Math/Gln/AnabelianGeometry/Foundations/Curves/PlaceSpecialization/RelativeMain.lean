import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.Main
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.RelativeValues
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.DimensionSemicontinuity
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ConstantField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem relativePlaceSpecialization_of (hGn : PlaceDivisorTowerClause) (hPv : PlaceDivisorSecondStatement) (hGv : GenericValuesStatement) : J8L := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm C hC s u rd rp hs hR
  have hc : C.HasLaurentCoefficients := laurentExpansion_Cf_holds p K k Ω hp hUm C hC
  have : IsAlgClosed Ω := hUm.2.2.1
  obtain ⟨-, hunif, hdiv, -⟩ := PadicSections.V.CBaseT_base Ω C.F hC.1
  have hfin : ∀ D : C.Dv, FiniteDimensional Ω (B.LSp D) := fun D => (hC.2.1.1 D).1
  refine ⟨Cv.mapDomain_mem_principal hdiv hR, Cv.ell_le_ell_mapDomain hdiv hunif hfin hR, ?_⟩
  intro L hCl hsL
  have hJ8 := placeSpecialization_of hGn hPv p K k Ω hp hUm C hC s u rd rp hs hR
  have hfixP : ∀ V : C.CurvePlace₂, C.IsRationalPointOver L V → rp V = V := fun V hV => hJ8.2.1 L V hsL hCl hV
  have hpole : ∀ f ∈ C.FunctionSubfieldOver L, ∀ V : C.CurvePlace₂, f ∉ V.1 → C.IsRationalPointOver L V := by
    intro f hf V hn
    rw [hPv p K k Ω hp hUm C hC L V]
    intro f0 hf0 hf0V
    have hGvL := (hGv p K k Ω hp hUm C hC L).2 V
    have hng : ¬ C.IsGenericPointOver L V := fun hg => hn ((hGvL.1.1 hg) f hf)
    have halg := hGvL.2.2.1 hng (C.vl V f0)
      (IntermediateField.subset_adjoin _ _
        (Or.inr ⟨f0, Subfield.subset_closure (Or.inl hf0), hf0V, rfl⟩))
    exact PadicSections.G.BaseAlgebraicClosureImage.mem_of_int L hCl.1 halg.isIntegral
  exact Cv.value_specializes_along_reduction hc hunif hR hsL hfixP hpole

end PadicSections.G.ThetaVarieties
