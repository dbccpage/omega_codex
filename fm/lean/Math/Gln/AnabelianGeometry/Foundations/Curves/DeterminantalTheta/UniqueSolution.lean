import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantalTheta.SolutionExistence
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.ValuesAtPlaces

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem eq_zero_of_forall_laurentCoeff_eq_zero₂ [IsAlgClosed Ω] (hC : C.IsCurveModel) (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {Z : C.Dv} {f : C.F}
    (hf : f ∈ B.LSp Z) (h0 : ∀ V : C.CurvePlace₂, C.cf V (Φ.t V) (Z V) f = 0) : f = 0 := by
  by_contra hne
  obtain ⟨Df, hDf⟩ := PadicSections.G.fontaineMazurCompatibleSystem₂_div hC.1 hne
  obtain ⟨V, hV⟩ := PadicSections.G.fontaineMazurCompatibleSystem₂_avoid hC.1 (Df.support ∪ Z.support)
  rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hV
  have hmem : f ∈ B.LSp (Z - C.pnt V) := by
    refine (forall_coeff_eq_zero_iff_mem_riemannRochSpace hc Φ hf).1 fun x => ?_
    have h1 := x.2
    by_cases hW : x.1.1 = V
    · have h2 : x.1.2 = Z V := by
        have h3 := h1.1
        rw [hW, sub_point_apply_self] at h3
        have h4 := h1.2
        rw [hW] at h4
        omega
      rw [hW, h2]
      exact h0 V
    · exfalso
      have h3 := h1.1
      rw [sub_point_apply_of_ne Z hW] at h3
      exact absurd h1.2 (not_le.2 h3)
  have hin := curveDivisor_inL_of_mem_riemannRochSpace hmem V (Φ.t V) (Φ.ht V)
  rw [sub_point_apply_self, hV.2] at hin
  have hlt : V.1.valuation f < 1 := by
    refine lt_of_le_of_lt hin ?_
    simpa using (Φ.ht V).1
  have := (PadicSections.G.fontaineMazurCompatibleSystem₂_lt_iff hC.1 hDf V).1 hlt
  rw [hV.1] at this
  omega

theorem isLeadingCoeffRepresentative_unique [IsAlgClosed Ω] (hC : C.IsCurveModel) (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {d : C.Dv → Ω}
    {Z : C.Dv} {h h' : C.F} (hh : IsLeadingCoeffRepresentative Φ d Z h) (hh' : IsLeadingCoeffRepresentative Φ d Z h') : h = h' := by
  have hs : ∀ V : C.CurvePlace₂, sg Φ Z V ≠ 0 := fun V => zpow_ne_zero _ (by norm_num)
  have := eq_zero_of_forall_laurentCoeff_eq_zero₂ hC hc Φ (Submodule.sub_mem _ hh.1 hh'.1) fun V => by
    have h1 := (hc V (Φ.t V) (Φ.ht V)).2.1 (Z V) (-1) h' h
    rw [neg_one_smul, neg_one_mul] at h1
    have h2 := hh.2 V
    have h3 := hh'.2 V
    rw [h2] at h3
    have h4 := mul_left_cancel₀ (hs V) h3
    rw [show h - h' = -h' + h by abel, h1]
    linear_combination h4
  exact sub_eq_zero.1 this

end Cv

end PadicSections.G.ThetaVarieties
