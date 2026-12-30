import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.BasePointFree

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem ovr_lSp_nInf {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} (hC : C.IsCurveModel)
    (L : IntermediateField K Ω) (N : ℕ) : C.IsSpannedOverSubfield L (B.LSp (C.nInf N)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hsp⟩ := hC
  apply le_antisymm
  · refine (hsp N).le.trans (Submodule.span_mono ?_)
    rintro y ⟨h1, h2⟩
    exact ⟨h1, Subfield.subset_closure (Or.inl h2)⟩
  · rw [Submodule.span_le]
    exact Set.inter_subset_left

theorem existsFunctionOfOrder_holds : ExistsFunctionOfOrder := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC L X hX V
  have hF := hC.1
  set N : ℕ := 2 * C.g + (B.HDiv.deg X).natAbs with hN
  have hdeg : B.HDiv.deg (X + C.nInf N) = B.HDiv.deg X + N := by
    rw [PadicSections.G.Mv.PointDivisorDegreeEll.deg_add, PadicSections.G.Mv.PointDivisorDegreeEll.deg_nInf hU hC]
  obtain ⟨f, hfL, hfA, hfA'⟩ := exists_mem_lSp_not_mem_lSp_sub_pnt hp hU hC L (X + C.nInf N)
    (by rw [hdeg]; omega) (hX N) V
  by_cases hV : V = C.inf
  · subst hV
    obtain ⟨s, hsL, hsA, hsA'⟩ := exists_mem_lSp_not_mem_lSp_sub_pnt hp hU hC L (C.nInf N)
      (by rw [PadicSections.G.Mv.PointDivisorDegreeEll.deg_nInf hU hC]; omega) (ovr_lSp_nInf hC L N) C.inf
    refine ⟨s / f, Subfield.div_mem _ hsL hfL, fun τ hτ => ?_⟩
    obtain ⟨-, hfv⟩ := valuation_eq_zpow_of_mem_lSp_of_not_mem hF hfA hfA' hτ
    obtain ⟨-, hsv⟩ := valuation_eq_zpow_of_mem_lSp_of_not_mem hF hsA hsA' hτ
    have e : C.nInf (N : ℤ) C.inf = N := by simp [Cv.nInf]
    rw [map_div₀, hfv, hsv, ← zpow_sub₀ (B.Voc_unif_ne_zero _ hτ), Finsupp.add_apply, e]
    congr 1
    ring
  · refine ⟨f⁻¹, Subfield.inv_mem _ hfL, fun τ hτ => ?_⟩
    obtain ⟨-, hfv⟩ := valuation_eq_zpow_of_mem_lSp_of_not_mem hF hfA hfA' hτ
    have e : C.nInf (N : ℤ) V = 0 := by simp [Cv.nInf, Ne.symm hV]
    rw [map_inv₀, hfv, Finsupp.add_apply, e, add_zero, ← zpow_neg, neg_neg]

theorem localEquationExistence₂_of : LocalEquationExistence₂ := localEquationExistence_of_existsFunctionOfOrder existsFunctionOfOrder_holds

end PadicSections.G.Mv
