import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.SecondOrderCongruence

noncomputable section

namespace PadicSections.G.ThetaVarieties

open PadicSections.G.SpanGeneration PadicSections.G.SecondOrderCongruence

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem nInf_apply_inf₂ (N : ℤ) : (C.nInf N) C.inf = N := by
  rw [Cv.nInf, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

theorem nInf_apply_of_ne₂ {V : C.CurvePlace₂} (hV : ¬ V = C.inf) (N : ℤ) : (C.nInf N) V = 0 := by
  rw [Cv.nInf, Finsupp.smul_apply, Finsupp.single_eq_of_ne hV, smul_zero]

theorem exists_rational_function_exact_pole_at_inf [IsAlgClosed Ω] (hF : B.IsFunField Ω C.F) (hg : B.IsGenus Ω C.F C.g)
    (hsp : ∀ N : ℕ, B.LSp (C.nInf N) = Submodule.span Ω ((B.LSp (C.nInf N) : Set C.F) ∩ C.F₀))
    {t0 : C.F} (ht0 : B.IsUnif C.inf t0) (N : ℕ) (hN : 2 * (C.g : ℤ) ≤ N) :
    ∃ f ∈ C.F₀, f ≠ 0 ∧ f ∈ B.LSp (C.nInf N) ∧
      C.inf.1.valuation f = C.inf.1.valuation t0 ^ (-(N : ℤ)) := by
  obtain ⟨h, h1, h2⟩ := drop hF hg (C.nInf N) C.inf (by rw [Cv.nInf, deg_zsmul_single_one hF]; linarith)
  obtain ⟨f, hf0, hf1, hf2⟩ := span_gen _ _ (hsp N) _ h1 h2
  refine ⟨f, hf0, ne_zero_of_notin hf2, hf1, ?_⟩
  have hn := notin ht0 hf1 hf2
  have hv : C.inf.1.valuation f ≤ C.inf.1.valuation t0 ^ (-(C.nInf N C.inf)) :=
    (PadicSections.G.mem_riemannRochSpace_iff_inL₃.mp hf1) _ _ ht0
  rw [nInf_apply_inf₂] at hn hv
  exact exact_ord hF ht0 (ne_zero_of_notin hf2) hv hn

end

theorem formHasUniformizers_holds : FormHasUniformizers := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hmd
  haveI : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨hF, hg, hg1, -, -, -, -, -, -, -, hsp⟩ := hmd
  intro V
  obtain ⟨t0, ht0⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 V
  by_cases hV : V = C.inf
  · rw [hV] at ht0 ⊢
    obtain ⟨f₁, hf₁0, hf₁n, -, hv₁⟩ := exists_rational_function_exact_pole_at_inf C hF hg hsp ht0 (2 * C.g) (by push_cast; linarith)
    obtain ⟨f₂, hf₂0, hf₂n, -, hv₂⟩ :=
      exists_rational_function_exact_pole_at_inf C hF hg hsp ht0 (2 * C.g + 1) (by push_cast; linarith)
    have hv : C.inf.1.valuation (f₁ * f₂⁻¹) = C.inf.1.valuation t0 := by
      rw [map_mul, map_inv₀, hv₁, hv₂, ← zpow_neg, ← zpow_add₀ (B.Voc_unif_ne_zero _ ht0)]
      rw [show (-(((2 * C.g : ℕ)) : ℤ)) + -(-(((2 * C.g + 1 : ℕ)) : ℤ)) = 1 by push_cast; ring,
        zpow_one]
    have hmem : f₁ * f₂⁻¹ ∈ C.F₀ := mul_mem hf₁0 (inv_mem hf₂0)
    have hlt : C.inf.1.valuation (f₁ * f₂⁻¹) < 1 := hv ▸ ht0.1
    have hvl : C.vl C.inf (f₁ * f₂⁻¹) = 0 :=
      C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF ‹_› C.inf (by rw [map_zero, sub_zero]; exact hlt)
    refine ⟨f₁ * f₂⁻¹, hmem, (C.inf.1.valuation_le_one_iff _).1 hlt.le, ?_⟩
    rw [hvl, map_zero, sub_zero]
    exact isUnif_of_eq ht0 hv
  · have hdeg : 2 * (C.g : ℤ) - 1 <
        B.HDiv.deg (C.nInf ((2 * C.g + 2 : ℕ) : ℤ) - Finsupp.single V 1) := by
      rw [PadicSections.G.RiemannRochInterpolation.deg_sub, PadicSections.G.RiemannRochInterpolation.deg_single, place_deg_eq_one₃ hF, Cv.nInf, deg_zsmul_single_one hF]
      push_cast; linarith
    obtain ⟨h, h1, h2⟩ := drop hF hg _ V hdeg
    have hDV : (C.nInf ((2 * C.g + 2 : ℕ) : ℤ) - Finsupp.single V 1 : C.Dv) V = -1 := by
      rw [Finsupp.coe_sub, Pi.sub_apply, nInf_apply_of_ne₂ C hV, Finsupp.single_eq_same]; ring
    have hn := notin ht0 h1 h2
    rw [hDV, show (-(-1 : ℤ) + 1) = 2 by norm_num] at hn
    have hv1 : V.1.valuation h ≤ V.1.valuation t0 ^ (1 : ℤ) := by
      have := (PadicSections.G.mem_riemannRochSpace_iff_inL₃.mp h1) V t0 ht0
      rw [hDV, show (-(-1 : ℤ)) = 1 by norm_num] at this
      exact this
    have ht2 : V.1.valuation t0 ^ (2 : ℤ) < 1 :=
      lt_of_le_of_lt ((PadicSections.G.ThetaVarieties.RiemannRochSpaceMembership₂.valuation_zpow_le_zpow_iff_of_isUnif₃ ht0).2 (by norm_num : (1 : ℤ) ≤ 2))
        (by rw [zpow_one]; exact ht0.1)
    have hW : h ∉ W2 V t0 := by
      rintro ⟨a, ha⟩
      by_cases ha0 : a = 0
      · rw [ha0, map_zero, sub_zero] at ha; exact hn ha
      · have hlt : V.1.valuation (algebraMap Ω C.F a) < 1 := by
          have e : algebraMap Ω C.F a = h - (h - algebraMap Ω C.F a) := by ring
          rw [e]
          refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
          · exact lt_of_le_of_lt hv1 (by rw [zpow_one]; exact ht0.1)
          · exact lt_of_le_of_lt ha ht2
        rw [valuation_const_eq_one V ha0] at hlt; exact lt_irrefl _ hlt
    have hle : B.LSp (C.nInf ((2 * C.g + 2 : ℕ) : ℤ) - Finsupp.single V 1) ≤
        B.LSp (C.nInf ((2 * C.g + 2 : ℕ) : ℤ)) :=
      mono (sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one))
    obtain ⟨f, hf0, hf1, hf2⟩ := span_gen _ _ (hsp (2 * C.g + 2)) _ (hle h1) hW
    have hfV : f ∈ V.1 := by
      have := (PadicSections.G.mem_riemannRochSpace_iff_inL₃.mp hf1) V t0 ht0
      rw [nInf_apply_of_ne₂ C hV, neg_zero, zpow_zero] at this
      exact (V.1.valuation_le_one_iff _).1 this
    refine ⟨f, hf0, hfV, ?_⟩
    have hx1 : V.1.valuation (f - algebraMap Ω C.F (C.vl V f)) < 1 := C.valuation_sub_placeValue_lt_one_of_mem hF ‹_› V hfV
    have hx2 : ¬ V.1.valuation (f - algebraMap Ω C.F (C.vl V f)) ≤ V.1.valuation t0 ^ (2 : ℤ) :=
      fun hc => hf2 ⟨C.vl V f, hc⟩
    have hx0 : f - algebraMap Ω C.F (C.vl V f) ≠ 0 := by
      intro hx; rw [hx, map_zero] at hx2; exact hx2 zero_le'
    obtain ⟨n, hn'⟩ := ord hF ht0 hx0
    rw [hn'] at hx1 hx2
    have b1 : ¬ n ≤ 0 := fun hc => absurd hx1 (not_lt.2 (by
      rw [← zpow_zero (V.1.valuation t0)]; exact (PadicSections.G.ThetaVarieties.RiemannRochSpaceMembership₂.valuation_zpow_le_zpow_iff_of_isUnif₃ ht0).2 hc))
    have b2 : ¬ 2 ≤ n := fun hc => hx2 ((PadicSections.G.ThetaVarieties.RiemannRochSpaceMembership₂.valuation_zpow_le_zpow_iff_of_isUnif₃ ht0).2 hc)
    have hn1 : n = 1 := by omega
    exact isUnif_of_eq ht0 (by rw [hn', hn1, zpow_one])

end PadicSections.G.ThetaVarieties
