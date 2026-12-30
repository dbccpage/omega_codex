import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.RiemannRochSpaceRational
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.FiniteZeros

noncomputable section

open Classical

namespace PadicSections.G.RegularFunctionValues

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem val_exists {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F]
    (hF : B.IsFunField Ω F) (V : B.HPlace Ω F) (f : F) (hf : f ∈ V.1) :
    ∃ a : Ω, V.1.valuation (f - algebraMap Ω F a) < 1 := by
  obtain ⟨-, -, -, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base Ω F hF
  have h1 := hdeg V
  unfold B.HPlace.deg at h1
  set Q := (V.max).comap V.ring.subtype
  let one : V.ring := ⟨1, V.1.one_mem⟩
  have hq1 : Submodule.Quotient.mk (p := Q) one ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    intro h
    have : V.1.valuation (1 : F) < 1 := h
    rw [map_one] at this
    exact lt_irrefl _ this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hq1).1 h1
    (Submodule.Quotient.mk (p := Q) (⟨f, hf⟩ : V.ring))
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero] at hc
  have h2 : V.1.valuation (c • (1 : F) - f) < 1 := hc
  rw [Algebra.smul_def, mul_one, ← Valuation.map_neg, neg_sub] at h2
  exact h2

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem valuation_sub_curveValue_lt_one [IsAlgClosed Ω] (C : Cv k Ω) (hF : B.IsFunField Ω C.F) (V : C.CurvePlace₂) (f : C.F)
    (hf : f ∈ V.1) : V.1.valuation (f - algebraMap Ω C.F (C.vl V f)) < 1 := by
  have hex := val_exists hF V f hf
  unfold Cv.vl
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem curveValue_add [IsAlgClosed Ω] (C : Cv k Ω) (hF : B.IsFunField Ω C.F) (V : C.CurvePlace₂) (f g : C.F)
    (hf : f ∈ V.1) (hg : g ∈ V.1) : C.vl V (f + g) = C.vl V f + C.vl V g := by
  apply PadicSections.G.RiemannRochSpaceRational.curveValue_eq_of_valuation_sub_lt_one
  have : f + g - algebraMap Ω C.F (C.vl V f + C.vl V g) =
      (f - algebraMap Ω C.F (C.vl V f)) + (g - algebraMap Ω C.F (C.vl V g)) := by
    rw [map_add]
    ring
  rw [this]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (valuation_sub_curveValue_lt_one C hF V f hf) (valuation_sub_curveValue_lt_one C hF V g hg))

theorem curveValue_smul [IsAlgClosed Ω] (C : Cv k Ω) (hF : B.IsFunField Ω C.F) (V : C.CurvePlace₂) (c : Ω) (f : C.F)
    (hf : f ∈ V.1) : C.vl V (c • f) = c * C.vl V f := by
  apply PadicSections.G.RiemannRochSpaceRational.curveValue_eq_of_valuation_sub_lt_one
  have : c • f - algebraMap Ω C.F (c * C.vl V f) =
      algebraMap Ω C.F c * (f - algebraMap Ω C.F (C.vl V f)) := by
    rw [Algebra.smul_def, map_mul]
    ring
  rw [this, map_mul]
  have hc : V.1.valuation (algebraMap Ω C.F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  exact lt_of_le_of_lt (mul_le_of_le_one_left' hc) (valuation_sub_curveValue_lt_one C hF V f hf)

theorem regular_of_mem_riemannRochSpace_nsmul_point [IsAlgClosed Ω] (C : Cv k Ω) (hF : B.IsFunField Ω C.F) (V₀ V : C.CurvePlace₂) (hV : V ≠ V₀)
    (N : ℕ) : ∀ u ∈ B.LSp ((N : ℤ) • C.pnt V₀), u ∈ V.1 := by
  obtain ⟨-, hU, -⟩ := PadicSections.V.CBaseT_base Ω C.F hF
  obtain ⟨t, ht⟩ := hU V
  have hle : B.LSp ((N : ℤ) • C.pnt V₀) ≤ V.ring := by
    apply Submodule.span_le.2
    intro f hf
    have h1 := hf V t ht
    have h0 : ((N : ℤ) • C.pnt V₀) V = 0 := by
      simp [Cv.pnt, Finsupp.single_apply, Ne.symm hV]
    rw [h0, neg_zero, zpow_zero] at h1
    exact (V.1.valuation_le_one_iff f).1 h1
  intro u hu
  exact hle hu

end PadicSections.G.RegularFunctionValues
