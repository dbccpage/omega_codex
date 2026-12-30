import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.Statements
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.Curves.LeadingCoefficient.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem curve_value_algebraMap {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (V : C.CurvePlace₂) (b : Ω) :
    C.vl V (algebraMap Ω C.F b) = b := by
  have h : ∃ a : Ω, V.1.valuation (algebraMap Ω C.F b - algebraMap Ω C.F a) < 1 :=
    ⟨b, by rw [sub_self, map_zero]; exact zero_lt_one⟩
  unfold Cv.vl
  rw [dif_pos h]
  have hs := Classical.choose_spec h
  by_contra hne
  have hne' : b - Classical.choose h ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  rw [← map_sub] at hs
  have h1 : algebraMap Ω C.F (b - Classical.choose h) ∈ V.1 := V.2.1 _
  have h2 : algebraMap Ω C.F (b - Classical.choose h)⁻¹ ∈ V.1 := V.2.1 _
  have hu : V.1.valuation (algebraMap Ω C.F (b - Classical.choose h)) = 1 := by
    have e : algebraMap Ω C.F (b - Classical.choose h) * algebraMap Ω C.F (b - Classical.choose h)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hne', map_one]
    have v1 := (V.1.valuation_le_one_iff _).2 h1
    have v2 := (V.1.valuation_le_one_iff _).2 h2
    have v3 := congrArg V.1.valuation e
    rw [map_mul, map_one] at v3
    refine le_antisymm v1 ?_
    have := mul_le_mul_right v2 (V.1.valuation (algebraMap Ω C.F (b - Classical.choose h)))
    rwa [v3, mul_one] at this
  rw [hu] at hs
  exact lt_irrefl _ hs

theorem mem_place_of_mem_span_inter {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (V : C.CurvePlace₂) :
    ∀ x ∈ Submodule.span Ω ((C.F₀ : Set C.F) ∩ (V.1 : Set C.F)), x ∈ V.1 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hy.2
  | zero => exact V.1.zero_mem
  | add y z _ _ hy hz => exact V.1.add_mem y z hy hz
  | smul a y _ hy => rw [Algebra.smul_def]; exact V.1.mul_mem _ _ (V.2.1 a) hy

theorem span_rational_integral_mul_mem {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (V : C.CurvePlace₂)
    (x y : C.F) (hx : x ∈ Submodule.span Ω ((C.F₀ : Set C.F) ∩ (V.1 : Set C.F)))
    (hy : y ∈ Submodule.span Ω ((C.F₀ : Set C.F) ∩ (V.1 : Set C.F))) :
    x * y ∈ Submodule.span Ω ((C.F₀ : Set C.F) ∩ (V.1 : Set C.F)) := by
  have := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨u, hu, w, hw, rfl⟩
  exact ⟨C.F₀.mul_mem hu.1 hw.1, V.1.mul_mem _ _ hu.2 hw.2⟩

end PadicSections.G.Mv
