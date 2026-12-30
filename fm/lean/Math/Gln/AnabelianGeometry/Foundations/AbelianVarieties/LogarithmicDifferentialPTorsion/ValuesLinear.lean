import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.IndependentForms
import Gln.AnabelianGeometry.Foundations.Curves.Divisors.ValueAtRationalPlace
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace PlaceValueLinearity

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem value_eq_of_valuation_sub_lt_one₃ (V : C.CurvePlace₂) (f : C.F) (a : Ω) (h : V.1.valuation (f - algebraMap Ω C.F a) < 1) :
    C.vl V f = a := by
  unfold Cv.vl
  rw [dif_pos ⟨a, h⟩]
  have hb := Classical.choose_spec (⟨a, h⟩ : ∃ a : Ω, V.1.valuation (f - algebraMap Ω C.F a) < 1)
  exact (PlaceValueExistence.vl_eq_of_valuation_sub_lt_one V f _ hb).symm.trans (PlaceValueExistence.vl_eq_of_valuation_sub_lt_one V f a h)

variable [IsAlgClosed Ω]

theorem valuation_sub_value_lt_one₄ (hF : B.IsFunField Ω C.F) (V : C.CurvePlace₂) (f : C.F) (hf : f ∈ V.1) :
    V.1.valuation (f - algebraMap Ω C.F (C.vl V f)) < 1 := by
  obtain ⟨a, ha⟩ := PlaceValueExistence.exists_valuation_sub_lt_one_of_deg_one V (PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hF V) f hf
  rw [value_eq_of_valuation_sub_lt_one₃ C V f a ha]; exact ha

theorem value_add₂ (hF : B.IsFunField Ω C.F) (V : C.CurvePlace₂) (f g : C.F) (hf : f ∈ V.1) (hg : g ∈ V.1) :
    C.vl V (f + g) = C.vl V f + C.vl V g := by
  apply value_eq_of_valuation_sub_lt_one₃
  have e : f + g - algebraMap Ω C.F (C.vl V f + C.vl V g) =
      (f - algebraMap Ω C.F (C.vl V f)) + (g - algebraMap Ω C.F (C.vl V g)) := by
    rw [map_add]; ring
  rw [e]
  exact lt_of_le_of_lt (V.1.valuation.map_add _ _) (max_lt (valuation_sub_value_lt_one₄ C hF V f hf) (valuation_sub_value_lt_one₄ C hF V g hg))

theorem value_algebraMap₃ (V : C.CurvePlace₂) (c : Ω) : C.vl V (algebraMap Ω C.F c) = c := by
  apply value_eq_of_valuation_sub_lt_one₃; simp

theorem value_mul₃ (hF : B.IsFunField Ω C.F) (V : C.CurvePlace₂) (f g : C.F) (hf : f ∈ V.1) (hg : g ∈ V.1) :
    C.vl V (f * g) = C.vl V f * C.vl V g := by
  apply value_eq_of_valuation_sub_lt_one₃
  set a := C.vl V f
  set b := C.vl V g
  have ha := valuation_sub_value_lt_one₄ C hF V f hf
  have hb := valuation_sub_value_lt_one₄ C hF V g hg
  have e : f * g - algebraMap Ω C.F (a * b) =
      (f - algebraMap Ω C.F a) * g + algebraMap Ω C.F a * (g - algebraMap Ω C.F b) := by
    rw [map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (V.1.valuation.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact mul_lt_one_of_lt_of_le ha ((V.1.valuation_le_one_iff _).2 hg)
  · rw [map_mul]
    calc V.1.valuation (algebraMap Ω C.F a) * V.1.valuation (g - algebraMap Ω C.F b)
        ≤ 1 * V.1.valuation (g - algebraMap Ω C.F b) := by
          gcongr; exact (V.1.valuation_le_one_iff _).2 (V.2.1 a)
      _ < 1 := by rw [one_mul]; exact hb

theorem value_smul₂ (hF : B.IsFunField Ω C.F) (V : C.CurvePlace₂) (c : Ω) (f : C.F) (hf : f ∈ V.1) :
    C.vl V (c • f) = c * C.vl V f := by
  rw [Algebra.smul_def, value_mul₃ C hF V _ _ (V.2.1 c) hf, value_algebraMap₃]

theorem value_sum₂ (hF : B.IsFunField Ω C.F) (V : C.CurvePlace₂) {ι : Type} (s : Finset ι) (f : ι → C.F)
    (hf : ∀ i ∈ s, f i ∈ V.1) : C.vl V (∑ i ∈ s, f i) = ∑ i ∈ s, C.vl V (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using value_algebraMap₃ C V 0
  | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx,
        value_add₂ C hF V _ _ (hf x (Finset.mem_insert_self _ _)) (V.1.sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

end PlaceValueLinearity

end PadicSections.G.Mv
