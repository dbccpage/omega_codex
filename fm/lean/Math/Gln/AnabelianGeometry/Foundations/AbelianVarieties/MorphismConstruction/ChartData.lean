import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MorphismConstruction.GenericPointValue
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.LocalDenominators
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.IntegralSpan
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.ValueCriterion
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.Specialization

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section A

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem inv_mem_and_value_inv (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (h0 : C.IsCurveModel) (V : C.CurvePlace₂)
    {g : C.F} (hg : g ∈ V.1) (hv : C.vl V g ≠ 0) : g⁻¹ ∈ V.1 ∧ C.vl V g⁻¹ = (C.vl V g)⁻¹ := by
  obtain ⟨t, -, -, hτ⟩ := (gn_holds₃ p K k Ω hp hU C h0).1 V
  have hc := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C h0
  have hs := Cv.valuation_sub_placeValue_lt_one₅ hc hτ hg
  have hcv : V.1.valuation (algebraMap Ω C.F (C.vl V g)) = 1 := by
    have h1 : algebraMap Ω C.F (C.vl V g) ∈ V.1 := V.2.1 _
    have h2 : algebraMap Ω C.F (C.vl V g)⁻¹ ∈ V.1 := V.2.1 _
    have a1 := (ValuationSubring.valuation_le_one_iff V.1 _).2 h1
    have a2 := (ValuationSubring.valuation_le_one_iff V.1 _).2 h2
    have a3 : V.1.valuation (algebraMap Ω C.F (C.vl V g)) * V.1.valuation (algebraMap Ω C.F (C.vl V g)⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hv, map_one, map_one]
    by_contra hne
    have hlt := lt_of_le_of_ne a1 hne
    have : V.1.valuation (algebraMap Ω C.F (C.vl V g)) * V.1.valuation (algebraMap Ω C.F (C.vl V g)⁻¹) < 1 :=
      mul_lt_one_of_lt_of_le hlt a2
    rw [a3] at this
    exact lt_irrefl _ this
  have hgv : V.1.valuation g = 1 := by
    have e : g = (g - algebraMap Ω C.F (C.vl V g)) + algebraMap Ω C.F (C.vl V g) := by ring
    rw [e, Valuation.map_add_eq_of_lt_right]
    · exact hcv
    · rw [hcv]; exact hs
  have hg0 : g ≠ 0 := by
    intro h; rw [h, map_zero] at hgv; exact zero_ne_one hgv
  have hi : g⁻¹ ∈ V.1 := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hgv, inv_one]
  refine ⟨hi, ?_⟩
  have hm := curve_value_mul p K k Ω hp hU C h0 V g g⁻¹ hg hi
  rw [mul_inv_cancel₀ hg0, Cv.placeValue_one₂] at hm
  exact eq_inv_of_mul_eq_one_right hm.symm

variable (k) in
def CoordinateFunctionData (C : Cv K Ω) (P : C.CurvePlace₂) {T : ThetaVarietyData K Ω} {N : ℕ} (ψ : Fin N → T.M → Ω) (y : T.M)
    (f : Fin N → Fin N → C.F) : Prop :=
  ∀ j j0, ψ j0 y ≠ 0 → f j j0 ∈ C.FunctionSubfieldOver (k0 K k Ω) ∧ C.vl P (f j j0) = ψ j y / ψ j0 y

def HasPlaceCoordinates (C : Cv K Ω) {T : ThetaVarietyData K Ω} {N : ℕ} (ψ : Fin N → T.M → Ω) (y : T.M)
    (f : Fin N → Fin N → C.F) (V : C.CurvePlace₂) (X : T.M) : Prop :=
  ∃ j0, ψ j0 y ≠ 0 ∧ ψ j0 X ≠ 0 ∧ ∀ j, f j j0 ∈ V.1 ∧ ψ j X / ψ j0 X = C.vl V (f j j0)

theorem eq_of_value_eq_at_genericPoint (hGv : GenericValuesStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (h0 : C.IsCurveModel) {P : C.CurvePlace₂}
    (hP : C.IsGenericPointOver (k0 K k Ω) P) {f₁ f₂ : C.F} (h₁ : f₁ ∈ C.FunctionSubfieldOver (k0 K k Ω)) (h₂ : f₂ ∈ C.FunctionSubfieldOver (k0 K k Ω))
    (he : C.vl P f₁ = C.vl P f₂) : f₁ = f₂ := by
  have hG := (hGv p K k Ω hp hU C h0 (k0 K k Ω)).2 P
  have hin : ∀ g ∈ C.FunctionSubfieldOver (k0 K k Ω), g ∈ P.1 := hG.1.1 hP
  have ha := placeValue_mem_ptF C (k0 K k Ω) P f₁ h₁ (hin f₁ h₁)
  obtain ⟨g, -, hg⟩ := (hG.2.1 hP (C.vl P f₁) ha).1
  exact (hg f₁ ⟨h₁, rfl⟩).trans (hg f₂ ⟨h₂, he.symm⟩).symm

variable (hGv : GenericValuesStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (h0 : C.IsCurveModel) {P : C.CurvePlace₂}
  (hP : C.IsGenericPointOver (k0 K k Ω) P) {T : ThetaVarietyData K Ω} {N : ℕ} {ψ : Fin N → T.M → Ω} {y : T.M}
  {f : Fin N → Fin N → C.F} (hf : CoordinateFunctionData k C P ψ y f)

include hGv hp hU h0 hP hf

theorem chartRatio_mul {j j0 j1 : Fin N} (h0y : ψ j0 y ≠ 0) (h1y : ψ j1 y ≠ 0) :
    f j j1 = f j j0 * f j0 j1 := by
  have hin := ((hGv p K k Ω hp hU C h0 (k0 K k Ω)).2 P).1.1 hP
  apply eq_of_value_eq_at_genericPoint hGv hp hU h0 hP (hf j j1 h1y).1
    (Subfield.mul_mem _ (hf j j0 h0y).1 (hf j0 j1 h1y).1)
  rw [curve_value_mul p K k Ω hp hU C h0 P _ _ (hin _ (hf j j0 h0y).1) (hin _ (hf j0 j1 h1y).1),
    (hf j j1 h1y).2, (hf j j0 h0y).2, (hf j0 j1 h1y).2]
  field_simp

theorem chartRatio_self {j0 : Fin N} (h0y : ψ j0 y ≠ 0) : f j0 j0 = 1 := by
  apply eq_of_value_eq_at_genericPoint hGv hp hU h0 hP (hf j0 j0 h0y).1 (Subfield.one_mem _)
  rw [(hf j0 j0 h0y).2, Cv.placeValue_one₂, div_self h0y]

theorem coordinate_ne_zero_of_value_ne_zero {V : C.CurvePlace₂} {j j0 : Fin N} (h0y : ψ j0 y ≠ 0) (hv : C.vl V (f j j0) ≠ 0) :
    ψ j y ≠ 0 := by
  intro hj
  apply hv
  have e : f j j0 = 0 := by
    apply eq_of_value_eq_at_genericPoint hGv hp hU h0 hP (hf j j0 h0y).1 (Subfield.zero_mem _)
    rw [(hf j j0 h0y).2, hj, zero_div]
    have := curve_value_algebraMap C P 0
    rw [map_zero] at this
    exact this.symm
  rw [e]
  have := curve_value_algebraMap C V 0
  rw [map_zero] at this
  exact this

theorem hasPlaceCoordinates_change_chart {V : C.CurvePlace₂} {X : T.M} (hX : HasPlaceCoordinates C ψ y f V X) {j1 : Fin N}
    (h1X : ψ j1 X ≠ 0) : ψ j1 y ≠ 0 ∧ ∀ j, f j j1 ∈ V.1 ∧ ψ j X / ψ j1 X = C.vl V (f j j1) := by
  obtain ⟨j0, h0y, h0X, hj⟩ := hX
  have hv : C.vl V (f j1 j0) ≠ 0 := by
    rw [← (hj j1).2]; exact div_ne_zero h1X h0X
  have h1y := coordinate_ne_zero_of_value_ne_zero hGv hp hU h0 hP hf h0y hv
  have e01 : f j0 j1 = (f j1 j0)⁻¹ := by
    have := chartRatio_mul hGv hp hU h0 hP hf (j := j0) (j0 := j1) (j1 := j0) h1y h0y
    rw [chartRatio_self hGv hp hU h0 hP hf h0y] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  obtain ⟨hinv, hvinv⟩ := inv_mem_and_value_inv hp hU h0 V (hj j1).1 hv
  refine ⟨h1y, fun j => ?_⟩
  have em := chartRatio_mul hGv hp hU h0 hP hf (j := j) (j0 := j0) (j1 := j1) h0y h1y
  rw [e01] at em
  refine ⟨em ▸ Subring.mul_mem _ (hj j).1 hinv, ?_⟩
  rw [em, curve_value_mul p K k Ω hp hU C h0 V _ _ (hj j).1 hinv, hvinv, ← (hj j).2, ← (hj j1).2]
  field_simp

theorem sub_mem_lattice_of_hasPlaceCoordinates (hinj : ∀ X Y (a : Ω), (∀ j, ψ j Y = a * ψ j X) → Y - X ∈ T.Λ) {V : C.CurvePlace₂}
    {X X' : T.M} (hX : HasPlaceCoordinates C ψ y f V X) (hX' : HasPlaceCoordinates C ψ y f V X') : X' - X ∈ T.Λ := by
  obtain ⟨j0, h0y, h0X, hj⟩ := hX
  obtain ⟨j1, h1y, h1X', hj'⟩ := hX'
  have e := chartRatio_mul hGv hp hU h0 hP hf (j := j0) (j0 := j1) (j1 := j0) h1y h0y
  rw [chartRatio_self hGv hp hU h0 hP hf h0y] at e
  have hv : C.vl V (f j0 j1) ≠ 0 := by
    intro hz
    have := curve_value_mul p K k Ω hp hU C h0 V _ _ (hj' j0).1 (hj j1).1
    rw [← e, Cv.placeValue_one₂, hz, zero_mul] at this
    exact one_ne_zero this
  have h0X' : ψ j0 X' ≠ 0 := by
    intro hz; apply hv; rw [← (hj' j0).2, hz, zero_div]
  have hr := (hasPlaceCoordinates_change_chart hGv hp hU h0 hP hf ⟨j1, h1y, h1X', hj'⟩ h0X').2
  apply hinj X X' (ψ j0 X' / ψ j0 X)
  intro j
  have a1 := (hj j).2
  have a2 := (hr j).2
  rw [← a1] at a2
  field_simp at a2 ⊢
  linear_combination a2

end A

end PadicSections.G.Mv
