import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.ConjugateValue
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.FunctionFieldAlgebra
import Gln.AnabelianGeometry.Foundations.Curves.CoordinateReduction.CoefficientLinearity
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.Statement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MorphismConstruction.ChartData

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace FunctionFieldAutomorphism

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem res (hCf : CurveWithFormSecondClause) (hGn : PlaceDivisorTowerClause) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω}
    (hC : C.IsCurveModel) (V : C.CurvePlace₂) {f : C.F} (hf : f ∈ V.1) :
    V.1.valuation (f - algebraMap Ω C.F (C.vl V f)) < 1 := by
  obtain ⟨t, -, -, ht⟩ := (hGn p k k Ω hp hU C hC).1 V
  exact Cv.valuation_sub_placeValue_lt_one₅ (hasLaurentCoefficients_of_isUniversalDomain hCf p k k Ω hp hU C hC) ht hf

theorem gen_mem (hGv : GenericValuesStatement) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω} (hC : C.IsCurveModel)
    {P : C.CurvePlace₂} (hP : C.IsGenericPointOver (k0 k k Ω) P) {f : C.F} (hf : f ∈ C.FunctionSubfieldOver (k0 k k Ω)) : f ∈ P.1 :=
  ((hGv p k k Ω hp hU C hC (k0 k k Ω)).2 P).1.1 hP f hf

theorem ex_of (hGv : GenericValuesStatement) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω} (hC : C.IsCurveModel)
    {P : C.CurvePlace₂} (hP : C.IsGenericPointOver (k0 k k Ω) P) {a : Ω} (ha : a ∈ C.ptF (k0 k k Ω) P) :
    ∃ f ∈ C.FunctionSubfieldOver (k0 k k Ω), C.vl P f = a := by
  obtain ⟨f, ⟨hf, hfa⟩, -⟩ := (((hGv p k k Ω hp hU C hC (k0 k k Ω)).2 P).2.1 hP a ha).1
  exact ⟨f, hf, hfa⟩

abbrev FunctionsOverBase (C : Cv k Ω) : Type := ↥(C.FunctionSubfieldOver (k0 k k Ω))

instance FunctionsOverBase.alg (C : Cv k Ω) : Algebra k (FunctionsOverBase C) := FunctionsOverBaseAlgebra.baseFunctionsAlgebra C

theorem omega_ex (hCf : CurveWithFormSecondClause) (hGn : PlaceDivisorTowerClause) (hGv : GenericValuesStatement) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω)
    {C : Cv k Ω} (hC : C.IsCurveModel) {P V' : C.CurvePlace₂} (hP : C.IsGenericPointOver (k0 k k Ω) P) (hV' : C.IsGenericPointOver (k0 k k Ω) V')
    (hA : C.ptF (k0 k k Ω) V' = C.ptF (k0 k k Ω) P) :
    ∃ w : FunctionsOverBase C ≃ₐ[k] FunctionsOverBase C, ∀ x : FunctionsOverBase C, C.vl P (w x : C.F) = C.vl V' (x : C.F) := by
  set S := FunctionsOverBase C
  have hexP : ∀ x : S, ∃ y : S, C.vl P (y : C.F) = C.vl V' (x : C.F) := by
    intro x
    have ha : C.vl V' (x : C.F) ∈ C.ptF (k0 k k Ω) P := by
      rw [← hA]
      exact placeValue_mem_ptF C _ V' x x.2 (gen_mem hGv hp hU hC hV' x.2)
    obtain ⟨f, hf, hfa⟩ := ex_of hGv hp hU hC hP ha
    exact ⟨⟨f, hf⟩, hfa⟩
  have hexV : ∀ x : S, ∃ y : S, C.vl V' (y : C.F) = C.vl P (x : C.F) := by
    intro x
    have ha : C.vl P (x : C.F) ∈ C.ptF (k0 k k Ω) V' := by
      rw [hA]
      exact placeValue_mem_ptF C _ P x x.2 (gen_mem hGv hp hU hC hP x.2)
    obtain ⟨f, hf, hfa⟩ := ex_of hGv hp hU hC hV' ha
    exact ⟨⟨f, hf⟩, hfa⟩
  choose w hw using hexP
  choose w' hw' using hexV
  have uP : ∀ y₁ y₂ : S, C.vl P (y₁ : C.F) = C.vl P (y₂ : C.F) → y₁ = y₂ := fun y₁ y₂ h =>
    Subtype.ext (eq_of_value_eq_at_genericPoint hGv hp hU hC hP y₁.2 y₂.2 h)
  have uV : ∀ y₁ y₂ : S, C.vl V' (y₁ : C.F) = C.vl V' (y₂ : C.F) → y₁ = y₂ := fun y₁ y₂ h =>
    Subtype.ext (eq_of_value_eq_at_genericPoint hGv hp hU hC hV' y₁.2 y₂.2 h)
  have rP : ∀ y : S, P.1.valuation ((y : C.F) - algebraMap Ω C.F (C.vl P y)) < 1 := fun y =>
    res hCf hGn hp hU hC P (gen_mem hGv hp hU hC hP y.2)
  have rV : ∀ y : S, V'.1.valuation ((y : C.F) - algebraMap Ω C.F (C.vl V' y)) < 1 := fun y =>
    res hCf hGn hp hU hC V' (gen_mem hGv hp hU hC hV' y.2)
  have addP : ∀ y₁ y₂ : S, C.vl P ((y₁ + y₂ : S) : C.F) = C.vl P y₁ + C.vl P y₂ := fun y₁ y₂ =>
    PlaceValueProductConjugate.value_add_of_valuation_lt_one P (rP y₁) (rP y₂)
  have addV : ∀ y₁ y₂ : S, C.vl V' ((y₁ + y₂ : S) : C.F) = C.vl V' y₁ + C.vl V' y₂ := fun y₁ y₂ =>
    PlaceValueProductConjugate.value_add_of_valuation_lt_one V' (rV y₁) (rV y₂)
  have mulP : ∀ y₁ y₂ : S, C.vl P ((y₁ * y₂ : S) : C.F) = C.vl P y₁ * C.vl P y₂ := fun y₁ y₂ =>
    PlaceValueProductConjugate.value_mul_of_valuation_lt_one P (rP y₁) (rP y₂) (gen_mem hGv hp hU hC hP y₂.2)
  have mulV : ∀ y₁ y₂ : S, C.vl V' ((y₁ * y₂ : S) : C.F) = C.vl V' y₁ * C.vl V' y₂ := fun y₁ y₂ =>
    PlaceValueProductConjugate.value_mul_of_valuation_lt_one V' (rV y₁) (rV y₂) (gen_mem hGv hp hU hC hV' y₂.2)
  have cst : ∀ (V : C.CurvePlace₂) (c : k), C.vl V ((algebraMap k S c : S) : C.F) = algebraMap k Ω c := by
    intro V c
    show C.vl V (algebraMap Ω C.F (algebraMap k Ω c)) = _
    exact PlaceValueProductConjugate.value_algebraMap_eq V (algebraMap k Ω c)
  have one : ∀ (V : C.CurvePlace₂), C.vl V ((1 : S) : C.F) = 1 := by
    intro V
    have := PlaceValueProductConjugate.value_algebraMap_eq V (1 : Ω)
    rwa [map_one] at this
  refine ⟨AlgEquiv.ofRingEquiv (f := {
    toFun := w, invFun := w',
    left_inv := fun x => uV _ _ (by rw [hw', hw]),
    right_inv := fun x => uP _ _ (by rw [hw, hw']),
    map_mul' := fun x y => uP _ _ (by rw [hw, mulV, mulP, hw, hw]),
    map_add' := fun x y => uP _ _ (by rw [hw, addV, addP, hw, hw]) }) ?_, fun x => hw x⟩
  intro c
  apply uP
  change C.vl P (w (algebraMap k S c) : C.F) = _
  rw [hw, cst, cst]

end FunctionFieldAutomorphism

end PadicSections.G.Mv
