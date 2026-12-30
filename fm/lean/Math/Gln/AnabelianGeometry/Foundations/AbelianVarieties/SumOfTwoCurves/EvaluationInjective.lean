import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.MultiplicationInvariance
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.PlaceValue

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section ZD

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

@[instance_reducible]
def FunctionAlgebraEvaluation.rationalFunctionsAlgebra (C : Cv K Ω) (L : IntermediateField K Ω) : Algebra L (C.FunctionSubfieldOver L) :=
  (RingHom.codRestrict ((algebraMap Ω C.F).comp (algebraMap L Ω)) (C.FunctionSubfieldOver L)
    (fun c => Subfield.subset_closure (Or.inr ⟨c, c.2, rfl⟩))).toAlgebra

theorem FunctionAlgebraEvaluation.coe_algebraMap_functionsOver_apply (C : Cv K Ω) (L : IntermediateField K Ω) (c : L) :
    ((@algebraMap L (C.FunctionSubfieldOver L) _ _ (FunctionAlgebraEvaluation.rationalFunctionsAlgebra C L) c : C.FunctionSubfieldOver L) : C.F) =
      algebraMap Ω C.F c := rfl

def FunctionAlgebraEvaluation.ev (C : Cv K Ω) (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω)
    (L : IntermediateField K Ω) (z : C.CurvePlace₂) (hz : ∀ f ∈ C.FunctionSubfieldOver L, f ∈ z.1) : C.FunctionSubfieldOver L →+* Ω where
  toFun f := C.vl z f
  map_one' := by
    have := C.placeValue_algebraMap₂ hF hΩ z 1
    simpa using this
  map_mul' a b := C.placeValue_mul₃ hF hΩ z (hz a a.2) (hz b b.2)
  map_zero' := by
    have := C.placeValue_algebraMap₂ hF hΩ z 0
    simpa using this
  map_add' a b := C.placeValue_add₂ hF hΩ z (hz a a.2) (hz b b.2)

def FunctionAlgebraEvaluation.evA (C : Cv K Ω) (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω)
    (L : IntermediateField K Ω) (z : C.CurvePlace₂) (hz : ∀ f ∈ C.FunctionSubfieldOver L, f ∈ z.1) :
    @AlgHom L (C.FunctionSubfieldOver L) Ω _ _ _ (FunctionAlgebraEvaluation.rationalFunctionsAlgebra C L) _ :=
  @AlgHom.mk L (C.FunctionSubfieldOver L) Ω _ _ _ (FunctionAlgebraEvaluation.rationalFunctionsAlgebra C L) _ (FunctionAlgebraEvaluation.ev C hF hΩ L z hz)
    (fun c => C.placeValue_algebraMap₂ hF hΩ z c)

theorem FunctionAlgebraEvaluation.ev_inj (C : Cv K Ω) (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω)
    (L : IntermediateField K Ω) (z : C.CurvePlace₂) (hz : ∀ f ∈ C.FunctionSubfieldOver L, f ∈ z.1) (hG : C.IsGenericPointOver L z) :
    Function.Injective (FunctionAlgebraEvaluation.ev C hF hΩ L z hz) := by
  rw [injective_iff_map_eq_zero]
  intro f hf0
  have hv : C.vl z f = 0 := hf0
  by_cases hc : (f : C.F) ∈ algebraMap Ω C.F '' (L : Set Ω)
  · obtain ⟨c, -, hcf⟩ := hc
    have : c = 0 := by rw [← C.placeValue_algebraMap₂ hF hΩ z c, hcf, hv]
    apply Subtype.ext
    rw [← hcf, this, map_zero]; rfl
  · exfalso
    apply hG f f.2 hc
    refine ⟨hz f f.2, 0, zero_mem L, ?_⟩
    have := C.valuation_sub_placeValue_lt_one_of_mem hF hΩ z (hz f f.2)
    rwa [hv] at this

end ZD

end PadicSections.G.Mv
