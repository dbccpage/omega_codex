import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.FunctionFieldAutomorphism

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace PlaceValueHomSpan

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

def genericValueRingHom (hCf : CurveWithFormSecondClause) (hGn : PlaceDivisorTowerClause) (hGv : GenericValuesStatement) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω}
    (hC : C.IsCurveModel) {P : C.CurvePlace₂} (hP : C.IsGenericPointOver (k0 k k Ω) P) : ↥(C.FunctionSubfieldOver (k0 k k Ω)) →+* Ω where
  toFun x := C.vl P x
  map_one' := by
    have := PlaceValueProductConjugate.value_algebraMap_eq P (1 : Ω)
    rwa [map_one] at this
  map_mul' x y := PlaceValueProductConjugate.value_mul_of_valuation_lt_one P
    (FunctionFieldAutomorphism.res hCf hGn hp hU hC P (FunctionFieldAutomorphism.gen_mem hGv hp hU hC hP x.2))
    (FunctionFieldAutomorphism.res hCf hGn hp hU hC P (FunctionFieldAutomorphism.gen_mem hGv hp hU hC hP y.2))
    (FunctionFieldAutomorphism.gen_mem hGv hp hU hC hP y.2)
  map_zero' := by
    have := PlaceValueProductConjugate.value_algebraMap_eq P (0 : Ω)
    rwa [map_zero] at this
  map_add' x y := PlaceValueProductConjugate.value_add_of_valuation_lt_one P
    (FunctionFieldAutomorphism.res hCf hGn hp hU hC P (FunctionFieldAutomorphism.gen_mem hGv hp hU hC hP x.2))
    (FunctionFieldAutomorphism.res hCf hGn hp hU hC P (FunctionFieldAutomorphism.gen_mem hGv hp hU hC hP y.2))

theorem span_t (hCf : CurveWithFormSecondClause) (hGn : PlaceDivisorTowerClause) (hGv : GenericValuesStatement) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω)
    {C : Cv k Ω} (hC : C.IsCurveModel) {P : C.CurvePlace₂} (hP : C.IsGenericPointOver (k0 k k Ω) P) (t₀ : C.F)
    (ht₀ : t₀ ∈ C.FunctionSubfieldOver (k0 k k Ω))
    (hexp : ∀ f ∈ C.FunctionSubfieldOver (k0 k k Ω), ∃ g : ℕ → C.F, (∀ r, g r ∈ C.FunctionSubfieldOver (k0 k k Ω)) ∧
      f = ∑ r ∈ Finset.range p, g r ^ p * t₀ ^ r) :
    ∀ a ∈ C.ptF (k0 k k Ω) P, ∃ b : Fin p → Ω, (∀ i, b i ∈ C.ptF (k0 k k Ω) P) ∧
      a = ∑ i, b i ^ p * C.vl P t₀ ^ (i : ℕ) := by
  intro a ha
  obtain ⟨f, hf, rfl⟩ := FunctionFieldAutomorphism.ex_of hGv hp hU hC hP ha
  obtain ⟨g, hg, hfg⟩ := hexp f hf
  set φ := genericValueRingHom hCf hGn hGv hp hU hC hP
  refine ⟨fun i => C.vl P (g i), fun i => placeValue_mem_ptF C _ P _ (hg i)
    (FunctionFieldAutomorphism.gen_mem hGv hp hU hC hP (hg i)), ?_⟩
  have e1 : (⟨f, hf⟩ : ↥(C.FunctionSubfieldOver (k0 k k Ω))) =
      ∑ r ∈ Finset.range p, (⟨g r, hg r⟩ : ↥(C.FunctionSubfieldOver (k0 k k Ω))) ^ p * ⟨t₀, ht₀⟩ ^ r := by
    apply Subtype.ext
    change f = _
    push_cast
    exact hfg
  have e2 := congrArg φ e1
  rw [map_sum] at e2
  change C.vl P f = _ at e2
  rw [e2, Finset.sum_range]
  simp only [map_mul, map_pow]
  rfl

end PlaceValueHomSpan

end PadicSections.G.Mv
