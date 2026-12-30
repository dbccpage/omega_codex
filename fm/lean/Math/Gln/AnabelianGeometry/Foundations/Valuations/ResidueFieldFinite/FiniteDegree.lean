import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G

open B Polynomial

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem isAlgebraic_adjoin_of_valuation_lt_one (V : HPlace ka K) {x z : K} (hz : z ∈ IntermediateField.adjoin ka {x})
    (hz0 : z ≠ 0) (hzm : V.1.valuation z < 1) :
    IsAlgebraic (IntermediateField.adjoin ka {z}) x := by
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff (F := ka) z).1 hz
  have hs : aeval x s ≠ 0 := by intro h; apply hz0; rw [hrs, h, div_zero]
  have hzs : z * aeval x s = aeval x r := by rw [hrs]; field_simp
  let zF : IntermediateField.adjoin ka {z} := ⟨z, IntermediateField.mem_adjoin_simple_self ka z⟩
  refine ⟨r.map (algebraMap ka _) - C zF * s.map (algebraMap ka _), ?_, ?_⟩
  · intro hP
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    obtain ⟨k, hk⟩ : ∃ k, s.coeff k ≠ 0 := by
      by_contra h
      push Not at h
      exact hs0 (Polynomial.ext fun n => by simpa using h n)
    have hc := congrArg (fun P => ((P.coeff k : IntermediateField.adjoin ka {z}) : K)) hP
    simp only [coeff_sub, coeff_map, coeff_C_mul, coeff_zero] at hc
    have hc' : algebraMap ka K (r.coeff k) = z * algebraMap ka K (s.coeff k) := by
      have := hc
      simp at this
      linear_combination this
    have hsk : algebraMap ka K (s.coeff k) ≠ 0 := by simpa using hk
    have hzc : z = algebraMap ka K (r.coeff k / s.coeff k) := by
      rw [map_div₀, hc', mul_div_cancel_right₀ _ hsk]
    have hzinv : z⁻¹ ∈ V.1 := by rw [hzc, ← map_inv₀]; exact V.2.1 _
    have hle := (V.1.valuation_le_one_iff _).2 hzinv
    have : V.1.valuation (z * z⁻¹) < 1 := by
      rw [map_mul]
      calc V.1.valuation z * V.1.valuation z⁻¹ ≤ V.1.valuation z * 1 := by gcongr
        _ < 1 := by simpa using hzm
    rw [mul_inv_cancel₀ hz0, map_one] at this
    exact lt_irrefl _ this
  · simp only [map_sub, map_mul, aeval_map_algebraMap, aeval_C]
    rw [IntermediateField.algebraMap_apply]
    exact sub_eq_zero.2 hzs.symm

end G
end PadicSections

namespace PadicSections
namespace G

open B Polynomial

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem finiteDimensional_adjoin_of_valuation_lt_one (V : HPlace ka K) (hfg : (⊤ : IntermediateField ka K).FG) {x z : K}
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin ka {x}) K)
    (hz : z ∈ IntermediateField.adjoin ka {x}) (hz0 : z ≠ 0) (hzm : V.1.valuation z < 1) :
    FiniteDimensional (IntermediateField.adjoin ka {z}) K := by
  let F := IntermediateField.adjoin ka {z}
  let L := IntermediateField.adjoin ka {x}
  have hxF : IsIntegral F x := (isAlgebraic_adjoin_of_valuation_lt_one V hz hz0 hzm).isIntegral
  let E : IntermediateField F K := IntermediateField.adjoin F {x}
  have hLE : L ≤ E.restrictScalars ka :=
    IntermediateField.adjoin_le_iff.2 (by
      simpa using IntermediateField.mem_adjoin_simple_self F x)
  let φ : L →+* E :=
    { toFun := fun t => ⟨t, hLE t.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra L E := φ.toAlgebra
  haveI : IsScalarTower L E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hinj : Function.Injective (algebraMap L E) := fun a b h =>
    Subtype.ext (congrArg (fun w : E => (w : K)) h)
  haveI : Algebra.IsAlgebraic E K := ⟨fun t => (halg.isAlgebraic t).extendScalars hinj⟩
  haveI : Algebra.IsAlgebraic F E := IntermediateField.isAlgebraic_adjoin_simple hxF
  haveI : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.trans F E K
  obtain ⟨S, hS⟩ := hfg
  have htop : IntermediateField.adjoin F (S : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro t _
    have h1 : t ∈ IntermediateField.adjoin ka (S : Set K) := by rw [hS]; trivial
    have h2 : IntermediateField.adjoin ka (S : Set K) ≤
        (IntermediateField.adjoin F (S : Set K)).restrictScalars ka :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin F _)
    exact h2 h1
  have hfin : FiniteDimensional F (IntermediateField.adjoin F (S : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun t _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := F) t).isIntegral
  rw [htop] at hfin
  exact Module.Finite.equiv (IntermediateField.topEquiv (F := F) (E := K)).toLinearEquiv

end G
end PadicSections
