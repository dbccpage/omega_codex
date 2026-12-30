import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.ConstantGrowthStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.FiniteZerosPoles
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAbove.Finiteness

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem finite_places_liesOver {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    {K1 : IntermediateField K (HE.Cl K)} {ka1 : Type} [Field ka1] [Finite ka1] [Algebra ka1 K1]
    (hK1 : B.IsFunField ka1 K1) (v : B.HPlace ka K) :
    {w : B.HPlace ka1 K1 | PlaceLiesOver₄ w v}.Finite := by
  obtain ⟨x, hx⟩ : ∃ x : K, x ∉ v.1 := by
    by_contra hc
    push Not at hc
    exact v.2.2 (eq_top_iff.2 fun x _ => hc x)
  have hx0 : x ≠ 0 := by rintro rfl; exact hx v.1.zero_mem
  have hFZ := KummerReductionSourceData.finiteZerosAndPoles_of_finite_above KummerReductionSourceData.finiteValuationsAbove_proof ka1 K1 inferInstance hK1
    (algebraMap K K1 x) ((map_ne_zero _).2 hx0)
  refine (hFZ.preimage (fun a _ b _ h => Subtype.ext h)).subset ?_
  intro w hw
  refine ⟨w.2.2, fun h1 => hx ?_⟩
  have hw' : w.1.comap (algebraMap K K1) = v.1 := hw
  rw [← hw', ValuationSubring.mem_comap, ← ValuationSubring.valuation_le_one_iff, h1]

theorem cFDOverFinL_holds : PlacesOverFinite₂ := by
  intro p _ ka K _ _ _ _ _ _ K1 _ ka1 _ _ _ _ hK1 M
  have hU : {w : B.HPlace ka1 K1 | ∃ v ∈ M, PlaceLiesOver₄ w v}.Finite := by
    have : {w : B.HPlace ka1 K1 | ∃ v ∈ M, PlaceLiesOver₄ w v} = ⋃ v ∈ M, {w | PlaceLiesOver₄ w v} := by
      ext; simp
    rw [this]
    exact M.finite_toSet.biUnion fun v _ => finite_places_liesOver hK1 v
  exact ⟨hU.toFinset, fun w => by simp⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
