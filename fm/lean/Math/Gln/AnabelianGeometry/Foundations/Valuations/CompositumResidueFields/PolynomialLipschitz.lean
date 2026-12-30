import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.Statement

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial

theorem aeval_mem_valuationSubring_of_constants_mem₂ {M k : Type} [Field M] [Field k] [Algebra k M]
    (v : ValuationSubring M) (hk : ∀ c : k, algebraMap k M c ∈ v) (t : M) (ht : t ∈ v)
    (h : Polynomial k) : aeval t h ∈ v := by
  rw [Polynomial.aeval_eq_sum_range]
  exact sum_mem (fun i _ => by
    rw [Algebra.smul_def]; exact mul_mem (hk _) (pow_mem ht _))

theorem valuation_aeval_sub_aeval_le {M k : Type} [Field M] [Field k] [Algebra k M]
    (v : ValuationSubring M) (hk : ∀ c : k, algebraMap k M c ∈ v) (x y : M) (hx : x ∈ v)
    (hy : y ∈ v) (h : Polynomial k) :
    v.valuation (aeval x h - aeval y h) ≤ v.valuation (x - y) := by
  let f : k →+* v := (algebraMap k M).codRestrict v.toSubring hk
  have hev : ∀ z : v, ((((h.map f).eval z : v)) : M) = aeval (z : M) h := by
    intro z
    rw [Polynomial.eval_map, Polynomial.aeval_def]
    have := Polynomial.hom_eval₂ h f (algebraMap v M) z
    exact this
  obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub (⟨x, hx⟩ : v) ⟨y, hy⟩ (h.map f)
  have e : aeval x h - aeval y h = (x - y) * (c : M) := by
    rw [← hev ⟨x, hx⟩, ← hev ⟨y, hy⟩]
    have := congrArg (fun w : v => (w : M)) hc
    simpa using this
  rw [e, map_mul]
  calc v.valuation (x - y) * v.valuation (c : M) ≤ v.valuation (x - y) * 1 := by
        gcongr; exact (v.valuation_le_one_iff _).2 c.2
    _ = v.valuation (x - y) := mul_one _

end KummerReductionSourceData
end G
end PadicSections
