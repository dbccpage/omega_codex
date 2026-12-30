import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.DominantTerm

universe u

namespace PadicSections
namespace Y

open B Polynomial

variable {K' F : Type u} [Field K'] [Field F] [Algebra K' F]

theorem Res_ex_big (Q : HPlace K' F) : ∃ a : F, 1 < Q.1.valuation a := by
  by_contra h
  push Not at h
  apply Q.2.2
  exact eq_top_iff.2 fun z _ => (Q.1.valuation_le_one_iff z).1 (h z)

theorem Res_coef {s : F} (r : Algebra.adjoin K' ({s} : Set F)) :
    ∃ q : K'[X], (r : F) = aeval s q := by
  have h : (r : F) ∈ (aeval s : K'[X] →ₐ[K'] F).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact r.2
  obtain ⟨q, hq⟩ := (AlgHom.mem_range _).1 h
  exact ⟨q, hq.symm⟩

theorem Res_lead {s : F} {p : (Algebra.adjoin K' ({s} : Set F))[X]} (hp : p ≠ 0)
    {q : K'[X]} (hq : (p.leadingCoeff : F) = aeval s q) : q ≠ 0 := by
  rintro rfl
  rw [map_zero] at hq
  exact hp (leadingCoeff_eq_zero.1 (Subtype.ext hq))

theorem exists_const_valuation_sub_lt_one₅ [IsAlgClosed K'] (hF : IsFunField K' F) (Q : HPlace K' F) {f : F}
    (hf : Q.1.valuation f ≤ 1) : ∃ c : K', Q.1.valuation (f - algebraMap K' F c) < 1 := by
  by_contra H
  push Not at H
  have htr := PadicSections.K.PlaceChartPoint.transc Q H
  obtain ⟨a, ha⟩ := Res_ex_big Q
  obtain ⟨p, hp, he⟩ := isAlgebraic_adjoin_of_transcendental₉ hF htr a
  refine not_root_of_leading_term_dominant Q _ a p hp he ha (fun i => ?_) ?_
  · obtain ⟨q, hq⟩ := Res_coef (p.coeff i)
    rw [hq]
    exact PadicSections.K.PlaceChartPoint.aeval_le Q hf q
  · obtain ⟨q, hq⟩ := Res_coef p.leadingCoeff
    have hq0 := Res_lead hp hq
    have h1 : 1 ≤ Q.1.valuation (aeval f q) := by
      by_contra h
      push Not at h
      obtain ⟨c, hc⟩ := PadicSections.K.PlaceChartPoint.split Q hq0 h
      exact absurd hc (not_lt.2 (H c))
    rw [hq]
    calc 1 < Q.1.valuation a := ha
      _ = 1 * Q.1.valuation a := (one_mul _).symm
      _ ≤ Q.1.valuation (aeval f q) * Q.1.valuation a := mul_le_mul_left h1 _

end Y
end PadicSections
