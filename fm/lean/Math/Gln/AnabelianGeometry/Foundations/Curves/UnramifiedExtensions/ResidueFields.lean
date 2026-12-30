import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.ConstantResidue

namespace PadicSections
namespace G

open B Polynomial

theorem isAlgebraic_adjoin_of_trdeg_le_one₂ {K' F : Type} [Field K'] [Field F] [Algebra K' F]
    (h2 : Algebra.trdeg K' F ≤ 1) {s : F} (hs : Transcendental K' s) (a : F) :
    IsAlgebraic (Algebra.adjoin K' ({s} : Set F)) a := by
  have hi : AlgebraicIndependent K' (fun _ : PUnit.{1} => s) :=
    algebraicIndependent_unique_type_iff.2 hs
  have hb : IsTranscendenceBasis K' (fun _ : PUnit.{1} => s) :=
    hi.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [Cardinal.mk_punit]; exact h2)
  have h3 := hb.isAlgebraic
  rw [Set.range_const] at h3
  exact h3.isAlgebraic a

theorem exists_const_valuation_sub_lt_one₃ {K' F : Type} [Field K'] [Field F] [Algebra K' F] [IsAlgClosed K']
    (h2 : Algebra.trdeg K' F ≤ 1) (Q : HPlace K' F) {f : F}
    (hf : Q.1.valuation f ≤ 1) : ∃ c : K', Q.1.valuation (f - algebraMap K' F c) < 1 := by
  by_contra H
  push Not at H
  have htr := PadicSections.K.PlaceChartPoint.transc Q H
  obtain ⟨a, ha⟩ := PadicSections.Y.Res_ex_big Q
  obtain ⟨p, hp, he⟩ := isAlgebraic_adjoin_of_trdeg_le_one₂ h2 htr a
  refine PadicSections.Y.not_root_of_leading_term_dominant Q _ a p hp he ha (fun i => ?_) ?_
  · obtain ⟨q, hq⟩ := PadicSections.Y.Res_coef (p.coeff i)
    rw [hq]
    exact PadicSections.K.PlaceChartPoint.aeval_le Q hf q
  · obtain ⟨q, hq⟩ := PadicSections.Y.Res_coef p.leadingCoeff
    have hq0 := PadicSections.Y.Res_lead hp hq
    have h1 : 1 ≤ Q.1.valuation (aeval f q) := by
      by_contra h
      push Not at h
      obtain ⟨c, hc⟩ := PadicSections.K.PlaceChartPoint.split Q hq0 h
      exact absurd hc (not_lt.2 (H c))
    rw [hq]
    calc 1 < Q.1.valuation a := ha
      _ = 1 * Q.1.valuation a := (one_mul _).symm
      _ ≤ Q.1.valuation (aeval f q) * Q.1.valuation a := mul_le_mul_left h1 _

theorem trdeg_le_one_of_isFunField {k L : Type} [Field k] [Field L] [Algebra k L] (hF : IsFunField k L) :
    Algebra.trdeg k L ≤ 1 := by
  obtain ⟨x, -, halg⟩ := hF.2.1
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin k ({x} : Set L)) L :=
    (IntermediateField.isAlgebraic_adjoin_iff_top).1 halg
  have := Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({x} : Set L)
  rwa [Cardinal.mk_singleton] at this

theorem trdeg_le_one_of_isAlgebraic {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M]
    [Algebra L M] [IsScalarTower k L M] (hF : IsFunField k L) [Algebra.IsAlgebraic L M] :
    Algebra.trdeg k M ≤ 1 := by
  have h := trdeg_add_eq k L (A := M)
  rw [trdeg_eq_zero (R := L) (A := M), add_zero] at h
  rw [← h]
  exact trdeg_le_one_of_isFunField hF

end G
end PadicSections
