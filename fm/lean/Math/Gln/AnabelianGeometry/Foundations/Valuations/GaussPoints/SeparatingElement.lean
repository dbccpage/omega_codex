import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.PlaceValues
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.Main
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.Main

noncomputable section

namespace PadicSections
namespace G

open B

theorem self_mem_grdB {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (O : ValuationSubring k₁) (z : L) : z ∈ gaussIntegralClosure O z := by
  refine ⟨?_, ?_⟩
  · show IsIntegral (Algebra.adjoin k₁ {z}) z
    have e : z = algebraMap (Algebra.adjoin k₁ {z}) L ⟨z, Algebra.subset_adjoin rfl⟩ := rfl
    rw [e]; exact isIntegral_algebraMap
  · intro W hW
    have h := hW.2 Polynomial.X (fun i => by
      rw [Polynomial.coeff_X]; split_ifs
      · exact O.one_mem
      · exact O.zero_mem) ⟨1, by simp⟩
    rw [Polynomial.aeval_X] at h
    exact (W.valuation_le_one_iff z).1 h.le

theorem mem_of_hasValueAtPoint {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (O : ValuationSubring k₁) (u : ValuationSubring L) (hO : u.comap (algebraMap k₁ L) = O)
    (b : L) (c : O) (h : hasValueAtPoint u b (c : k₁)) : b ∈ u := by
  have hcu : algebraMap k₁ L (c : k₁) ∈ u := by
    have : (c : k₁) ∈ u.comap (algebraMap k₁ L) := by rw [hO]; exact c.2
    exact this
  have h1 : b - algebraMap k₁ L c ∈ u := (u.valuation_le_one_iff _).1 h.le
  have := add_mem h1 hcu; simpa using this

theorem separatingChoiceOnPoints_holds : SeparatingChoiceOnPoints := by
  intro k₁ F _ _ _ p O z₀ hz₀ Y hY hYc
  obtain ⟨z, hz, hσ, h3, h4⟩ := GrdNineD_holds k₁ F p O z₀ hz₀ Y hY hYc
  refine ⟨z, hz, hσ, ?_, h4⟩
  obtain ⟨ι, hι, Wv, Fb, hF, hA, res, hD, -⟩ := GrdDataEx_holds k₁ F p O z hz
  intro u hu u' hu' hs y hy
  have hD' := hD
  obtain ⟨-, -, hall, hri⟩ := hD'
  obtain ⟨huO, W, hW, huW⟩ := hu
  obtain ⟨huO', W', hW', huW'⟩ := hu'
  obtain ⟨i, rfl⟩ := hall W hW
  obtain ⟨j, rfl⟩ := hall W' hW'
  let P : GrdPt O Fb := ⟨i, reductionPlaceOfPoint O (Wv i) (res i) (hri i).1 (hri i).2.1 (hri i).2.2.1
    u huW huO⟩
  let Q : GrdPt O Fb := ⟨j, reductionPlaceOfPoint O (Wv j) (res j) (hri j).1 (hri j).2.1 (hri j).2.2.1
    u' huW' huO'⟩
  have hP : ∀ (b : F) (c : O), GrdAt O Wv Fb res P.1 P.2 b c ↔ hasValueAtPoint u b (c : k₁) := fun b c =>
    reduction_valuation_sub_lt_one_iff_hasValueAtPoint O (Wv i) (res i) (hri i).1 (hri i).2.1 (hri i).2.2.1 u huW huO b c
  have hQ : ∀ (b : F) (c : O), GrdAt O Wv Fb res Q.1 Q.2 b c ↔ hasValueAtPoint u' b (c : k₁) := fun b c =>
    reduction_valuation_sub_lt_one_iff_hasValueAtPoint O (Wv j) (res j) (hri j).1 (hri j).2.1 (hri j).2.2.1 u' huW' huO' b c
  have hS : GrdSame O z Wv Fb res P Q := by
    rcases hs with ⟨hzu, hzu', hb⟩ | ⟨hzu, hzu', hb⟩
    · left
      obtain ⟨c, hc, h1, h2⟩ := hb z (self_mem_grdB O z)
      refine ⟨⟨⟨c, hc⟩, (hP z ⟨c, hc⟩).2 h1⟩, ⟨⟨c, hc⟩, (hQ z ⟨c, hc⟩).2 h2⟩, fun b hbB => ?_⟩
      obtain ⟨c, hc, h1, h2⟩ := hb b hbB
      exact ⟨⟨c, hc⟩, (hP b ⟨c, hc⟩).2 h1, (hQ b ⟨c, hc⟩).2 h2⟩
    · right
      refine ⟨fun ⟨c, hc⟩ => hzu (mem_of_hasValueAtPoint O u huO z c ((hP z c).1 hc)),
        fun ⟨c, hc⟩ => hzu' (mem_of_hasValueAtPoint O u' huO' z c ((hQ z c).1 hc)), fun b hbB => ?_⟩
      obtain ⟨c, hc, h1, h2⟩ := hb b hbB
      exact ⟨⟨c, hc⟩, (hP b ⟨c, hc⟩).2 h1, (hQ b ⟨c, hc⟩).2 h2⟩
  rcases h3 ι Wv Fb res hD P Q hS y hy with ⟨c, h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨c, c.2, (hP y c).1 h1, (hQ y c).1 h2⟩
  · exact Or.inr ⟨(hP _ 0).1 h1, (hQ _ 0).1 h2⟩

end G
end PadicSections
