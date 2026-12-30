import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.PullbackPointwise

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem good_pair_pullback_avoiding_of
    (hW7 : ∀ p l n : ℕ, GoodPairDeleteCommonPart p l n) (hW8 : ∀ p : ℕ, DivisorMovingLemma p)
    (hGen : ∀ (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F →
      ∃ g : ℤ, IsGenus k F g)
    (hDeg : ∀ (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F →
      ∀ Y ∈ Prin k F, Y.deg = 0) : GoodPairPullbackAvoiding := by
  intro p l n k F k' F' _ _ _ _ _ _ _ _ _ _ hp hp2 hl hl0 hn hpn hF hF' β mp hT Ga Gb A B X₁ a b
    ha hb hA hB hA0 hB0 hA1 hB1 h Ph D' Za' Zb' hD' hGa' hZ' hZb' hoff hg hC
  classical
  have hSet : IsOddCharFunctionField p k F := ⟨inferInstance, inferInstance, hp, hp2, hF⟩
  obtain ⟨D, hDm, hmpD⟩ := hT.1 _ D' hGa'
  have hE : (divisorEquivOfPlaceEquiv β).symm (divisorEquivOfPlaceEquiv β (DivisorSubInf A B) + Za' - (divisorEquivOfPlaceEquiv β (DivisorSubInf B A) + Zb')) =
      DivisorSubInf A B + (divisorEquivOfPlaceEquiv β).symm Za' - (DivisorSubInf B A + (divisorEquivOfPlaceEquiv β).symm Zb') := by
    simp [map_add, map_sub]
  obtain ⟨g, hgen⟩ := hGen p k F hSet
  obtain ⟨DZ, hDD, hDZoff⟩ := hW8 p k F hSet g hgen D (Ph ∪ A.support ∪ B.support)
  have hdD : D.deg = 0 := ((mem_divisorRootPairs_iff n _ _).1 hDm).1
  have hdDD : (D - DZ).deg = 0 := hDeg p k F hSet _ hDD
  have h0 : ((0 : HDiv k F), D - DZ) ∈ WGa k F n := by
    refine (mem_divisorRootPairs_iff n _ _).2 ⟨hdDD, ?_⟩
    simpa using (Prin k F).zsmul_mem hDD (n : ℤ)
  have hsub := (WGa k F n).sub_mem hDm h0
  set Za := (divisorEquivOfPlaceEquiv β).symm Za'
  set Zb := (divisorEquivOfPlaceEquiv β).symm Zb'
  have hval : ((divisorEquivOfPlaceEquiv β).symm (divisorEquivOfPlaceEquiv β (DivisorSubInf A B) + Za' - (divisorEquivOfPlaceEquiv β (DivisorSubInf B A) + Zb')), D) -
      ((0 : HDiv k F), D - DZ) = (DivisorSubInf A B + Za - (DivisorSubInf B A + Zb), DZ) := by
    rw [hE]; ext1 <;> simp
  have hDZm : (DivisorSubInf A B + Za - (DivisorSubInf B A + Zb), DZ) ∈ WGa k F n := hval ▸ hsub
  have hmp : mp ⟨_, hDZm⟩ = QuotientAddGroup.mk D' := by
    have e1 : (⟨_, hDZm⟩ : WGa k F n) = ⟨_, hDm⟩ - ⟨_, h0⟩ := Subtype.ext hval.symm
    rw [e1, map_sub, hmpD, hT.2.2.1 _ h0 hDD, sub_zero]
  have hvalZ : (DivisorSubInf A B + Za - (DivisorSubInf B A + Zb), DZ) - (A - Ga - (B - Gb), (0 : HDiv k F)) =
      (Ga + Za - Gb - Zb, DZ) := by
    have := divisorSubInf_sub_divisorSubInf A B
    ext1
    · simp only [Prod.fst_sub]
      rw [show DivisorSubInf A B + Za - (DivisorSubInf B A + Zb) = (DivisorSubInf A B - DivisorSubInf B A) + Za - Zb by
        abel, this]
      abel
    · simp
  have hZm : (Ga + Za - Gb - Zb, DZ) ∈ WGa k F n := hvalZ ▸ (WGa k F n).sub_mem hDZm h
  have hmpZ : mp ⟨_, hZm⟩ = mp X₁ := by
    have e1 : (⟨_, hZm⟩ : WGa k F n) = ⟨_, hDZm⟩ - ⟨_, h⟩ := Subtype.ext hvalZ.symm
    rw [e1, map_sub, hmp, hD', map_add, add_sub_cancel_right]
  have hoffF : ∀ V, (Za V ≠ 0 ∨ Zb V ≠ 0) → A V = 0 ∧ B V = 0 ∧ V ∉ Ph := by
    intro V hV
    have := hoff (β V) (by simpa [Za, Zb, divisorEquivOfPlaceEquiv_symm_apply] using hV)
    simpa [divisorEquivOfPlaceEquiv_apply] using this
  have hZ : IsReducedPair Za Zb := isReducedPair_symm_divisorEquivOfPlaceEquiv β hZ'
  have hZb : Zb ≠ 0 := by
    intro h0'; apply hZb'; have := congrArg (divisorEquivOfPlaceEquiv β) h0'; simpa [Zb] using this
  apply hC Za Zb DZ hZm hZ hZb ?_ hmpZ
  ·
    have hoff2 : ∀ V, (Za V ≠ 0 ∨ Zb V ≠ 0) → A V = 0 ∧ B V = 0 :=
      fun V hV => ⟨(hoffF V hV).1, (hoffF V hV).2.1⟩
    rw [add_eq_divisorSubInf_add_inf_left A B Za, add_eq_divisorSubInf_add_inf_right A B Zb,
      hW7 p l n k F hSet _ _ _ _ (inf_apply_eq_zero_or_one hA0 hB0 hA1 hB1 hoff2)]
    have hrp := isReducedPair_divisorSubInf_add hA0 hB0 hA1 hB1 hZ hoff2
    have hsub' : (DivisorSubInf A B + Za - (DivisorSubInf B A + Zb), DZ) ∈ WGa k F n := hDZm
    rw [hT.2.2.2 _ _ _ hsub' D' hrp hmp]
    simpa [map_add, Za, Zb] using hg
  · intro V hV
    rcases hV with hV | hV | hV
    · exact hoffF V (Or.inl hV)
    · exact hoffF V (Or.inr hV)
    · by_contra hc
      apply hV
      apply hDZoff
      simp only [Finset.mem_union, Finsupp.mem_support_iff]
      by_contra hc'
      push Not at hc'
      exact hc ⟨hc'.1.2, hc'.2, hc'.1.1⟩

end G
end PadicSections

end
