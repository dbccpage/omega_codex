import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.TorsionCountAnyConstants
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Divisible

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem reducedPair_transport {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
    [Algebra k' F'] (β : HPlace k F ≃ HPlace k' F') {A B : HDiv k F} (h : IsReducedPair A B) :
    IsReducedPair (divisorEquivOfPlaceEquiv β A) (divisorEquivOfPlaceEquiv β B) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun V => ?_, fun V => ?_, fun V => ?_, ?_⟩
  · simpa [divisorEquivOfPlaceEquiv, Finsupp.domCongr_apply] using h1 (β.symm V)
  · simpa [divisorEquivOfPlaceEquiv, Finsupp.domCongr_apply] using h2 (β.symm V)
  · simpa [divisorEquivOfPlaceEquiv, Finsupp.domCongr_apply] using h3 (β.symm V)
  · intro h0
    apply h4
    have := congrArg (divisorEquivOfPlaceEquiv β).symm h0
    simpa using this

theorem goodTriple_match_of_split (hSd : GoodIffTorsionCount) (hTw : PartnerTorsionCountsEqual) (hPt : KummerStepPartner)
    (hGn : GenusFromTorsionCount) : GoodTriplesMatch := by
  intro p l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ _ _ al z z' be hp hp2 hS hKF hAE H hH β hβ a u hpa hu
    hSP A B D D' f f' hW hf hR hf'
  have hl : l.Prime := hS.1
  have hl1 : (l : ka₁) ≠ 0 := hS.2.1
  have hl2 : (l : ka₂) ≠ 0 := hS.2.2.1
  have hK1 : IsFunField ka₁ K₁ := hS.2.2.2.2.1
  have hK2 : IsFunField ka₂ K₂ := hS.2.2.2.2.2.1
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; simp at hpa; exact absurd hpa (by have := hp.two_le; omega)
    · exact h0
  obtain ⟨y, hy⟩ := ksDiv l ka₂ K₂ hl hl2 (f : M ka₂ K₂ l) a
  obtain ⟨y', hy'⟩ := ksDiv l ka₁ K₁ hl hl1 (f' : M ka₁ K₁ l) a
  have hP0 := hPt p l ka₁ ka₂ K₁ K₂ al z z' be hp hp2 hS hKF hAE H hH a u hu f f' hR y y' hy hy' 0
    (Nat.zero_le _)
  have hP1 := hPt p l ka₁ ka₂ K₁ K₂ al z z' be hp hp2 hS hKF hAE H hH a u hu f f' hR y y' hy hy' 1 ha
  simp only [pow_zero, pow_one] at hP0 hP1
  obtain ⟨tpE, tlE⟩ := hTw p l ka₁ ka₂ K₁ K₂ al z z' be hp hp2 hS hKF hAE H hH y
  obtain ⟨tpE₁, tlE₁⟩ := hTw p l ka₁ ka₂ K₁ K₂ al z z' be hp hp2 hS hKF hAE H hH (y ^ l)
  rw [hP0] at tpE tlE
  rw [hP1] at tpE₁ tlE₁
  obtain ⟨gE, hgE⟩ := hGn p l ka₂ K₂ hp hl hl2 hK2 H hH y
  obtain ⟨gE₁, hgE₁⟩ := hGn p l ka₂ K₂ hp hl hl2 hK2 H hH (y ^ l)
  have s2 := hSd p l ka₂ K₂ hp hp2 hl hl2 hK2 H hH a hpa A B D f hW hf y hy gE gE₁ hgE hgE₁
  have s1 := hSd p l ka₁ K₁ hp hp2 hl hl1 hK1 (partner al H) (isOpenSub_partner al hH) a hpa
    (divisorEquivOfPlaceEquiv β A) (divisorEquivOfPlaceEquiv β B) D' f' (reducedPair_transport β hW) hf' y' hy' gE gE₁ (tlE ▸ hgE) (tlE₁ ▸ hgE₁)
  rw [s2, s1, tpE, tpE₁]

theorem goodTriple_match_of_split_anyConstants (hSd : GoodIffTorsionCountAnyConstants) (hTw : PartnerTorsionCountsEqual) (hPt : KummerStepPartner)
    (hGn : GenusFromTorsionCount) : GoodTriplesMatchAnyConstants := by
  intro p l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ _ _ al z z' be hp hp2 hS hKF hAE H hH k k' _ _ _ _ hk hk'
    β hβ a u hpa hu hSP A B D D' f f' hW hf hR hf'
  have hl : l.Prime := hS.1
  have hl1 : (l : ka₁) ≠ 0 := hS.2.1
  have hl2 : (l : ka₂) ≠ 0 := hS.2.2.1
  have hK1 : IsFunField ka₁ K₁ := hS.2.2.2.2.1
  have hK2 : IsFunField ka₂ K₂ := hS.2.2.2.2.2.1
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; simp at hpa; exact absurd hpa (by have := hp.two_le; omega)
    · exact h0
  obtain ⟨y, hy⟩ := ksDiv l ka₂ K₂ hl hl2 (f : M ka₂ K₂ l) a
  obtain ⟨y', hy'⟩ := ksDiv l ka₁ K₁ hl hl1 (f' : M ka₁ K₁ l) a
  have hP0 := hPt p l ka₁ ka₂ K₁ K₂ al z z' be hp hp2 hS hKF hAE H hH a u hu f f' hR y y' hy hy' 0
    (Nat.zero_le _)
  have hP1 := hPt p l ka₁ ka₂ K₁ K₂ al z z' be hp hp2 hS hKF hAE H hH a u hu f f' hR y y' hy hy' 1 ha
  simp only [pow_zero, pow_one] at hP0 hP1
  obtain ⟨tpE, tlE⟩ := hTw p l ka₁ ka₂ K₁ K₂ al z z' be hp hp2 hS hKF hAE H hH y
  obtain ⟨tpE₁, tlE₁⟩ := hTw p l ka₁ ka₂ K₁ K₂ al z z' be hp hp2 hS hKF hAE H hH (y ^ l)
  rw [hP0] at tpE tlE
  rw [hP1] at tpE₁ tlE₁
  obtain ⟨gE, hgE⟩ := hGn p l ka₂ K₂ hp hl hl2 hK2 H hH y
  obtain ⟨gE₁, hgE₁⟩ := hGn p l ka₂ K₂ hp hl hl2 hK2 H hH (y ^ l)
  have s2 := hSd p l ka₂ K₂ hp hp2 hl hl2 hK2 H hH k hk a hpa A B D f hW hf y hy gE gE₁ hgE hgE₁
  have s1 := hSd p l ka₁ K₁ hp hp2 hl hl1 hK1 (partner al H) (isOpenSub_partner al hH) k' hk' a hpa
    (divisorEquivOfPlaceEquiv β A) (divisorEquivOfPlaceEquiv β B) D' f' (reducedPair_transport β hW) hf' y' hy' gE gE₁ (tlE ▸ hgE) (tlE₁ ▸ hgE₁)
  rw [s2, s1, tpE, tpE₁]

end G
end PadicSections

end
