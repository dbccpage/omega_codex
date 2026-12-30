import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ProjectiveLinePoints.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.AtAlgebraicClosure
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.IsFunctionField

noncomputable section

namespace PadicSections
namespace G

private theorem valuationSubring_ne_top_of_inertAt {C : Type} [Field C] (g : HE.GK C) (hg : g ≠ 1)
    (W : ValuationSubring (HE.Cl C)) (hI : HE.InertAt g W) : W ≠ ⊤ := by
  rintro rfl
  apply hg
  ext a
  by_contra hne
  have hne' : g a ≠ a := hne
  have h1 : (⊤ : ValuationSubring (HE.Cl C)).valuation (g a - a) = 1 := by
    have hx : g a - a ≠ 0 := sub_ne_zero.mpr hne'
    rw [← ValuationSubring.valuation_unit (⊤ : ValuationSubring (HE.Cl C))
      (Units.mk0 (⟨g a - a, trivial⟩ : (⊤ : ValuationSubring (HE.Cl C))) ?_)]
    · rfl
    · intro h; apply hx; exact congrArg Subtype.val h
  have h2 := hI.2 a trivial
  rw [h1] at h2
  exact lt_irrefl _ h2

theorem two_hits_over_distinct_points : TwoHitsOverDistinctPoints := by
  intro h1a p l _ hl hpl F K' _ _ _ _ _ hK th a hin
  have hp : p.Prime := Fact.out
  obtain ⟨v0, hv0, v1, hv1, hne⟩ := hin.hits.nontrivial
  obtain ⟨s0, W0, hs0, hb0, ta0, hI0, hP0, hn0, hJ0⟩ := hv0
  obtain ⟨s1, W1, hs1, hb1, ta1, hI1, hP1, hn1, hJ1⟩ := hv1
  have hN2 := EoN_fixesAtMostOnePlace p (ZMod p) (RatFunc (ZMod p)) hp inferInstance inferInstance
    (ratFunc_isFunctionField p) l hl (Ne.symm hpl)
  have hPL : ∀ ta : HE.GK K', HE.IsProLElement l ta → HE.IsProLElement l (th ta) := by
    intro ta hta N hN
    obtain ⟨k, hk⟩ := hta (N.comap th) (hN.preimage hin.cont)
    exact ⟨k, by rw [← map_pow]; exact hk⟩
  have hsame : ∀ (s : ValuationSubring (HE.Cl K')) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p))))
      (ta : HE.GK K'), s ≠ ⊤ → HE.InertAt ta s → HE.IsProLElement l ta → th ta ≠ 1 → HE.InertAt (th ta) W →
      IsInertialPair p th l s W := by
    intro s W ta hs hI hP hn hJ
    obtain ⟨W', hH, hJ'⟩ := h1a p l hl hpl F K' hK th a hin l s ta hl (Ne.symm hpl) hs hP hI hn
    have : W' = W := hN2 (th ta) hn (hPL ta hP) W' W (valuationSubring_ne_top_of_inertAt _ hn W' hJ') (valuationSubring_ne_top_of_inertAt _ hn W hJ)
      hJ'.1 hJ.1
    exact this ▸ hH
  refine ⟨s0, W0, s1, W1, hsame s0 W0 ta0 hs0 hI0 hP0 hn0 hJ0, hsame s1 W1 ta1 hs1 hI1 hP1 hn1 hJ1, ?_⟩
  intro e
  apply hne
  rw [← hb0, ← hb1]
  have hb : ∀ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))), HE.below W =
      (W.comap (HE.kz (F := ZMod p) p).val.toRingHom).comap
        (algebraMap (RatFunc (ZMod p)) (HE.kz (F := ZMod p) p)) := by
    intro W
    rw [ValuationSubring.comap_comap]
    rfl
  rw [hb W0, hb W1, e]

end G
end PadicSections
