import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FiniteFibres.TrivialValuationRing
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.RationalFunctionFieldClosure
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.ComparisonOfDefinitions

noncomputable section

namespace PadicSections
namespace G

theorem eq_one_of_inertAt_top₃ {C : Type} [Field C] (g : HE.GK C)
    (h : HE.InertAt g (⊤ : ValuationSubring (HE.Cl C))) : g = 1 := by
  ext a
  have h1 := h.2 a (ValuationSubring.mem_top _)
  by_contra hne'
  have hz : g a - a ≠ 0 := sub_ne_zero.2 hne'
  have hle := (⊤ : ValuationSubring (HE.Cl C)).valuation_le_one
    (⟨(g a - a)⁻¹, ValuationSubring.mem_top _⟩ : (⊤ : ValuationSubring (HE.Cl C)))
  simp only [map_inv₀] at hle
  have hpos : (0 : _) < (⊤ : ValuationSubring (HE.Cl C)).valuation (g a - a) :=
    (Valuation.pos_iff _).2 hz
  exact absurd h1 (not_lt.2 ((inv_le_one₀ hpos).1 hle))

theorem proL_image_continuous_hom {K' : Type} [Field K'] {p : ℕ} [Fact p.Prime] (th : HE.GK K' →* HE.GK (RatFunc (ZMod p)))
    (hc : Continuous th) (l : ℕ) (ta : HE.GK K') (h : HE.IsProLElement l ta) : HE.IsProLElement l (th ta) := by
  intro N hN
  obtain ⟨a, ha⟩ := h (N.comap th) (hN.preimage hc)
  exact ⟨a, by simpa using ha⟩

theorem existsHitOverOtherPoint_holds : ExistsHitOverOtherPoint := by
  intro h1a p l _ hl hpl F K' _ _ _ _ _ hK th a hin w
  let v0 : ValuationSubring (RatFunc (ZMod p)) :=
    w.comap (algebraMap (RatFunc (ZMod p)) (HE.kz (F := ZMod p) p))
  obtain ⟨v, hv, hv0⟩ := (hin.hits.sdiff (Set.finite_singleton v0)).nonempty
  obtain ⟨s, W, hs, hWv, ta, hta, hyp495, hne, hthW⟩ := hv
  obtain ⟨W', hhit, hthW'⟩ := h1a p l hl hpl F K' hK th a hin l s ta hl hpl.symm hs hyp495 hta hne
  have hW : W ≠ ⊤ := by
    rintro rfl; exact hne (eq_one_of_inertAt_top₃ _ hthW)
  have hW' : W' ≠ ⊤ := by
    rintro rfl; exact hne (eq_one_of_inertAt_top₃ _ hthW')
  have hpro : IsProPrimeElement l (th ta) := (proL_iff_isProPrimeElement l (th ta)).1 (proL_image_continuous_hom th hin.cont l ta hyp495)
  have hfix : ∀ V, HE.InertAt (th ta) V → FixesValuationSubring (th ta) V := fun V hV => (fixesValuationSubring_closure_iff _ _).2 hV.1
  have hWW : W = W' := ratFuncProRFixesAtMostOnePlace_holds p l hl hpl.symm (th ta) hne hpro W W' hW hW' (hfix W hthW) (hfix W' hthW')
  refine ⟨l, s, W', hl, hpl.symm, hhit, ?_⟩
  intro hc
  apply hv0
  show v = v0
  rw [← hWv, hWW]
  show HE.below W' = w.comap (algebraMap (RatFunc (ZMod p)) (HE.kz (F := ZMod p) p))
  rw [← hc]
  ext x
  rfl

end G
end PadicSections
