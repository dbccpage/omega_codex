import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.PicardMap

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

section
variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']

theorem divisorEquivOfPlaceEquiv_symm (β : HPlace k F ≃ HPlace k' F') : divisorEquivOfPlaceEquiv β.symm = (divisorEquivOfPlaceEquiv β).symm := by
  unfold divisorEquivOfPlaceEquiv
  rw [Finsupp.domCongr_symm]

theorem isReducedPair_divisorEquivOfPlaceEquiv (e : HPlace k F ≃ HPlace k' F') {A B : HDiv k F} (h : IsReducedPair A B) :
    IsReducedPair (divisorEquivOfPlaceEquiv e A) (divisorEquivOfPlaceEquiv e B) := by
  obtain ⟨hA, hB, h1, h0⟩ := h
  have ap : ∀ (X : HDiv k F) (V : HPlace k' F'), divisorEquivOfPlaceEquiv e X V = X (e.symm V) := fun X V => by
    simp [divisorEquivOfPlaceEquiv, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finsupp.le_def] at hA ⊢
    intro V; rw [ap]; exact hA _
  · rw [Finsupp.le_def] at hB ⊢
    intro V; rw [ap]; exact hB _
  · intro V; rw [← map_add, ap]; exact h1 _
  · intro h; exact h0 ((divisorEquivOfPlaceEquiv e).injective (h.trans (map_zero _).symm))

theorem isKummerRelation_flip {n : ℕ} {β : HPlace k F ≃ HPlace k' F'} {S : F → F' → Prop}
    (hS : IsKummerRelation n β S) : IsKummerRelation n β.symm (fun f' f => S f f') where
  ne f' f h := (hS.ne f f' h).symm
  tot := hS.tot'
  tot' := hS.tot
  mul _ _ _ _ h1 h2 := hS.mul _ _ _ _ h1 h2
  inv _ _ h := hS.inv _ _ h
  powL _ _ c hc h := hS.powR _ _ c hc h
  powR _ _ c hc h := hS.powL _ _ c hc h
  pow _ _ h := (hS.pow _ _ h).symm
  div f' f D' D h hD' hD := by
    obtain ⟨N, hN⟩ := hS.div f f' D D' h hD hD'
    refine ⟨-(divisorEquivOfPlaceEquiv β).symm N, ?_⟩
    rw [divisorEquivOfPlaceEquiv_symm]
    apply (divisorEquivOfPlaceEquiv β).injective
    rw [map_add, map_zsmul, map_neg, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hN, smul_neg,
      add_neg_cancel_right]
end

theorem tin_both_ways_of_relation : TInBothWaysOfRelation := by
  intro p l n k F k' F' _ _ _ _ _ _ _ _ hF hF' hn β S hS hdeg hG
  have hdeg' : ∀ X, (divisorEquivOfPlaceEquiv β.symm X).deg = X.deg := fun X => by
    rw [divisorEquivOfPlaceEquiv_symm]
    have := hdeg ((divisorEquivOfPlaceEquiv β).symm X)
    rw [AddEquiv.apply_symm_apply] at this
    exact this.symm
  have hG' : ∀ (A' B' : HDiv k' F') (D' : HDiv k' F') (D : HDiv k F) (f' : F') (f : F),
      IsReducedPair A' B' → IsDivOf k' F' f' (A' - B' + (n : ℤ) • D') → S f f' →
      IsDivOf k F f (divisorEquivOfPlaceEquiv β.symm A' - divisorEquivOfPlaceEquiv β.symm B' + (n : ℤ) • D) →
        (NoExactFormTriple p l n A' B' D' ↔ NoExactFormTriple p l n (divisorEquivOfPlaceEquiv β.symm A') (divisorEquivOfPlaceEquiv β.symm B') D) := by
    intro A' B' D' D f' f hRP hd' hs hd
    rw [divisorEquivOfPlaceEquiv_symm] at hd ⊢
    have hrp : IsReducedPair ((divisorEquivOfPlaceEquiv β).symm A') ((divisorEquivOfPlaceEquiv β).symm B') := by
      have := isReducedPair_divisorEquivOfPlaceEquiv β.symm hRP
      rwa [divisorEquivOfPlaceEquiv_symm] at this
    have h := hG _ _ D D' f f' hrp hd hs
      (by rwa [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply])
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at h
    exact h.symm
  exact ⟨AttachedPicHom hF hF' hn hS, AttachedPicHom hF' hF hn (isKummerRelation_flip hS),
    attachedPicHom_tin p l hF hF' hn hS hdeg hG, attachedPicHom_tin p l hF' hF hn (isKummerRelation_flip hS) hdeg' hG'⟩

end G
end PadicSections

end
