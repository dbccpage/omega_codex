import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.Pushforward

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]

theorem placePush_algEquiv_mul (g h : E ≃ₐ[k] E) (W : B.HPlace k E) :
    B.HPlace.push (kaA (g * h)) W = B.HPlace.push (kaA g) (B.HPlace.push (kaA h) W) := by
  apply Subtype.ext
  ext x
  simp only [B.HPlace.push, kaA, ValuationSubring.mem_comap]
  change (g * h).symm x ∈ W.1 ↔ h.symm (g.symm x) ∈ W.1
  rfl

theorem divisor_push_aut_mul (g h : E ≃ₐ[k] E) (X : B.HDiv k E) :
    B.HDiv.push (kaA (g * h)) X = B.HDiv.push (kaA g) (B.HDiv.push (kaA h) X) := by
  simp only [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  congr 1

theorem placePush_refl (V : B.HPlace k F) :
    B.HPlace.push (kaA (AlgEquiv.refl : F ≃ₐ[k] F)) V = V := by
  apply Subtype.ext
  ext x
  simp only [B.HPlace.push, kaA, ValuationSubring.mem_comap]
  rfl

theorem divisor_push_aut_refl (D : B.HDiv k F) :
    B.HDiv.push (kaA (AlgEquiv.refl : F ≃ₐ[k] F)) D = D := by
  simp only [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  have : B.HPlace.push (kaA (AlgEquiv.refl : F ≃ₐ[k] F)) = id := funext placePush_refl
  rw [this, Finsupp.mapDomain_id]

theorem comap_push_place_of_fixes_range (a : F →ₐ[k] E) (g : E ≃ₐ[k] E) (hg : ∀ x, g (a x) = a x)
    (W : B.HPlace k E) :
    (B.HPlace.push (kaA g) W).1.comap a.toRingHom = W.1.comap a.toRingHom := by
  ext x
  simp only [B.HPlace.push, kaA, ValuationSubring.mem_comap]
  change g.symm (a x) ∈ W.1 ↔ a x ∈ W.1
  rw [show g.symm (a x) = a x by rw [AlgEquiv.symm_apply_eq, hg]]

theorem pushforward_coeff_eq_card_mul (a : F →ₐ[k] E) (X : B.HDiv k E) (Z : B.HDiv k F) (hZ : ZarhinThetaJacobians.IsDivisorPushforward a X Z)
    (V : B.HPlace k F) (S : Finset (B.HPlace k E))
    (hS : ∀ W, W ∈ S ↔ W.1.comap a.toRingHom = V.1) (c : ℤ) (hc : ∀ W ∈ S, X W = c) :
    Z V = S.card * c := by
  rw [hZ V]
  unfold Finsupp.sum
  rw [← Finset.sum_filter]
  have : ∑ W ∈ X.support.filter (fun W => W.1.comap a.toRingHom = V.1), X W = ∑ W ∈ S, X W := by
    apply Finset.sum_subset
    · intro W hW
      rw [Finset.mem_filter] at hW
      exact (hS W).2 hW.2
    · intro W hWS hWn
      rw [Finset.mem_filter, not_and] at hWn
      by_contra h0
      exact hWn (Finsupp.mem_support_iff.2 h0) ((hS W).1 hWS)
  rw [this, Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]

end

end PadicSections.G.Mv
