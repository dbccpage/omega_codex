import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PRank.PicardPTorsionDlog
import Gln.AnabelianGeometry.Foundations.Curves.PRank.CartierFixedFormCount

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem nonempty_equiv_of_bijective_rel {α β : Type} (A : Set α) (B : Set β) (R : α → β → Prop)
    (htot : ∀ a ∈ A, ∃ b ∈ B, R a b) (hfun : ∀ a b b', R a b → R a b' → b = b')
    (hinj : ∀ a a' b, R a b → R a' b → a = a') (hsurj : ∀ b ∈ B, ∃ a ∈ A, R a b) :
    Nonempty (A ≃ B) := by
  choose g hgB hgR using htot
  let G : A → B := fun a => ⟨g a.1 a.2, hgB a.1 a.2⟩
  have hG : Function.Bijective G := by
    refine ⟨fun a a' h => Subtype.ext (hinj a.1 a'.1 _ (hgR a.1 a.2) ?_), fun b => ?_⟩
    · have := congrArg Subtype.val h
      simp only [G] at this
      rw [this]; exact hgR a'.1 a'.2
    · obtain ⟨a, ha, hab⟩ := hsurj b.1 b.2
      exact ⟨⟨a, ha⟩, Subtype.ext (hfun a _ _ (hgR a ha) hab)⟩
  exact ⟨Equiv.ofBijective G hG⟩

theorem bPicFix : PicTorsionCardEqCartierFixed := by
  intro p k F _ _ _ _ _ hp hF C hC
  have hfd := finiteDimensional_holo k F hF
  have hst := cartier_mem_holo₂ p k F hp hF C hC
  obtain ⟨hfin, -, -⟩ := card_cartierFixed_le_and_eq_iff_injOn p k F hp C hC (holo k F) hfd hst
  obtain ⟨T⟩ := nonempty_equiv_of_bijective_rel (picTors k F p) (cFix k F C (holo k F)) (picardDlogTorsionRel p k F)
    (exists_cartierFixed_dlogTorsionRel p k F hp hF C hC) (picard_dlogTorsionRel_right_unique p k F hF) (picard_dlogTorsionRel_left_unique p k F hp hF C hC)
    (exists_picTors_dlogTorsionRel p k F hp hF C hC)
  have hfin' : Finite (cFix k F C (holo k F)) := hfin.to_subtype
  exact ⟨Set.finite_coe_iff.mp (Finite.of_equiv _ T.symm), hfin, Nat.card_congr T⟩

end G
end PadicSections
