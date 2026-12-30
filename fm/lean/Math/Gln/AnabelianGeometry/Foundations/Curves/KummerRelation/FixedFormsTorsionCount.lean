import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.SingleFieldStatements
import Gln.AnabelianGeometry.Foundations.Curves.PRankTower.CartierPullback
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Main

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem torsionCount_of_fixed_forms (hPF : PicTorsionCardEqCartierFixed) (hFD : CartierFixedCardIffInjective) (hS : CartierNewFormsSplitting) : CartierInjectiveIffTorsionCount := by
  intro p l k E₁ E _ _ _ _ _ _ _ _ _ hp hl hlp hE₁ hE c CE hCE gE gE₁ hgE hgE₁
  obtain ⟨CF, hCF⟩ := (PadicSections.Z.cartier_properties p).1 k E₁ hp hE₁
  have hpu := pullComm p k E₁ E hp hE₁ hE CF CE hCF hCE
  obtain ⟨st, fd, dm, sp⟩ := hS p l k E₁ E hp hl hlp hE₁ hE c CF CE hCF hCE hpu gE₁ gE hgE₁ hgE
  obtain ⟨-, fF, eF⟩ := hPF p k E₁ hp hE₁ CF hCF
  obtain ⟨-, -, eE⟩ := hPF p k E hp hE CE hCE
  have pos : 0 < Nat.card (cFix k E₁ CF (holo k E₁)) := by
    have : Finite (cFix k E₁ CF (holo k E₁)) := fF.to_subtype
    have : Nonempty (cFix k E₁ CF (holo k E₁)) := ⟨⟨0, (holo k E₁).zero_mem, map_zero CF⟩⟩
    exact Nat.card_pos
  have edim : Module.finrank k c.newHolo = gE - gE₁ := by omega
  rw [← hFD p k E hp hE CE hCE c.newHolo inf_le_left fd st, eE, eF, sp, edim]
  constructor
  · intro h; rw [h]
  · intro h; exact Nat.eq_of_mul_eq_mul_left pos h

end G
end PadicSections

end
