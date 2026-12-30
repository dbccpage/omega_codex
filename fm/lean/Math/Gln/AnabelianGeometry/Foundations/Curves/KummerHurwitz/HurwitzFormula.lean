import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.CharacteristicZero
import Gln.AnabelianGeometry.Foundations.Curves.KummerReduction.Defs
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.HurwitzGenus

namespace PadicSections
namespace G

open B

theorem hurwitz_kummer_prime_cover : KummerCoverHurwitz := by
  intro k F E _ _ _ _ _ _ _ l y f D hk hl hlk hy hD hadj hrk hF hE g s hg hs
  have hf := pow_ne_of_finrank_eq_prime hl hlk hy hadj hrk
  obtain ⟨⟨g0, hg0⟩, -, -, -, -, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨⟨gE, hgE⟩, -, -, -, -, -, -⟩ := PadicSections.V.CBaseT_base k E hE
  have hgg : g = (g0 : ℤ) := PadicSections.H.isGenus_unique₁₂ hg hg0
  subst hgg
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hpp | hp0
  · have key := kummer_hurwitz_formula_charP hF hE hl hlk hf hy hadj hD p hpp s hs g0 gE hg0 hgE
    exact ⟨gE, hgE, by linarith⟩
  · subst hp0
    have : CharZero k := (CharP.charP_zero_iff_charZero k).1 hp
    have key := kummer_hurwitz_formula_charZero hF hE hl hlk hf hy hadj hD s hs g0 gE hg0 hgE
    exact ⟨gE, hgE, by linarith⟩

end G
end PadicSections
