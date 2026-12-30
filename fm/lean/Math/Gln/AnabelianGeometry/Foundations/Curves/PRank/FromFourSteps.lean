import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PRank.Cartier

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem bOut_of (hPF : PicTorsionCardEqCartierFixed) (hFD : CartierFixedCardIffInjective) (hS : CartierNewFormsSplitting) (hO : CartierInjectiveCriterionCharTwo) :
    PartnerCoversCharTwo := by
  intro l k F E k' F' E' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl hl2 hF hE hF' hE' c c'
    CF CE CF' CE' hCF hCE hCF' hCE' hpu hpu' gF gE hgF hgE hgF' hgE' hTF hTE t BB Df t' BB' Df'
    ht hD ht' hD'
  have p2 : (2 : ℕ).Prime := Nat.prime_two
  obtain ⟨-, fF, eF⟩ := hPF 2 k F p2 hF CF hCF
  obtain ⟨-, -, eE⟩ := hPF 2 k E p2 hE CE hCE
  obtain ⟨-, -, eF'⟩ := hPF 2 k' F' p2 hF' CF' hCF'
  obtain ⟨-, -, eE'⟩ := hPF 2 k' E' p2 hE' CE' hCE'
  obtain ⟨st, fd, dm, sp⟩ := hS 2 l k F E p2 hl (Ne.symm (by omega)) hF hE c CF CE hCF hCE hpu gF gE hgF hgE
  obtain ⟨st', fd', dm', sp'⟩ := hS 2 l k' F' E' p2 hl (Ne.symm (by omega)) hF' hE' c' CF' CE' hCF' hCE' hpu' gF gE hgF' hgE'
  have pos : 0 < Nat.card (cFix k F CF (holo k F)) := by
    have : Finite (cFix k F CF (holo k F)) := fF.to_subtype
    have : Nonempty (cFix k F CF (holo k F)) := ⟨⟨0, (holo k F).zero_mem, map_zero CF⟩⟩
    exact Nat.card_pos
  have eN : Nat.card (cFix k E CE c.newHolo) = Nat.card (cFix k' E' CE' c'.newHolo) := by
    have h1 : Nat.card (cFix k F CF (holo k F)) * Nat.card (cFix k E CE c.newHolo) =
        Nat.card (cFix k F CF (holo k F)) * Nat.card (cFix k' E' CE' c'.newHolo) := by
      rw [← sp, ← eE, hTE, eE', sp', ← eF', ← hTF, eF]
    exact Nat.eq_of_mul_eq_mul_left pos h1
  have edim : Module.finrank k c.newHolo = Module.finrank k' c'.newHolo := by omega
  rw [← hO l k F E hl hl2 hF hE c CE hCE t BB Df ht hD,
    ← hO l k' F' E' hl hl2 hF' hE' c' CE' hCE' t' BB' Df' ht' hD',
    ← hFD 2 k E p2 hE CE hCE c.newHolo inf_le_left fd st,
    ← hFD 2 k' E' p2 hE' CE' hCE' c'.newHolo inf_le_left fd' st', eN, edim]

end G
end PadicSections
