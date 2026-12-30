import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InducedCharacter.Statement

namespace PadicSections
namespace G

theorem levelZeroClauseViaMackey_of (hM : PartnersMemSmallIndex) (hS : InducedCharacterAtPartners) : LevelZeroClauseViaMackey := by
  intro hR1 hR2 p l _ hl hpl ka K _ _ _ _ _ hF D hD io ch hO m t ht htk e1 he1 MD hMD
  intro r hr N _ hN hcard be hbe ζ hζ
  obtain ⟨M, H', hM1, hMH, hH1, hidx, d₁, d₂, ρ₁, ρ₂, htriv, hsum⟩ :=
    hS hR1 hR2 p l hl hpl ka K hF D hD io ch hO m t ht htk e1 he1 MD hMD r hr N hN hcard be hbe ζ hζ
  refine ⟨M, H', hM1, hMH, hH1, hidx, d₁, d₂, ρ₁, ρ₂, htriv, ?_⟩
  intro y x hy hyx
  have hxN : x ∈ N := hM hR1 p l hl hpl ka K hF D hD io ch hO m t ht htk e1 he1 r hr.1 N hN hcard
    (y : (D.Km m).fixingSubgroup) x hy (hMD ▸ hyx)
  exact hsum y x hy hyx hxN

end G
end PadicSections
