import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InducedCharacter.SumLemma

noncomputable section

namespace PadicSections
namespace G

theorem inducedCharacterAtPartners_of (hL : LevelOfIndexPrimeTo) (hK : KummerInducedCharacterAtLevel) : InducedCharacterAtPartners := by
  intro hR1 hR2 p l _ hl hpl ka K _ _ _ _ _ hF D hD io ch hO m t ht htk e1 he1 MD hMD
  intro r hr N _ hN hcard be hbe ζ hζ
  obtain ⟨m', b, hm, hb, hrQ, hle, hEO, hidx⟩ :=
    hL p l hl hpl ka K hF D hD io ch hO m t ht htk e1 he1 r hr
  obtain ⟨N₀, hN₀, Th, ⟨n₁, n₂, r₁, r₂, htr, hTh⟩, hsum⟩ :=
    hK hR1 hR2 p l hl hpl ka K hF D hD io ch hO m t ht htk e1 he1 m' b hm hb r hr.1 hr.2.1 hrQ
      N hN hcard be hbe ζ hζ
  set Fm := (D.Km m).fixingSubgroup with hFm
  set H' : Subgroup Fm := (HE.GLa l D m' b).comap Fm.subtype with hH'
  have : CompactSpace (HE.GK K) := absoluteGaloisCompact_holds K
  obtain ⟨M₀, ⟨hM₀o, hM₀n⟩, hM₀N⟩ := exists_openNormal_le_of_isOpen N₀ hN₀.2.1
  set M : Subgroup Fm := M₀.comap Fm.subtype with hMdef
  have hM : IsOpenNormalSubgroup M := ⟨hM₀o.preimage continuous_subtype_val, Subgroup.Normal.comap hM₀n _⟩
  have hMO : M ≤ N₀.comap Fm.subtype := fun y hy => hM₀N hy
  let φ : H' →* HE.GLa l D m' b :=
    { toFun := fun y => ⟨((y : Fm) : HE.GK K), y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hMH : M ≤ H' := fun y hy => hN₀.1 (hMO hy)
  refine ⟨M, H', hM, hMH, hEO, hidx, n₁, n₂, r₁.comp φ, r₂.comp φ, ?_, ?_⟩
  · intro y hy
    exact htr (φ y) (hMO hy)
  · intro y x _ hyx hxN
    have hyx0 : (((y : Fm) : HE.GK K), x) ∈ HE.PartnerPairLimitSetLevelZero p D e1 t m := by
      rw [hMD] at hyx; exact hyx
    obtain ⟨c, x', hx', rfl⟩ :=
      ((levelZeroConjugation_holds p l hl hpl ka K hF D hD io ch hO m t ht htk e1 he1 MD) m' b hm
        ((y : Fm) : HE.GK K) y.2 x).1 hyx0
    have hx'N : x' ∈ N := by
      have := Subgroup.Normal.conj_mem (inferInstance : N.Normal) _ hxN c⁻¹
      simpa [mul_assoc] using this
    rw [finsum_quotient_character_conj_eq N be hbe.1 ζ x' hx'N c, ← hsum _ x' hx' hx'N]
    exact (hTh (φ y)).symm

end G
end PadicSections

end
