import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.ConjugationHomeomorphism

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem pairLiftExists_main : PairLiftExists := by
  intro H k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l x z W Wc D e hr eb O _ G io R hctx si h
  obtain ⟨hB, hAA, hAlg, hD, -, hio, -⟩ := hctx
  obtain ⟨⟨-, -, -, -, -, hl, hlk, -⟩, -⟩ := hD
  have hExt : TowerAutomorphismExtension := H.2.2.1
  have hkA : ∀ c : k, algebraMap k A c = algebraMap L A (algebraMap k L c) :=
    fun c => IsScalarTower.algebraMap_apply k L A c
  obtain ⟨τ, h1, h2⟩ := (hExt k L A F AA l hB hAA hAlg hl hlk ∅ Set.finite_empty io hio
    si.toRingEquiv h.toRingEquiv
    (fun a => ⟨a, by simp, by simp⟩) (fun a => ⟨a, by simp, by simp⟩)
    (fun c => ⟨c, by simp [hkA]⟩) (fun c => ⟨c, by simp [hkA]⟩)
    (fun V hV => absurd hV (Set.notMem_empty V))).1
  have hF := hB.2.2.2.2.2.2
  have hLτ : ∀ a : L, τ (algebraMap F _ (algebraMap L F a)) = algebraMap F _ (algebraMap L F a) := by
    intro a
    rw [← hio a, h1]
    simp
  have hK : KeepsBaseField (K := F) τ := by
    refine ⟨map_mem_range_of_map_generators hF τ (fun a => ⟨_, h2 a⟩) (fun a => ⟨_, hLτ a⟩), ?_⟩
    refine map_mem_range_of_map_generators hF τ.symm (fun a => ⟨algebraMap A F (si.symm a), ?_⟩)
      (fun a => ⟨algebraMap L F a, ?_⟩)
    · rw [RingEquiv.symm_apply_eq, h2]; simp
    · rw [RingEquiv.symm_apply_eq, hLτ a]
  haveI : IsGalois F (twT A F AA l (ConstantAndGenericPlaces k L A F (∅ : Set (HPlace k L)))) :=
    twT_isGalois A F AA l _
  let C := GaloisConjHomeo τ hK
  refine ⟨((GenericPointGroupIso e R).trans C).trans (GenericPointGroupIso e R).symm, τ, h1, h2, fun x' m => ?_⟩
  show _ = τ _
  simp [C, galoisConjHomeo_apply]

end G
end PadicSections
