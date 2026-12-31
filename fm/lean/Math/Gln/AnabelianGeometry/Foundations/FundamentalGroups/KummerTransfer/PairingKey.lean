import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerTransfer.PairingTransferStatementKey
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerTransfer.CharacterUniquenessKey
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.NormInBase

noncomputable section

namespace PadicSections
namespace G

open B

theorem pairing_of_cover_of_transfer_of_abstract_pairing (hK : TowerKummerTheory) (hC : KummerKernelLayerCyclicCover) (hTr : KummerTransferEqNormCharacterOpen)
    (hA : CyclicCoverNormDivisorPairing) : KummerTransferPairingCriterion := by
  intro k L A _ _ _ _ _ l S hT z hz H hH f0 D0 hf00 hf0D hnp ch0 hch0r H₁ h1 hsub hfi h D1 hh0
    hD1 χ hχ
  have hl : l.Prime := hT.2.2.2.2.2.1
  haveI : NeZero l := ⟨hl.ne_zero⟩
  haveI := hT.1
  have hB : twBase k L A l :=
    ⟨hT.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hl, hT.2.2.2.2.2.2.1⟩
  have hlk : (l : k) ≠ 0 := hT.2.2.2.2.2.2.1
  letI := layerConstantAlgebra H
  have hFH : IsFunField k (towerLayerField H) := isFunField_openLayer hT.1 hT.2.2.1 H hH
  have hf0U : Units.mk0 f0 hf00 ∈ twUSet k (towerLayerField H) (layerPlaces₂ H) l :=
    ⟨_, hf0D, fun V _ => ⟨(D0 : HDiv k (towerLayerField H)) V, by simp⟩⟩
  obtain ⟨ch0', hch0o, hch0r'⟩ := KummerCharacterModPrime.kummer_characters_open_subgroup hK hB hz H hH _ hf0U
  have hroot0 := KummerCharacterModPrime.root_of_unity_mem_constants hK hB hz H hH _ hf0U
  have heq : ch0 = ch0' := KummerCharacterUniqueness.rel_unique hz H f0 ch0 ch0' hch0r hch0r' hroot0
    (fun h0 => hf00 (Subtype.ext h0))
  subst heq
  have hH₁ : IsOpen (H₁ : Set (towerGaloisGroup₂ k L A l S)) := by
    have he : (H₁ : Set (towerGaloisGroup₂ k L A l S)) =
        Subtype.val '' ((H₁.subgroupOf H : Subgroup H) : Set H) := by
      ext x
      constructor
      · intro hx; exact ⟨⟨x, h1 hx⟩, hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact hy
    rw [he, hsub]
    exact hH.isOpenMap_subtype_val _ hch0o
  have hnorm : (H₁.subgroupOf H).Normal := by rw [hsub]; exact MonoidHom.normal_ker _
  letI := layerConstantAlgebra H₁
  have hhU : Units.mk0 h hh0 ∈ twUSet k (towerLayerField H₁) (layerPlaces₂ H₁) l :=
    ⟨_, hD1, fun V _ => ⟨D1 V, by simp⟩⟩
  have hroot := KummerCharacterModPrime.root_of_unity_mem_constants hK hB hz H₁ hH₁ _ hhU
  letI := fixedLayerInclusionAlgebra h1
  haveI := isScalarTower_fixedLayer_inclusion h1
  obtain ⟨hFH₁, ⟨cov⟩⟩ := hC k L A l S hT z hz H hH f0 D0 hf00 hf0D hnp ch0 hch0r H₁ h1 hsub
  have hstd : PadicSections.K.ClPerf_Std k (towerLayerField H) (towerLayerField H₁) l f0 (D0 : HDiv k (towerLayerField H)) :=
    ⟨hFH, hFH₁, hl, hlk, hf00, hf0D⟩
  obtain ⟨n, hn⟩ := PadicSections.K.kummerCoverNormMemBase_holds k (towerLayerField H) (towerLayerField H₁) l f0 _ cov hstd h
  have hn0 : n ≠ 0 := by
    have := cov.hfin
    rintro rfl
    rw [map_zero, PadicSections.K.ConjugateProduct, finprod_eq_prod_of_fintype] at hn
    exact Finset.prod_ne_zero_iff.2 (fun τ _ => (map_ne_zero τ).2 hh0) hn.symm
  obtain ⟨E, hE, hpair⟩ := hA k (towerLayerField H) (towerLayerField H₁) l f0 D0 cov hstd h D1 n hh0 hD1 hn
  exact ⟨n, E, hn0, hE, hTr k L A l S hT z hz H hH H₁ h1 hH₁ hnorm hfi h hroot χ hχ n hn, hpair⟩

end G
end PadicSections

end
