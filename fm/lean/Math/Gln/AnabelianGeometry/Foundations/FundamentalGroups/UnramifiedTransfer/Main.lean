import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTransfer.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTransfer.CommonOpenKernel

noncomputable section

namespace PadicSections
namespace G

open B

theorem norm_of_universalTransfer (hK : NormCorestrictionKeyStatement) : TowerGroupNormProperty := by
  intro k L A _ _ _ _ _ l S hT z hz r Wc c hWc hWu hci H hH
  have hl : l.Prime := hT.2.2.2.2.2.1
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨H', hle, hH'o, hfi, hker⟩ := unramifiedCommonKernelOpen_holds k L A l S hT z hz r Wc c hWu hci H hH
  refine ⟨H', hle, hH'o, hfi, fun ch hch hur => ?_⟩
  show UnramifiedCharacterTransfer.cor hle ch = 1
  refine hK k L A l S hT z hz r Wc c hWc hWu hci H hH _ (UnramifiedCharacterTransfer.unramified_transfer c hle ch hur)
    (fun ch0 hch0 hur0 => ?_)
  set H₁ : Subgroup (towerGaloisGroup₂ k L A l S) := ch0.ker.map H.subtype
  have h1 : H₁ ≤ H := Subgroup.map_subtype_le _
  have hsub : H₁.subgroupOf H = ch0.ker := by
    ext y
    simp only [Subgroup.mem_subgroupOf, H₁, Subgroup.mem_map, MonoidHom.mem_ker]
    constructor
    · rintro ⟨z, hz, hzy⟩
      have : z = y := Subtype.ext hzy
      rw [← this]; exact hz
    · intro h; exact ⟨y, h, rfl⟩
  have hfi1 : (H₁.subgroupOf H).FiniteIndex := by rw [hsub]; infer_instance
  have h'1 : H' ≤ H₁ := fun x hx => ⟨⟨x, hle hx⟩, hker ch0 hch0 hur0 x hx, rfl⟩
  have hfi2 : (H'.subgroupOf H₁).FiniteIndex := by
    constructor
    have h3 := Subgroup.relIndex_mul_relIndex H' H₁ H h'1 h1
    have h4 : H'.relIndex H ≠ 0 := hfi.index_ne_zero
    rw [← h3] at h4
    exact left_ne_zero_of_mul h4
  have hopen : IsOpen ((H'.subgroupOf H₁ : Subgroup H₁) : Set H₁) :=
    hH'o.preimage continuous_subtype_val
  have hkopen : IsOpen (((ch.comp (Subgroup.subgroupOfEquivOfLe h'1).toMonoidHom).ker :
      Subgroup (H'.subgroupOf H₁)) : Set (H'.subgroupOf H₁)) := by
    have hc : Continuous fun x : H'.subgroupOf H₁ =>
        (Subgroup.subgroupOfEquivOfLe h'1 x : H') :=
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    exact hch.preimage hc
  refine ⟨H₁, h1, hsub, hfi1, UnramifiedCharacterTransfer.cor h'1 ch,
    UnramifiedCharacterTransfer.transfer_open _ hopen _ hkopen, UnramifiedCharacterTransfer.unramified_transfer c h'1 ch hur,
    (UnramifiedCharacterTransfer.cor_trans h'1 h1 hle ch).symm⟩

end G
end PadicSections

end
