import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.LiesOver

noncomputable section

namespace PadicSections
namespace G
namespace TowerFrobenius

open B HR AffineCurveCorrespondences ConstantCompositumTower CompositumPlaceCompat CompositumOrbitFinite TowerPreservesConstants PlaceLyingOver

theorem pFrob : TowerFrobeniusElements := by
  intro p l _ _ hpl ka K _ _ _ _ _ hK X hX hS h g n hn hg
  have hk : PreservesConstantField (p := p) g.1 := ks_of_frobenius_on_kSet g.1 n hg
  have := charCl (K := K) (p := p)
  refine ⟨⟨n, hn, by rw [ringChar.eq (kF (K := K) p) p]⟩, fun x => ⟨_, fwd h g hk x⟩,
    fun x => ⟨_, bwd h g hk x⟩, fun c => ?_, fun x => ?_, fun W => ⟨over1 h g hk W, fun hW => ?_⟩⟩
  · apply Subtype.ext
    rw [coe_towerRestriction_apply, SubmonoidClass.coe_pow, coe_algebraMap_tower]
    have h1 := compat p X.F c
    rw [Subfield.algebraMap_ofSubfield, Subfield.coe_subtype] at h1
    rw [h1]; exact frobenius_on_constantField g.1 n hg _ c.2
  · have hfin := orb_fin X g.1 g.2 (x : HE.Cl K) x.2
    refine (hfin.preimage Subtype.val_injective.injOn).subset ?_
    rintro y ⟨m, rfl⟩
    exact ⟨m, by rw [iter, coe_algebraMap_tower]⟩
  · have e : (W.comap (rs p l X h g).toRingHom).comap (rs p l X h g⁻¹).toRingHom = W := by
      ext t
      rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
      change (rs p l X h g * rs p l X h g⁻¹) t ∈ W ↔ t ∈ W
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    have := over1 h g⁻¹ (ks_inv_of_ks hk) _ hW
    rwa [e] at this

end TowerFrobenius
end G
end PadicSections
