import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerTransfer.PairingDefsKey
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem mem_subgroup_of_fixes_root (hl : l.Prime) (z : ℕ → k) (hz : twRoots k l z)
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) (f0 : towerLayerField H)
    (hf0 : f0 ≠ 0) (ch0 : H →* Multiplicative (ZMod l)) (hrel : isKummerCharacterOf z H f0 ch0)
    (H₁ : Subgroup (towerGaloisGroup₂ k L A l S)) (hker : H₁.subgroupOf H = ch0.ker)
    (y : twT k L A l S) (hy : y ^ l = (f0 : twT k L A l S)) (σ : towerGaloisGroup₂ k L A l S)
    (hσF : σ ∈ (IntermediateField.fixedField H).fixingSubgroup) (hσy : σ y = y) : σ ∈ H₁ := by
  have := isGalois_proLTower k L A l S
  have : NeZero l := ⟨hl.ne_zero⟩
  have hσH : σ ∈ H := by
    have := InfiniteGalois.fixingSubgroup_fixedField ⟨H, Subgroup.isClosed_of_isOpen H hH⟩
    have h2 : σ ∈ (IntermediateField.fixedField H).fixingSubgroup := hσF
    exact (SetLike.ext_iff.mp this σ).mp h2
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne_zero] at hy
    exact hf0 (by exact_mod_cast hy.symm)
  have hrel' := hrel ⟨σ, hσH⟩ y hy
  simp only at hrel'
  rw [hσy] at hrel'
  set c : twT k L A l S := algebraMap L _ (algebraMap k L (z 1)) with hc
  set m := (Multiplicative.toAdd (ch0 ⟨σ, hσH⟩)).val with hm
  have hcm : c ^ m = 1 := by
    have h2 : (c ^ m - 1) * y = 0 := by rw [sub_mul, ← hrel', one_mul, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hy0)
  have hprim : IsPrimitiveRoot c l := by
    have := (hz 1).1
    rw [pow_one] at this
    exact (this.map_of_injective (algebraMap k L).injective).map_of_injective
      (algebraMap L _).injective
  have hdvd : l ∣ m := hprim.pow_eq_one_iff_dvd m |>.mp hcm
  have hlt : m < l := ZMod.val_lt _
  have hm0 : m = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  have h0 : ch0 ⟨σ, hσH⟩ = 1 := by
    rw [hm, ZMod.val_eq_zero] at hm0
    exact hm0
  have hk : (⟨σ, hσH⟩ : H) ∈ H₁.subgroupOf H := by rw [hker]; exact h0
  exact (Subgroup.mem_subgroupOf).mp hk

end G
end PadicSections

end
