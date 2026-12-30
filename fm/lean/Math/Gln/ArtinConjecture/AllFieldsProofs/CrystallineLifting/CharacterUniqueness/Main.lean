import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CharacterExtInertiaFrobenius
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble.L.Blk (weilToGalois deg)
variable {p : ℕ} [Fact p.Prime] {𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦]

theorem exists_frob : ∃ Φ : Blk.weil 𝒦, Blk.IsFrob Φ ∧ deg Φ.1 = (resDeg 𝒦 : ℤ) := by
  obtain ⟨Φ, hΦ⟩ := Blk.exists_isFrob 𝒦
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hΦ.1.le
  have n0 : 0 < n := Int.natCast_pos.1 (hn ▸ hΦ.1)
  have dΦ : HasDeg (weilToGalois Φ).1 n := (Blk.exists_weil_iff _ _).1 ⟨Φ.1, rfl, hn⟩
  have mem : n ∈ {f | 0 < f ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s f} := ⟨n0, _, (weilToGalois Φ).2, dΦ⟩
  obtain ⟨f0, s, hs, d⟩ : 0 < resDeg 𝒦 ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s (resDeg 𝒦) :=
    Nat.sInf_mem (s := {f | 0 < f ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s f}) ⟨n, mem⟩
  refine ⟨Φ, hΦ, hn.trans (congrArg Nat.cast (le_antisymm (Nat.le_of_dvd f0 ?_) (Nat.sInf_le mem)))⟩
  obtain ⟨w, rfl, hw⟩ := (Blk.exists_weil_iff _ _).2 d
  have := hΦ.2 ⟨w, hs⟩
  rw [hn, hw] at this
  exact Int.natCast_dvd_natCast.1 this

theorem char_ext {R : Type} [Monoid R] [TopologicalSpace R] [T2Space R] {a d : 𝒦.fixingSubgroup →* R} (ca : Continuous a)
    (cd : Continuous d) (h₀ : ∀ s, HasDeg s.1 0 → a s = d s) (h₁ : ∀ s, HasDeg s.1 (resDeg 𝒦) → a s = d s) : a = d := by
  obtain ⟨Φ, hΦ, hn⟩ := exists_frob (𝒦 := 𝒦)
  have frob : weilToGalois Φ ∈ a.eqLocus d := h₁ _ ((Blk.exists_weil_iff _ _).1 ⟨Φ.1, rfl, hn⟩)
  have weil : ∀ w : Blk.weil 𝒦, weilToGalois w ∈ a.eqLocus d := fun w => by
    obtain ⟨k, hk⟩ := hΦ.2 w
    have e : weilToGalois w = weilToGalois Φ ^ k * weilToGalois ((Φ ^ k)⁻¹ * w) := by
      rw [map_mul, map_inv, map_zpow, mul_inv_cancel_left]
    rw [e]
    refine mul_mem (zpow_mem frob k) (h₀ _ ((Blk.exists_weil_iff _ _).1 ⟨_, rfl, ?_⟩))
    simp [hk]
    ring
  exact DFunLike.ext' (Blk.denseRange_weilToGalois.equalizer ca cd (funext weil))

end ArtinAllFieldsProofs.CharacterExtInertiaFrobenius
