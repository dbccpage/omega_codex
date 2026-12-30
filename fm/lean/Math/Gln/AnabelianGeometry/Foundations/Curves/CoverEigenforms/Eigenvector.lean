import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.CharacterPower

noncomputable section
open Classical
namespace PadicSections.G.Mv

theorem stableSubspaceHasEigenvector_holds : StableSubspaceHasEigenvector := by
  intro Ω _ _ F _ _ G _ _ ρ l _ s χ hG0 hs ho W hfd hWne hWρ hWe
  have hcomm : ∀ a b : G, ((ρ a).toLinearMap).comp (ρ b).toLinearMap =
      ((ρ b).toLinearMap).comp (ρ a).toLinearMap := fun a b => by
    ext x
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
    rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, ← map_mul, mul_comm]
  obtain ⟨w, hwW, hw0, hev⟩ := exists_common_eigenvector₂ (fun g => (ρ g).toLinearMap) hcomm _ W hfd rfl hWne
    (fun g x hx => hWρ g x hx)
  choose c hc using hev
  simp only [AlgEquiv.toLinearMap_apply] at hc
  have hinj : ∀ a b : Ω, a • w = b • w → a = b := fun a b h => by
    by_contra hne
    apply hw0
    have : (a - b) • w = 0 := by rw [sub_smul, h, sub_self]
    exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
  have hmul : ∀ a b, c (a * b) = c a * c b := fun a b => by
    apply hinj
    rw [← hc, map_mul, AlgEquiv.mul_apply, hc b, map_smul, hc a, smul_smul, mul_comm]
  have hsum : ∑ g : G, (rm l s χ g : Ω) * c g = (Fintype.card G : Ω) := by
    apply hinj
    have := hWe w hwW
    simp only [hc] at this
    rw [Finset.sum_smul]
    simp only [← smul_smul, Int.cast_smul_eq_zsmul]
    rw [this, Nat.cast_smul_eq_nsmul]
  obtain ⟨hker, h, hhl, hch⟩ := trivial_on_ker_of_ramanujan_sum_eq_card l s χ hs ho c hmul hG0 hsum
  obtain ⟨b, hb⟩ := exists_eq_character_pow_of_ker χ c hmul hker
  have hl : l.Prime := Fact.out
  have hls : 1 ≤ l ^ s := Nat.one_le_pow _ _ hl.pos
  refine ⟨w, hwW, hw0, b * (l ^ s - 1), ?_, fun g => ?_⟩
  · intro hdvd
    rcases (Nat.Prime.dvd_mul hl).mp hdvd with hb' | hb'
    · obtain ⟨q, rfl⟩ := hb'
      apply hch
      rw [hb h, pow_mul, ← Units.val_pow_eq_pow_val, hhl, Units.val_one, one_pow]
    · have h2 : l ∣ l ^ s := dvd_pow_self l (by omega)
      have h3 : l ∣ 1 := by
        have := Nat.dvd_sub h2 hb'
        rwa [Nat.sub_sub_self hls] at this
      exact hl.one_lt.ne' (Nat.dvd_one.mp h3)
  · rw [hc g, hb g]
    congr 1
    have hN : χ g ^ (l ^ s) = 1 := by
      have := congrArg (fun f : G →* Ωˣ => f g) (pow_orderOf_eq_one χ)
      simpa [ho] using this
    have key : χ g ^ (-((b * (l ^ s - 1) : ℕ) : ℤ)) = χ g ^ b := by
      have e : (-((b * (l ^ s - 1) : ℕ) : ℤ)) = (b : ℤ) + ((l ^ s : ℕ) : ℤ) * (-(b : ℤ)) := by
        push_cast [Nat.cast_sub hls]; ring
      rw [e, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hN, one_zpow, mul_one]
    show _ = ((χ g ^ (-((b * (l ^ s - 1) : ℕ) : ℤ)) : Ωˣ) : Ω)
    rw [key, Units.val_pow_eq_pow_val]

end PadicSections.G.Mv
