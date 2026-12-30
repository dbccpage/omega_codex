import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResiduePlaceStabilizer.ValuedAction

noncomputable section

namespace PadicSections
namespace G
namespace ResidueCharacterOfAction

open ResidueActionValuation

variable {R K G : Type} [CommRing R] [Field K] [Group G]
  (ρ : G →* RingAut R) (red : R →+* K) (y : ValuationSubring K)

def th (g : G) (s : R) : K := red (ρ g s) * (red s)⁻¹

open Classical in
def chi (g : G) (s : R) : IsLocalRing.ResidueField y :=
  if h : th ρ red g s ∈ y then IsLocalRing.residue y ⟨_, h⟩ else 0

theorem chiEq (g : G) (s : R) (h : th ρ red g s ∈ y) :
    chi ρ red y g s = IsLocalRing.residue y ⟨_, h⟩ := dif_pos h

theorem resEq (a b : y) :
    IsLocalRing.residue y a = IsLocalRing.residue y b ↔ y.valuation ((a : K) - b) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  rfl

section

variable (hker : ∀ g r, red r = 0 → red (ρ g r) = 0)
    (hinv : ∀ r, red r ≠ 0 → ∃ r', red r' * red r = 1)
    (hkeep : ∀ g r, red r ∈ y ↔ red (ρ g r) ∈ y)
    (hfin : ∀ r : R, ∃ M : ℕ, 0 < M ∧ y.valuation (M : K) = 1 ∧ ∀ g : G, ρ (g ^ M) r = r)
    (htriv : ∀ g w, red w ∈ y → y.valuation (red (ρ g w) - red w) < 1)

include hker hinv hkeep hfin

theorem thVal (g : G) (s : R) (hs : red s ≠ 0) : y.valuation (th ρ red g s) = 1 := by
  rw [th, map_mul, map_inv₀, valEq ρ red y hker hinv hkeep hfin,
    mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 hs)]

theorem thMem (g : G) (s : R) (hs : red s ≠ 0) : th ρ red g s ∈ y :=
  (ValuationSubring.valuation_le_one_iff _ _).1 (thVal ρ red y hker hinv hkeep hfin g s hs).le

include htriv in
theorem thShift (g h : G) (s : R) (hs : red s ≠ 0) :
    y.valuation (th ρ red g (ρ h s) - th ρ red g s) < 1 := by
  obtain ⟨s', hs'⟩ := hinv s hs
  have hs'' : red s' = (red s)⁻¹ := eq_inv_of_mul_eq_one_left hs'
  have e1 := invImg ρ red hker g s s' hs'
  have hb : red (ρ g s) ≠ 0 := redNe ρ red hker g s hs
  have hc : red (ρ h s) ≠ 0 := redNe ρ red hker h s hs
  have e1' : red (ρ g s') = (red (ρ g s))⁻¹ := eq_inv_of_mul_eq_one_left e1
  have hwv : red (ρ h s * s') = th ρ red h s := by rw [map_mul, hs'']; rfl
  have hwy : red (ρ h s * s') ∈ y := by
    rw [← ValuationSubring.valuation_le_one_iff, hwv, thVal ρ red y hker hinv hkeep hfin h s hs]
  have ht := htriv g _ hwy
  have hid : th ρ red g (ρ h s) - th ρ red g s =
      (red (ρ g (ρ h s * s')) - red (ρ h s * s')) * (red (ρ g s) * (red (ρ h s))⁻¹) := by
    rw [map_mul, map_mul, map_mul, e1', hs'']
    simp only [th]
    field_simp
  rw [hid, map_mul]
  have hv1 : y.valuation (red (ρ g s) * (red (ρ h s))⁻¹) = 1 := by
    rw [map_mul, map_inv₀, valEq ρ red y hker hinv hkeep hfin g s,
      valEq ρ red y hker hinv hkeep hfin h s, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 hs)]
  rw [hv1, mul_one]
  exact ht

include htriv in
theorem chiMul (g h : G) (s : R) (hs : red s ≠ 0) :
    chi ρ red y (g * h) s = chi ρ red y g s * chi ρ red y h s := by
  have hc : red (ρ h s) ≠ 0 := redNe ρ red hker h s hs
  have hm1 := thMem ρ red y hker hinv hkeep hfin g (ρ h s) hc
  have hm2 := thMem ρ red y hker hinv hkeep hfin h s hs
  have hm3 := thMem ρ red y hker hinv hkeep hfin g s hs
  have hm4 := thMem ρ red y hker hinv hkeep hfin (g * h) s hs
  rw [chiEq ρ red y _ _ hm4, chiEq ρ red y _ _ hm3, chiEq ρ red y _ _ hm2]
  have eth : th ρ red (g * h) s = th ρ red g (ρ h s) * th ρ red h s := by
    simp only [th]
    rw [mulApply]
    field_simp
  have : (⟨th ρ red (g * h) s, hm4⟩ : y) = ⟨th ρ red g (ρ h s), hm1⟩ * ⟨th ρ red h s, hm2⟩ :=
    Subtype.ext eth
  rw [this, map_mul]
  congr 1
  exact (resEq y _ _).2 (thShift ρ red y hker hinv hkeep hfin htriv g h s hs)

theorem chiOne (s : R) (hs : red s ≠ 0) : chi ρ red y 1 s = 1 := by
  have hm := thMem ρ red y hker hinv hkeep hfin 1 s hs
  rw [chiEq ρ red y _ _ hm]
  have : (⟨th ρ red 1 s, hm⟩ : y) = 1 := by
    apply Subtype.ext
    simp only [th, oneApply]
    exact mul_inv_cancel₀ hs
  rw [this, map_one]

include htriv in
theorem commTriv (σ τ : G) (s : R) (hs : red s ≠ 0) :
    chi ρ red y (σ * τ * σ⁻¹ * τ⁻¹) s = 1 := by
  have hM := chiMul ρ red y hker hinv hkeep hfin htriv
  rw [hM _ _ s hs, hM _ _ s hs, hM _ _ s hs]
  have h1 : chi ρ red y σ s * chi ρ red y σ⁻¹ s = 1 := by
    rw [← hM _ _ s hs, mul_inv_cancel, chiOne ρ red y hker hinv hkeep hfin s hs]
  have h2 : chi ρ red y τ s * chi ρ red y τ⁻¹ s = 1 := by
    rw [← hM _ _ s hs, mul_inv_cancel, chiOne ρ red y hker hinv hkeep hfin s hs]
  calc _ = (chi ρ red y σ s * chi ρ red y σ⁻¹ s) * (chi ρ red y τ s * chi ρ red y τ⁻¹ s) := by ring
    _ = 1 := by rw [h1, h2, one_mul]

end

end ResidueCharacterOfAction
end G
end PadicSections
