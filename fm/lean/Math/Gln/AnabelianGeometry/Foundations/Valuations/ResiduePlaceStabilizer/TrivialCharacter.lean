import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResiduePlaceStabilizer.ResidueCharacter

noncomputable section

namespace PadicSections
namespace G
namespace TrivialResidueCharacterOrbits

open ResidueActionValuation ResidueCharacterOfAction

variable {R K G : Type} [CommRing R] [Field K] [Group G]
  (ρ : G →* RingAut R) (red : R →+* K) (y : ValuationSubring K)

section

variable (hker : ∀ g r, red r = 0 → red (ρ g r) = 0)
    (hinv : ∀ r, red r ≠ 0 → ∃ r', red r' * red r = 1)
    (hkeep : ∀ g r, red r ∈ y ↔ red (ρ g r) ∈ y)
    (hfin : ∀ r : R, ∃ M : ℕ, 0 < M ∧ y.valuation (M : K) = 1 ∧ ∀ g : G, ρ (g ^ M) r = r)
    (htriv : ∀ g w, red w ∈ y → y.valuation (red (ρ g w) - red w) < 1)

include hker hinv hkeep hfin

theorem relSmall (c : G) (hc : ∀ s, red s ≠ 0 → chi ρ red y c s = 1) (s : R) (hs : red s ≠ 0) :
    y.valuation (red (ρ c s) - red s) < y.valuation (red s) := by
  have hm := thMem ρ red y hker hinv hkeep hfin c s hs
  have h1 := hc s hs
  rw [chiEq ρ red y _ _ hm, ← map_one (IsLocalRing.residue y), resEq] at h1
  have hid : red (ρ c s) - red s = (th ρ red c s - 1) * red s := by
    simp only [th]
    field_simp
  rw [hid, map_mul]
  have hpos : 0 < y.valuation (red s) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hs
  calc y.valuation (th ρ red c s - 1) * y.valuation (red s) < 1 * y.valuation (red s) :=
        mul_lt_mul_of_pos_right (by simpa using h1) hpos
    _ = y.valuation (red s) := one_mul _

theorem redFix (c : G)
    (hc : ∀ s, red s ≠ 0 → y.valuation (red (ρ c s) - red s) < y.valuation (red s))
    (r : R) : red (ρ c r) = red r := by
  by_contra hne
  have hd : red (ρ c r - r) ≠ 0 := by
    rw [map_sub, sub_ne_zero]; exact hne
  obtain ⟨M, hM, hMv, hMr⟩ := hfin r
  have hvd : 0 < y.valuation (red (ρ c r - r)) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hd
  have hsmall : ∀ i, y.valuation (red (ρ (c ^ i) (ρ c r - r)) - red (ρ c r - r)) <
      y.valuation (red (ρ c r - r)) := by
    intro i
    induction i with
    | zero => simpa [oneApply] using hvd
    | succ i ih =>
      have e : red (ρ (c ^ (i + 1)) (ρ c r - r)) - red (ρ c r - r) =
          red (ρ (c ^ i) (ρ c (ρ c r - r) - (ρ c r - r))) +
            (red (ρ (c ^ i) (ρ c r - r)) - red (ρ c r - r)) := by
        rw [pow_succ, mulApply]
        simp only [map_sub]
        ring
      rw [e]
      apply Valuation.map_add_lt _ _ ih
      rw [valEq ρ red y hker hinv hkeep hfin, map_sub]
      exact hc _ hd
  have htel : ∑ i ∈ Finset.range M, red (ρ (c ^ i) (ρ c r - r)) = 0 := by
    have : ∀ i, red (ρ (c ^ i) (ρ c r - r)) = red (ρ (c ^ (i + 1)) r) - red (ρ (c ^ i) r) := by
      intro i
      rw [map_sub (ρ (c ^ i)), map_sub red, pow_succ, mulApply]
    simp_rw [this]
    rw [Finset.sum_range_sub (fun i => red (ρ (c ^ i) r)), hMr, pow_zero, oneApply, sub_self]
  have hsplit : ∑ i ∈ Finset.range M, red (ρ (c ^ i) (ρ c r - r)) =
      ∑ i ∈ Finset.range M, (red (ρ (c ^ i) (ρ c r - r)) - red (ρ c r - r)) +
        (M : K) * red (ρ c r - r) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hlt := Valuation.map_sum_lt (y.valuation) (ne_of_gt hvd)
    (fun i (_ : i ∈ Finset.range M) => hsmall i)
  have hMd : y.valuation ((M : K) * red (ρ c r - r)) = y.valuation (red (ρ c r - r)) := by
    rw [map_mul, hMv, one_mul]
  have key : y.valuation (∑ i ∈ Finset.range M, red (ρ (c ^ i) (ρ c r - r))) =
      y.valuation (red (ρ c r - r)) := by
    rw [hsplit, Valuation.map_add_eq_of_lt_right _ (by rw [hMd]; exact hlt), hMd]
  rw [htel, map_zero] at key
  exact hd ((Valuation.zero_iff _).1 key.symm)

include htriv in
theorem comm (hfaith : ∀ g, (∀ r, red (ρ g r) = red r) → g = 1) (σ τ : G) : σ * τ = τ * σ := by
  have h1 : σ * τ * σ⁻¹ * τ⁻¹ = 1 :=
    hfaith _ (redFix ρ red y hker hinv hkeep hfin _
      (relSmall ρ red y hker hinv hkeep hfin _
        (fun s hs => commTriv ρ red y hker hinv hkeep hfin htriv σ τ s hs)))
  calc σ * τ = (σ * τ * σ⁻¹ * τ⁻¹) * (τ * σ) := by group
    _ = τ * σ := by rw [h1, one_mul]

end

end TrivialResidueCharacterOrbits
end G
end PadicSections
