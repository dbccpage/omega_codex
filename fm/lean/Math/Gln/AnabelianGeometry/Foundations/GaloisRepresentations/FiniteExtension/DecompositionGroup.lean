import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.InertiaFrobenius

noncomputable section

namespace PadicSections
namespace G
namespace DecompositionGroupPowerMap

open ResiduePowerAction InertiaFrobeniusResidue

theorem decomp {C : Type} [Field C] (p : ℕ) (hp : p.Prime) [CharP C p] (σ : HE.GK C)
    (w : ValuationSubring (HE.Cl C)) (d : ℕ) (hd : 1 ≤ d) (hσ : Acts σ w (p ^ d)) :
    ∃ (F j : HE.GK C) (d₀ k : ℕ), HE.FrobAt F w ∧ HE.InertAt j w ∧ HE.DegIs p w d₀ ∧ 1 ≤ k ∧
      d = d₀ * k ∧ σ = j⁻¹ * F ^ k := by
  set κ := IsLocalRing.ResidueField (HE.below w) with hκ
  have hid := res_pow_id σ w (p ^ d) hσ
  haveI hfin : Finite κ := res_finite p d hp hd hid
  have hp0 : (p : κ) = 0 := by
    have h0 : (p : HE.below w) = 0 := Subtype.ext (by simp [CharP.cast_eq_zero C p])
    rw [← map_natCast (IsLocalRing.residue (HE.below w)) p, h0, map_zero]
  haveI : CharP κ p := by
    haveI := ringChar.charP κ
    have hr : (ringChar κ).Prime := CharP.char_is_prime κ _
    exact ringChar.of_eq ((Nat.prime_dvd_prime_iff_eq hr hp).1 (ringChar.dvd hp0))
  letI : Fintype κ := Fintype.ofFinite κ
  obtain ⟨n, -, hcard⟩ := FiniteField.card κ p
  have hdvd : (n : ℕ) ∣ d := res_dvd p n d hp hcard hid
  have hN : Nat.card κ = p ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card, hcard]
  obtain ⟨F, hF1, hF2⟩ := exists_frobenius_algClosure_pow_card w 1
  have hFr : HE.FrobAt F w := ⟨hF1, fun a ha => by simpa using hF2 a ha⟩
  have hFa : Acts F w (p ^ (n : ℕ)) := by rw [← hN]; exact (frob_iff F w).1 hFr
  set k := d / n with hk
  have hdk : d = n * k := (Nat.mul_div_cancel' hdvd).symm
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, mul_zero] at hdk; omega
    · exact h
  have hFk : Acts (F ^ k : HE.GK C) w (p ^ d) := by
    have := acts_pow hFa k
    rwa [← pow_mul, ← hdk] at this
  refine ⟨F, F ^ k * σ⁻¹, n, k, hFr, (inert_iff _ w).2 (inert_of hFk hσ), hN, hk1, hdk, ?_⟩
  group

end DecompositionGroupPowerMap
end G
end PadicSections
