import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.RestrictionToInertia.ValuationInvariance

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial

section LocB

variable {p : ℕ} [Fact p.Prime] {K Om : Type} [Field K] [Field Om] [Algebra K Om]

theorem mem_kO_of_pow_prime_eq_one {l : ℕ} (hl : l.Prime) (hlp : l ≠ p) {x : Om} (hx : x ^ l = 1) :
    x ∈ kO Om p := by
  have : Fact l.Prime := ⟨hl⟩
  have hp0 : ((p : ℕ) : ZMod l) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hl (Fact.out : p.Prime)).1 h)
  have h1 : ((p ^ (l - 1) : ℕ) : ZMod l) = ((1 : ℕ) : ZMod l) := by
    push_cast
    exact ZMod.pow_card_sub_one_eq_one hp0
  have hmod : p ^ (l - 1) % l = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).1 h1
    rw [Nat.ModEq] at this
    rw [this]; exact Nat.mod_eq_of_lt hl.one_lt
  refine ⟨l - 1, by have := hl.two_le; omega, ?_⟩
  rw [pow_eq_pow_mod _ hx, hmod, pow_one]

theorem valuation_eq_one_of_mem_kO (w : ValuationSubring Om) {x : Om} (hx : x ∈ kO Om p) (hx0 : x ≠ 0) :
    w.valuation x = 1 := by
  obtain ⟨n, hn, h⟩ := hx
  have hp : 2 ≤ p ^ n := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  refine resLocA_val_one w (m := p ^ n - 1) (by omega) ?_
  have : x ^ (p ^ n - 1) * x = 1 * x := by
    rw [← pow_succ, show p ^ n - 1 + 1 = p ^ n by omega, h, one_mul]
  exact mul_right_cancel₀ hx0 this

theorem resLocB_fix [CharP Om p] (w : ValuationSubring Om) (σ : Om ≃ₐ[K] Om) (hσ : InO σ w)
    {r : Om} (hr : w.valuation r = 1) (hξ : σ r / r ∈ kO Om p) : σ r = r := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  set ξ := σ r / r with hξdef
  have hσr : σ r = ξ * r := by rw [hξdef]; field_simp
  by_contra hne
  have hξ1 : ξ - 1 ≠ 0 := by
    intro h; apply hne; rw [hσr, sub_eq_zero.1 h, one_mul]
  have hk : ξ - 1 ∈ kO Om p := by
    obtain ⟨n, hn, h⟩ := hξ
    exact ⟨n, hn, by rw [sub_pow_char_pow, h, one_pow]⟩
  have hrw : r ∈ w := (w.valuation_le_one_iff r).1 (le_of_eq hr)
  have hlt := hσ.2 r hrw
  have : σ r - r = (ξ - 1) * r := by rw [hσr]; ring
  rw [this, map_mul, valuation_eq_one_of_mem_kO w hk hξ1, hr, one_mul] at hlt
  exact lt_irrefl _ hlt

theorem resLocB_val_one_of_mem (w : ValuationSubring Om) {x : Om} (hx0 : x ≠ 0) (h1 : x ∈ w)
    (h2 : x⁻¹ ∈ w) : w.valuation x = 1 := by
  have a1 : w.valuation x ≤ 1 := (w.valuation_le_one_iff x).2 h1
  have a2 : w.valuation x⁻¹ ≤ 1 := (w.valuation_le_one_iff _).2 h2
  have hprod : w.valuation x * w.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
  by_contra hne
  have hlt : w.valuation x < 1 := lt_of_le_of_ne a1 hne
  have : w.valuation x * w.valuation x⁻¹ < 1 := mul_lt_one_of_lt_of_le hlt a2
  rw [hprod] at this
  exact lt_irrefl _ this

theorem resLocB_fix_adjoin (g : Om ≃ₐ[K] Om) (T : Set Om) (hT : ∀ z ∈ T, g z = z) :
    ∀ x ∈ IntermediateField.adjoin K T, g x = x := by
  have hle : IntermediateField.adjoin K T ≤
      IntermediateField.fixedField (Subgroup.zpowers g) := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    have hs : g ∈ MulAction.stabilizer (Om ≃ₐ[K] Om) z := by
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact hT z hz
    have := (Subgroup.zpowers_le.2 hs) hf
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this
    exact this
  intro x hx
  exact ((IntermediateField.mem_fixedField_iff _ x).1 (hle hx)) g (Subgroup.mem_zpowers g)

end LocB

end LFunctionModPrime
end G
end PadicSections
