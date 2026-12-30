import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.Statement

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusOnConstants
open HE

theorem val_lt_one_iff {A : Type} [Field A] (W : ValuationSubring A) (a : A) :
    W.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ W := by
  by_cases ha : a = 0
  · simp [ha]
  · simp only [ha, false_or]
    rw [← W.valuation_le_one_iff, map_inv₀, not_le]
    constructor
    · intro h
      exact one_lt_inv_iff₀.mpr ⟨(W.valuation.pos_iff).mpr ha, h⟩
    · intro h
      exact (one_lt_inv_iff₀.mp h).2

theorem pow_iter {A : Type} [Monoid A] (p a : ℕ) (c : A) (h : c ^ (p ^ a) = c) :
    ∀ m : ℕ, c ^ (p ^ (a * m)) = c
  | 0 => by simp
  | m + 1 => by rw [Nat.mul_succ, pow_add, pow_mul, pow_iter p a c h m, h]

variable {E : Type} [Field E] (p : ℕ) [hp : Fact p.Prime]

theorem sub_mem_kSet₃ [CharP E p] {c d : Cl E} (hc : c ∈ kSet (K := E) p) (hd : d ∈ kSet (K := E) p) :
    c - d ∈ kSet (K := E) p := by
  haveI : CharP (Cl E) p := charP_of_injective_algebraMap (algebraMap E (Cl E)).injective p
  obtain ⟨a, ha, hca⟩ := hc
  obtain ⟨b, hb, hdb⟩ := hd
  refine ⟨a * b, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [sub_pow_char_pow, pow_iter p a c hca b, mul_comm, pow_iter p b d hdb a]

theorem inv_mem_kSet {c : Cl E} (hc : c ∈ kSet (K := E) p) : c⁻¹ ∈ kSet (K := E) p := by
  obtain ⟨a, ha, hca⟩ := hc
  exact ⟨a, ha, by rw [inv_pow, hca]⟩

theorem mem_valuationSubring_of_mem_kSet (W : ValuationSubring (Cl E)) {c : Cl E} (hc : c ∈ kSet (K := E) p) : c ∈ W := by
  obtain ⟨a, ha, hca⟩ := hc
  have h2 : 1 < p ^ a := Nat.one_lt_pow (by omega) hp.out.one_lt
  have hint : IsIntegral W c := by
    refine ⟨Polynomial.X ^ (p ^ a) - Polynomial.X, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast h2)
    · simp [hca]
  have := (IsIntegrallyClosed.isIntegral_iff (R := W) (K := Cl E)).mp hint
  obtain ⟨y, hy⟩ := this
  rw [← hy]
  exact y.2

theorem map_mem_kSet₂ (g : GK E) {c : Cl E} (hc : c ∈ kSet (K := E) p) : g c ∈ kSet (K := E) p := by
  obtain ⟨a, ha, hca⟩ := hc
  exact ⟨a, ha, by rw [← map_pow, hca]⟩

theorem frConst : FrobeniusActsOnConstantsByPower := by
  intro E _ p _ _ x W n hF c hc
  haveI : CharP (Cl E) p := charP_of_injective_algebraMap (algebraMap E (Cl E)).injective p
  have hcn : c ^ (p ^ n) ∈ kSet (K := E) p := by
    obtain ⟨a, ha, hca⟩ := hc
    exact ⟨a, ha, by rw [← pow_mul, mul_comm, pow_mul, hca]⟩
  have hd := sub_mem_kSet₃ p (map_mem_kSet₂ p x hc) hcn
  have hv := hF.2.2 c (mem_valuationSubring_of_mem_kSet p W hc)
  rw [val_lt_one_iff] at hv
  rcases hv with h | h
  · exact sub_eq_zero.mp h
  · exact absurd (mem_valuationSubring_of_mem_kSet p W (inv_mem_kSet p hd)) h

theorem fr_conj (x c : GK E) (W : ValuationSubring (Cl E)) (n : ℕ) (hF : Fr p x W n) :
    Fr p (c * x * c⁻¹) (W.comap (c.symm : Cl E →+* Cl E)) n := by
  obtain ⟨hn, hW, hv⟩ := hF
  refine ⟨hn, fun a => ?_, fun a ha => ?_⟩
  · simp only [ValuationSubring.mem_comap, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
    simp only [RingHom.coe_coe, AlgEquiv.symm_apply_apply]
    exact hW _
  · simp only [ValuationSubring.mem_comap, RingHom.coe_coe] at ha
    have h0 := hv _ ha
    rw [val_lt_one_iff] at h0 ⊢
    simp only [ValuationSubring.mem_comap, RingHom.coe_coe, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
    have key : c.symm (c (x (c.symm a)) - a ^ (p ^ n)) = x (c.symm a) - c.symm a ^ (p ^ n) := by
      simp [map_sub, map_pow]
    rcases h0 with h | h
    · left
      exact (map_eq_zero_iff _ c.symm.injective).mp (by rw [key, h])
    · right
      rwa [map_inv₀, key]

end FrobeniusOnConstants
end G
end PadicSections

end
