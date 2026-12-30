import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.RamifiedCharacters

noncomputable section

namespace PadicSections
namespace G

def CharacterHasKummerGenerator : Prop :=
  ∀ (p : ℕ) (E : Type) [Field E] (ψ : HE.GK E → HE.Cl E),
    (∀ g h, IsTrivialOnConstants p g → IsTrivialOnConstants p h → ψ (g * h) = ψ g * ψ h) →
    (∀ g, IsTrivialOnConstants p g → ψ g ≠ 0) →
    (∃ N : Subgroup (HE.GK E), IsOpen (N : Set (HE.GK E)) ∧ ∀ g ∈ N, ψ g = 1) →
    ∃ v : HE.Cl E, v ≠ 0 ∧ ∀ g, IsTrivialOnConstants p g → g v = ψ g * v

def DecompositionPreservesValuation : Prop :=
  ∀ (E : Type) [Field E] (s : ValuationSubring (HE.Cl E)) (g : HE.GK E),
    (∀ a, g a ∈ s ↔ a ∈ s) → ∀ a, s.valuation (g a) = s.valuation a

theorem galois_apply_of_mem_kSet {E : Type} [Field E] (p : ℕ) (g : HE.GK E) {c : HE.Cl E}
    (hc : c ∈ HE.kSet (K := E) p) : g c ∈ HE.kSet (K := E) p := by
  obtain ⟨n, hn, h⟩ := hc
  exact ⟨n, hn, by rw [← map_pow, h]⟩

theorem isTrivialOnConstants_mul {E : Type} [Field E] (p : ℕ) (g h : HE.GK E)
    (hg : IsTrivialOnConstants p g) (hh : IsTrivialOnConstants p h) : IsTrivialOnConstants p (g * h) := by
  intro c hc
  show g (h c) = c
  rw [hh c hc, hg c hc]

theorem isTrivialOnConstants_conj {E : Type} [Field E] (p : ℕ) (g t : HE.GK E)
    (ht : IsTrivialOnConstants p t) : IsTrivialOnConstants p (g * t * g⁻¹) := by
  intro c hc
  have h1 := ht _ (galois_apply_of_mem_kSet p g⁻¹ hc)
  show g (t (g⁻¹ c)) = c
  rw [h1, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem eq_one_of_pow_eq_one_linearOrdered {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a : Γ) (n : ℕ)
    (hn : n ≠ 0) (h : a ^ n = 1) : a = 1 := by
  rcases lt_trichotomy a 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 hn))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 hn))

theorem valuation_natCast_eq_one_of_not_dvd₃ (p : ℕ) [Fact p.Prime] {C : Type} [Field C] [CharP C p]
    (s : ValuationSubring C) (r : ℕ) (hpr : ¬ p ∣ r) : s.valuation (r : C) = 1 := by
  have hr0 : (r : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hm : ((r * ((r : ZMod p)⁻¹).val : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hr0, Nat.cast_one]
  have hC : ((r * ((r : ZMod p)⁻¹).val : ℕ) : C) = 1 := by
    have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hm
    rw [← Nat.cast_one (R := C)]
    exact (CharP.natCast_eq_natCast C p).mpr h2
  have h1 : s.valuation (r : C) ≤ 1 := (s.valuation_le_one_iff _).mpr (natCast_mem s r)
  have h2 : s.valuation (((r : ZMod p)⁻¹).val : C) ≤ 1 :=
    (s.valuation_le_one_iff _).mpr (natCast_mem s _)
  have h3 : s.valuation (r : C) * s.valuation (((r : ZMod p)⁻¹).val : C) = 1 := by
    rw [← map_mul, ← Nat.cast_mul, hC, map_one]
  refine le_antisymm h1 ?_
  calc (1 : s.ValueGroup) = _ := h3.symm
    _ ≤ s.valuation (r : C) * 1 := mul_le_mul_right h2 _
    _ = _ := mul_one _

theorem eq_one_of_pow_prime_eq_one_of_valuation_sub_lt_one (p : ℕ) [Fact p.Prime] {C : Type} [Field C] [CharP C p]
    (s : ValuationSubring C) (r : ℕ) (hr : r.Prime) (hrp : r ≠ p) (η : C) (hη : η ^ r = 1)
    (hv : s.valuation (η - 1) < 1) : η = 1 := by
  by_contra hne
  have hpr : ¬ p ∣ r := fun h => hrp ((Nat.prime_dvd_prime_iff_eq (Fact.out) hr).mp h).symm
  have hηs : η ∈ s := by
    have h1 : η - 1 ∈ s := (s.valuation_le_one_iff _).mp hv.le
    simpa using add_mem h1 (one_mem s)
  have hsum : ∑ i ∈ Finset.range r, η ^ i = 0 := by
    have h1 := geom_sum_mul η r
    rw [hη, sub_self] at h1
    exact (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hne)
  have hr_eq : (r : C) = ∑ i ∈ Finset.range r, (1 - η ^ i) := by
    rw [Finset.sum_sub_distrib, hsum, sub_zero]; simp
  have hlt : s.valuation (r : C) < 1 := by
    rw [hr_eq]
    refine Valuation.map_sum_lt _ one_ne_zero (fun i _ => ?_)
    have e : 1 - η ^ i = -((∑ j ∈ Finset.range i, η ^ j) * (η - 1)) := by
      rw [geom_sum_mul]; ring
    rw [e, Valuation.map_neg, Valuation.map_mul]
    have hs1 : s.valuation (∑ j ∈ Finset.range i, η ^ j) ≤ 1 :=
      (s.valuation_le_one_iff _).mpr (sum_mem fun j _ => pow_mem hηs j)
    calc _ ≤ 1 * s.valuation (η - 1) := mul_le_mul_left hs1 _
      _ < 1 := by rw [one_mul]; exact hv
  exact absurd (valuation_natCast_eq_one_of_not_dvd₃ p s r hpr) (ne_of_lt hlt)

theorem valuation_eq_one_of_pow_eq_one₁₁ {C : Type} [Field C] (s : ValuationSubring C) (r : ℕ)
    (hr : r ≠ 0) (z : C) (hz : z ^ r = 1) : s.valuation z = 1 :=
  eq_one_of_pow_eq_one_linearOrdered _ r hr (by rw [← map_pow, hz, map_one])

end G
end PadicSections
