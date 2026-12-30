import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

def FiniteValuationsAbove : Prop :=
  ∀ (L M : Type) [Field L] [Field M] [Algebra L M], FiniteDimensional L M →
    ∀ v : ValuationSubring L, {w : ValuationSubring M | w.comap (algebraMap L M) = v}.Finite

theorem mem_of_pow_eq_self_of_two_le {M : Type} [Field M] (w : ValuationSubring M) (a : M) (N : ℕ)
    (hN : 2 ≤ N) (ha : a ^ N = a) : a ∈ w := by
  by_cases h0 : a = 0
  · rw [h0]; exact w.zero_mem
  have h1 : a ^ (N - 1) = 1 := by
    have : a * a ^ (N - 1) = a * 1 := by
      rw [mul_one, ← pow_succ', Nat.sub_add_cancel (by omega), ha]
    exact mul_left_cancel₀ h0 this
  rw [← w.valuation_le_one_iff]
  by_contra h
  push Not at h
  have h2 : 1 < w.valuation a ^ (N - 1) := one_lt_pow₀ h (by omega)
  rw [← map_pow, h1, map_one] at h2
  exact lt_irrefl _ h2

theorem val_lt_of_root {M : Type} [Field M] (w : ValuationSubring M) (R : Polynomial M)
    (hc : ∀ i, R.coeff i ∈ w) (z a : M) (hz : z ∈ w) (ha : a ∈ w) (hR : R.eval a = 0)
    (hza : w.valuation (z - a) < 1) : w.valuation (R.eval z) < 1 := by
  have hsub : (R.coeffs : Set M) ⊆ w.toSubring := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx
    exact hc i
  set Rw := R.toSubring w.toSubring hsub
  have hmap : Rw.map w.toSubring.subtype = R := Polynomial.map_toSubring _ _ hsub
  have he : ∀ x : w.toSubring, R.eval (x : M) = ((Rw.eval x : w.toSubring) : M) := by
    intro x
    rw [← hmap, Polynomial.eval_map]
    show _ = w.toSubring.subtype (Rw.eval₂ (RingHom.id _) x)
    rw [Polynomial.hom_eval₂]
    rfl
  obtain ⟨c, hc'⟩ := Polynomial.sub_dvd_eval_sub (⟨z, hz⟩ : w.toSubring) ⟨a, ha⟩ Rw
  have hRa : Rw.eval (⟨a, ha⟩ : w.toSubring) = 0 := by
    apply Subtype.val_injective
    rw [← he]
    exact hR
  rw [hRa, sub_zero] at hc'
  have hz' : R.eval z = (z - a) * (c : M) := by
    have := he ⟨z, hz⟩
    rw [this, hc']
    rfl
  rw [hz', map_mul]
  have hcv : w.valuation (c : M) ≤ 1 := (w.valuation_le_one_iff _).2 c.2
  exact lt_of_le_of_lt (mul_le_of_le_one_right' hcv) hza

theorem exists_root_valuation_sub_lt_one₂ {M : Type} [Field M] (w : ValuationSubring M) (R : Polynomial M)
    (hs : R.Splits) (hlc : w.valuation R.leadingCoeff = 1) (hroots : ∀ a ∈ R.roots, a ∈ w)
    (z : M) (hz : z ∈ w) (hRz : w.valuation (R.eval z) < 1) :
    ∃ a ∈ R.roots, w.valuation (z - a) < 1 := by
  rw [hs.eval_eq_prod_roots, map_mul, hlc, one_mul, map_multiset_prod, Multiset.map_map] at hRz
  by_contra h
  push Not at h
  have : (R.roots.map (⇑w.valuation ∘ fun x => z - x)).prod = 1 := by
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
    exact le_antisymm ((w.valuation_le_one_iff _).2 (w.sub_mem hz (hroots a ha))) (h a ha)
  rw [this] at hRz
  exact lt_irrefl _ hRz

end KummerReductionSourceData
end G
end PadicSections
