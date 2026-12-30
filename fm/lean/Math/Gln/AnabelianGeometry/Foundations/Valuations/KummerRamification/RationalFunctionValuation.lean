import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

open Polynomial

variable {k' F : Type} [Field k'] [Field F] [Algebra k' F]

theorem valuation_constant_eq_one₂ (W : ValuationSubring F) (hk : ∀ c : k', algebraMap k' F c ∈ W) {c : k'}
    (hc : c ≠ 0) : W.valuation (algebraMap k' F c) = 1 := by
  have h1 := hk c
  have h2 := hk c⁻¹
  rw [map_inv₀] at h2
  have hx : algebraMap k' F c ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap k' F).injective]; exact hc
  have hu : IsUnit (⟨_, h1⟩ : W) :=
    IsUnit.of_mul_eq_one (b := (⟨_, h2⟩ : W)) (Subtype.ext (mul_inv_cancel₀ hx))
  exact (W.valuation_eq_one_iff _).1 hu

theorem aeval_mem_valuationSubring_of_constants_mem (W : ValuationSubring F) (hk : ∀ c : k', algebraMap k' F c ∈ W) {z : F}
    (hz : z ∈ W) (h : k'[X]) : aeval z h ∈ W := by
  induction h using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact hk a
  | add p q hp hq => rw [map_add]; exact W.add_mem _ _ hp hq
  | monomial n a _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X]
    exact W.mul_mem _ _ (hk a) (W.pow_mem hz _)

theorem exists_valuation_aeval_eq_pow (W : ValuationSubring F) (hk : ∀ c : k', algebraMap k' F c ∈ W) (z : F)
    (ρ : k') (hπ : W.valuation (z - algebraMap k' F ρ) < 1) (f : k'[X]) (hf : f ≠ 0) :
    ∃ m : ℕ, W.valuation (aeval z f) = W.valuation (z - algebraMap k' F ρ) ^ m := by
  obtain ⟨g, hfg, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf ρ
  refine ⟨f.rootMultiplicity ρ, ?_⟩
  have hπW : z - algebraMap k' F ρ ∈ W := (W.valuation_le_one_iff _).1 hπ.le
  have hz : z ∈ W := by
    have := W.add_mem _ _ hπW (hk ρ); rwa [sub_add_cancel] at this
  have hgρ : g.eval ρ ≠ 0 := fun h => hnd (dvd_iff_isRoot.2 h)
  obtain ⟨h, hh⟩ := X_sub_C_dvd_sub_C_eval (p := g) (a := ρ)
  have he : aeval z g = algebraMap k' F (g.eval ρ) + (z - algebraMap k' F ρ) * aeval z h := by
    have := congrArg (aeval z) hh
    simp only [map_sub, map_mul, aeval_C, aeval_X] at this
    rw [← this]; ring
  have hg1 : W.valuation (aeval z g) = 1 := by
    rw [he, Valuation.map_add_eq_of_lt_left, valuation_constant_eq_one₂ W hk hgρ]
    rw [valuation_constant_eq_one₂ W hk hgρ, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2
      (aeval_mem_valuationSubring_of_constants_mem W hk hz h))) hπ
  conv_lhs => rw [hfg]
  rw [map_mul, map_pow, map_mul, hg1, mul_one, map_pow, map_sub, aeval_X, aeval_C]

theorem exists_valuation_eq_valuation_sub_zpow₂ (W : ValuationSubring F) (hk : ∀ c : k', algebraMap k' F c ∈ W) (z : F)
    (ρ : k') (hπ : W.valuation (z - algebraMap k' F ρ) < 1) (hne : z - algebraMap k' F ρ ≠ 0)
    (c : F) (hc : c ∈ IntermediateField.adjoin k' {z}) (hc0 : c ≠ 0) :
    ∃ m : ℤ, W.valuation c = W.valuation (z - algebraMap k' F ρ) ^ m := by
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k' c).1 hc
  have hs : aeval z s ≠ 0 := by
    intro h; apply hc0; rw [hrs, h, div_zero]
  have hr : aeval z r ≠ 0 := by
    intro h; apply hc0; rw [hrs, h, zero_div]
  have hr0 : r ≠ 0 := by rintro rfl; exact hr (map_zero _)
  have hs0 : s ≠ 0 := by rintro rfl; exact hs (map_zero _)
  obtain ⟨m1, h1⟩ := exists_valuation_aeval_eq_pow W hk z ρ hπ r hr0
  obtain ⟨m2, h2⟩ := exists_valuation_aeval_eq_pow W hk z ρ hπ s hs0
  have hπ0 : W.valuation (z - algebraMap k' F ρ) ≠ 0 := (Valuation.ne_zero_iff _).2 hne
  refine ⟨(m1 : ℤ) - m2, ?_⟩
  rw [hrs, map_div₀, h1, h2, zpow_sub₀ hπ0, zpow_natCast, zpow_natCast]

theorem valuation_root_pow_ne_valuation_of_mem_adjoin (W : ValuationSubring F) (hk : ∀ c : k', algebraMap k' F c ∈ W) (z : F)
    (ρ : k') (hπ : W.valuation (z - algebraMap k' F ρ) < 1) (hne : z - algebraMap k' F ρ ≠ 0)
    (y : F) (M : ℕ) (hy : W.valuation y ^ M = W.valuation (z - algebraMap k' F ρ)) (e : ℕ)
    (he0 : 0 < e) (heM : e < M) (c : F) (hc : c ∈ IntermediateField.adjoin k' {z})
    (hc0 : c ≠ 0) : W.valuation y ^ e ≠ W.valuation c := by
  intro h
  obtain ⟨m, hm⟩ := exists_valuation_eq_valuation_sub_zpow₂ W hk z ρ hπ hne c hc hc0
  have hπ0 : 0 < W.valuation (z - algebraMap k' F ρ) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hne)
  have h2 : W.valuation (z - algebraMap k' F ρ) ^ (e : ℤ) =
      W.valuation (z - algebraMap k' F ρ) ^ (m * M) := by
    rw [zpow_mul, ← hm, ← h, zpow_natCast, zpow_natCast, ← pow_mul, mul_comm e M, pow_mul, hy]
  have h3 : (e : ℤ) = m * M := zpow_right_injective₀ hπ0 (ne_of_lt hπ) h2
  rcases le_or_gt m 0 with hm0 | hm0
  · nlinarith
  · have : (M : ℤ) ≤ m * M := by nlinarith
    omega

end GenusZeroPrimeToP
end G
end PadicSections
