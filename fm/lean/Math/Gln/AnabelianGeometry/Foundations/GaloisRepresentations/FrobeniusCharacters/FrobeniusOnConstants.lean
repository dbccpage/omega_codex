import Gln.AnabelianGeometry.Foundations.Assembly.Reconstruction.Main

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable {K : Type} [Field K]

theorem charP_algClosure_of_algebra {ka : Type} [Field ka] [Algebra ka K] (p : ℕ) [CharP ka p] :
    CharP (Cl K) p := by
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  exact charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p

theorem pow_pow_eq_self_of_pow_eq_self₄ {R : Type} [Monoid R] {q : ℕ} {x : R} (h : x ^ q = x) :
    ∀ k, x ^ (q ^ k) = x
  | 0 => by simp
  | k + 1 => by rw [pow_succ, pow_mul, pow_pow_eq_self_of_pow_eq_self₄ h k, h]

theorem pow_pow_mul_eq_self_of_pow_pow_eq_self {R : Type} [Monoid R] {p N : ℕ} {x : R} (h : x ^ (p ^ N) = x) (k : ℕ) :
    x ^ (p ^ (N * k)) = x := by
  rw [pow_mul]; exact pow_pow_eq_self_of_pow_eq_self₄ h k

variable (p : ℕ) [Fact p.Prime] [CharP (Cl K) p]

theorem constants_closed_add_mul {x y : Cl K} (hx : x ∈ kSet (K := K) p) (hy : y ∈ kSet (K := K) p) :
    x + y ∈ kSet (K := K) p ∧ x * y ∈ kSet (K := K) p ∧ x - y ∈ kSet (K := K) p := by
  obtain ⟨N, hN, hxN⟩ := hx
  obtain ⟨M, hM, hyM⟩ := hy
  have h1 : x ^ (p ^ (N * M)) = x := pow_pow_mul_eq_self_of_pow_pow_eq_self hxN M
  have h2 : y ^ (p ^ (N * M)) = y := by rw [mul_comm]; exact pow_pow_mul_eq_self_of_pow_pow_eq_self hyM N
  have hNM : 1 ≤ N * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨⟨N * M, hNM, ?_⟩, ⟨N * M, hNM, ?_⟩, ⟨N * M, hNM, ?_⟩⟩
  · rw [add_pow_char_pow, h1, h2]
  · rw [mul_pow, h1, h2]
  · rw [sub_pow_char_pow, h1, h2]

end HE
end G
end PadicSections

namespace PadicSections
namespace G
namespace HE

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (Cl K) p]

theorem valuation_of_mem_kSet (u : ValuationSubring (Cl K)) {x : Cl K} (hx : x ∈ kSet (K := K) p)
    (h0 : x ≠ 0) : u.valuation x = 1 := by
  obtain ⟨N, hN, hxN⟩ := hx
  have hp1 : 1 < p ^ N := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have hk : x ^ (p ^ N - 1) = 1 := by
    have : x ^ (p ^ N - 1) * x = 1 * x := by
      rw [← pow_succ, Nat.sub_add_cancel hp1.le, hxN, one_mul]
    exact mul_right_cancel₀ h0 this
  have hv : u.valuation x ^ (p ^ N - 1) = 1 := by rw [← map_pow, hk, map_one]
  have hne : p ^ N - 1 ≠ 0 := by omega
  rcases lt_trichotomy (u.valuation x) 1 with h | h | h
  · exact absurd hv (ne_of_lt (pow_lt_one₀ zero_le' h hne))
  · exact h
  · exact absurd hv (ne_of_gt (one_lt_pow₀ h hne))

theorem mem_valuationSubring_of_mem_kSet₂ (u : ValuationSubring (Cl K)) {x : Cl K} (hx : x ∈ kSet (K := K) p) :
    x ∈ u := by
  by_cases h0 : x = 0
  · rw [h0]; exact u.zero_mem
  · rw [← u.valuation_le_one_iff, valuation_of_mem_kSet p u hx h0]

theorem galois_apply_of_mem_kSet₃ (g : GK K) {x : Cl K} (hx : x ∈ kSet (K := K) p) : g x ∈ kSet (K := K) p := by
  obtain ⟨N, hN, hxN⟩ := hx
  exact ⟨N, hN, by rw [← map_pow, hxN]⟩

theorem pow_of_mem_kSet {x : Cl K} (hx : x ∈ kSet (K := K) p) (n : ℕ) :
    x ^ n ∈ kSet (K := K) p := by
  obtain ⟨N, hN, hxN⟩ := hx
  exact ⟨N, hN, by rw [← pow_mul, mul_comm, pow_mul, hxN]⟩

theorem frobenius_eq_pow_on_kSet {g : GK K} {u : ValuationSubring (Cl K)} {n : ℕ} (hF : Fr p g u n)
    {x : Cl K} (hx : x ∈ kSet (K := K) p) : g x = x ^ (p ^ n) := by
  have hy : g x - x ^ (p ^ n) ∈ kSet (K := K) p :=
    (constants_closed_add_mul p (galois_apply_of_mem_kSet₃ p g hx) (pow_of_mem_kSet p hx _)).2.2
  have hv := hF.2.2 x (mem_valuationSubring_of_mem_kSet₂ p u hx)
  by_contra hne
  rw [valuation_of_mem_kSet p u hy (sub_ne_zero.mpr hne)] at hv
  exact lt_irrefl _ hv

end HE
end G
end PadicSections
