import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroups.Statement

noncomputable section

namespace PadicSections
namespace G

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem pow_prime_pow_mul_eq_self₄ {x : HE.Cl K} {n : ℕ} (h : x ^ p ^ n = x) (k : ℕ) : x ^ p ^ (n * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem sub_mem_constants {x y : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) (hy : y ∈ HE.kSet (K := K) p) :
    x - y ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, hxn⟩ := hx
  obtain ⟨n', hn', hyn⟩ := hy
  refine ⟨n * n', Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩
  have h1 := pow_prime_pow_mul_eq_self₄ hxn n'
  have h2 := pow_prime_pow_mul_eq_self₄ hyn n
  rw [Nat.mul_comm] at h2
  rw [sub_pow_char_pow, h1, h2]

theorem valuation_constant_eq_one₃ (w : ValuationSubring (HE.Cl K)) {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) (h0 : x ≠ 0) :
    w.valuation x = 1 := by
  obtain ⟨n, hn, hxn⟩ := hx
  have hpn : 1 < p ^ n := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have h1 : x ^ (p ^ n - 1) = 1 := by
    have : x ^ (p ^ n - 1) * x = 1 * x := by
      rw [← pow_succ, Nat.sub_add_cancel hpn.le, hxn, one_mul]
    exact mul_right_cancel₀ h0 this
  have h2 : w.valuation x ^ (p ^ n - 1) = 1 := by rw [← map_pow, h1, map_one]
  have hk : p ^ n - 1 ≠ 0 := by omega
  rcases lt_trichotomy (w.valuation x) 1 with h | h | h
  · exact absurd h2 (ne_of_lt (pow_lt_one₀ zero_le h hk))
  · exact h
  · exact absurd h2 (ne_of_gt (one_lt_pow₀ h hk))

theorem constants_residue_injective (w : ValuationSubring (HE.Cl K)) {x y : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p)
    (hy : y ∈ HE.kSet (K := K) p) (h : w.valuation (x - y) < 1) : x = y := by
  by_contra hne
  have := valuation_constant_eq_one₃ w (sub_mem_constants hx hy) (sub_ne_zero.2 hne)
  rw [this] at h
  exact lt_irrefl _ h

theorem mem_valuationSubring_of_mem_constants (w : ValuationSubring (HE.Cl K)) {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) : x ∈ w := by
  by_cases h0 : x = 0
  · rw [h0]; exact w.zero_mem
  · exact (ValuationSubring.valuation_le_one_iff w x).1 (valuation_constant_eq_one₃ w hx h0).le

theorem apply_mem_constants (σ : HE.GK K) {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) : σ x ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, h⟩ := hx
  exact ⟨n, hn, by rw [← map_pow, h]⟩

theorem inertia_fixes_constant {σ : HE.GK K} {w : ValuationSubring (HE.Cl K)} (hσ : HE.InertAt σ w) {x : HE.Cl K}
    (hx : x ∈ HE.kSet (K := K) p) : σ x = x :=
  constants_residue_injective w (apply_mem_constants σ hx) hx (hσ.2 x (mem_valuationSubring_of_mem_constants w hx))

theorem pow_mem_constants {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) (a : ℕ) : x ^ p ^ a ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, h⟩ := hx
  exact ⟨n, hn, by rw [← pow_mul, mul_comm, pow_mul, h]⟩

theorem frobenius_apply_constant {g : HE.GK K} {w : ValuationSubring (HE.Cl K)} {a : ℕ} (hg : HE.Fr p g w a) {x : HE.Cl K}
    (hx : x ∈ HE.kSet (K := K) p) : g x = x ^ p ^ a :=
  constants_residue_injective w (apply_mem_constants g hx) (pow_mem_constants hx a) (hg.2.2 x (mem_valuationSubring_of_mem_constants w hx))

theorem rootOfUnity_mem_constants₂ {ζ : HE.Cl K} {m : ℕ} (hm : ¬ p ∣ m) (hζ : ζ ^ m = 1) : ζ ∈ HE.kSet (K := K) p := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd (Fact.out)).2 hm
  have hmod := Nat.ModEq.pow_totient hcop
  refine ⟨Nat.totient m, Nat.totient_pos.2 (Nat.pos_of_ne_zero hm0), ?_⟩
  rw [← Nat.mod_add_div (p ^ Nat.totient m) m, pow_add, pow_mul, hζ, one_pow, mul_one, hmod]
  rcases Nat.lt_or_ge 1 m with h | h
  · rw [Nat.mod_eq_of_lt h, pow_one]
  · have : m = 1 := by omega
    subst this
    simp only [pow_one] at hζ
    simp [hζ]

end G
end PadicSections
