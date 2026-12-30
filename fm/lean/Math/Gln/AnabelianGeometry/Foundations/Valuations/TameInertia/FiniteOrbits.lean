import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroups.Statement

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem pow_pow_mul_eq_self_of_base {Q : ℕ} {x : HE.Cl K} {k : ℕ} (h : x ^ Q ^ k = x) (s : ℕ) : x ^ Q ^ (k * s) = x := by
  induction s with
  | zero => simp
  | succ s ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem eq_of_pow_prime_pow_pow_eq (a b : ℕ) {x y : HE.Cl K} (h : x ^ (p ^ a) ^ b = y ^ (p ^ a) ^ b) : x = y := by
  have h2 : (x - y) ^ p ^ (a * b) = 0 := by
    rw [sub_pow_char_pow, pow_mul, h, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.1 h2)

theorem exists_apply_eq_frobenius_pow (σ : HE.GK K) (a : ℕ) (hσ : ∀ x : HE.Cl K, x ^ p ^ a = x → σ x = x) {ζ : HE.Cl K} {k : ℕ}
    (hk : 1 ≤ k) (hζ : ζ ^ (p ^ a) ^ k = ζ) : ∃ i : ℕ, σ ζ = ζ ^ (p ^ a) ^ i := by
  set f : ℕ → (HE.Cl K)[X] := fun i => X - C (ζ ^ (p ^ a) ^ i) with hf
  set P : (HE.Cl K)[X] := ∏ i ∈ Finset.range k, f i with hP
  set φ : HE.Cl K →+* HE.Cl K := iterateFrobenius (HE.Cl K) p a with hφ
  have hφx : ∀ x, φ x = x ^ p ^ a := fun x => iterateFrobenius_def (R := HE.Cl K) p a x
  have hmapf : ∀ i, (f i).map φ = f (i + 1) := by
    intro i
    simp only [hf, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hφx]
    rw [← pow_mul, ← pow_succ]
  have hfk : f k = f 0 := by simp only [hf, hζ, pow_zero, pow_one]
  have hPmap : P.map φ = P := by
    rw [hP, Polynomial.map_prod]
    simp only [hmapf]
    have e1 := Finset.prod_range_succ' f k
    have e2 := Finset.prod_range_succ f k
    rw [hfk] at e2
    have hne : f 0 ≠ 0 := X_sub_C_ne_zero _
    exact mul_right_cancel₀ hne (e1.symm.trans e2)
  have hcoef : ∀ n, σ (P.coeff n) = P.coeff n := by
    intro n
    apply hσ
    rw [← hφx, ← Polynomial.coeff_map, hPmap]
  have hPσ : P.map (σ : HE.Cl K →+* HE.Cl K) = P := by
    ext n
    rw [Polynomial.coeff_map]
    exact hcoef n
  have hev : P.eval ζ = 0 := by
    rw [hP, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (i := 0) (Finset.mem_range.2 hk)
    simp [hf]
  have hev2 : P.eval (σ ζ) = 0 := by
    have : (P.map (σ : HE.Cl K →+* HE.Cl K)).eval ((σ : HE.Cl K →+* HE.Cl K) ζ) = 0 := by
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hev, map_zero]
    rw [hPσ] at this
    exact this
  rw [hP, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hev2
  obtain ⟨i, -, hi⟩ := hev2
  refine ⟨i, ?_⟩
  simpa [hf, sub_eq_zero] using hi

theorem exists_finiteField_generator (a : ℕ) (ha : 1 ≤ a) {k : ℕ} (hk : 1 ≤ k) : ∃ ζ : HE.Cl K, ζ ^ (p ^ a) ^ k = ζ ∧
    (∀ x : HE.Cl K, x ^ (p ^ a) ^ k = x → x = 0 ∨ ∃ e : ℕ, x = ζ ^ e) ∧ ∀ d : ℕ, ζ ^ (p ^ a) ^ d = ζ → k ∣ d := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hq : 1 < p ^ a := Nat.one_lt_pow (by omega) hp
  have hqk : 1 < (p ^ a) ^ k := Nat.one_lt_pow (by omega) hq
  set N := (p ^ a) ^ k - 1 with hN
  have hN1 : (p ^ a) ^ k = N + 1 := by omega
  have hNz : NeZero (N : HE.Cl K) := by
    refine ⟨fun h => ?_⟩
    have hc : ((N + 1 : ℕ) : HE.Cl K) = 0 := by
      rw [← hN1, Nat.cast_pow, Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by omega), zero_pow (by omega)]
    rw [Nat.cast_add, h, zero_add, Nat.cast_one] at hc
    exact one_ne_zero hc
  haveI : NeZero N := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (HE.Cl K) N
  have hζk : ζ ^ (p ^ a) ^ k = ζ := by rw [hN1, pow_succ, hζ.pow_eq_one, one_mul]
  refine ⟨ζ, hζk, ?_, ?_⟩
  · intro x hx
    by_cases h0 : x = 0
    · exact Or.inl h0
    right
    have : x ^ N = 1 := by
      have h1 : x ^ N * x = 1 * x := by rw [← pow_succ, ← hN1, hx, one_mul]
      exact mul_right_cancel₀ h0 h1
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one this
    exact ⟨i, hi.symm⟩
  · intro d hd
    have hdk : ζ ^ (p ^ a) ^ (d % k) = ζ := by
      have e : ζ ^ (p ^ a) ^ d = (ζ ^ (p ^ a) ^ (k * (d / k))) ^ (p ^ a) ^ (d % k) := by
        rw [← pow_mul ζ, ← pow_add (p ^ a), Nat.div_add_mod]
      rw [pow_pow_mul_eq_self_of_base hζk] at e
      rw [← e, hd]
    have hζ0 : ζ ≠ 0 := hζ.ne_zero (by
      intro h0; rw [h0, Nat.cast_zero] at hNz; exact hNz.out rfl)
    have hr : ζ ^ ((p ^ a) ^ (d % k) - 1) = 1 := by
      have hpos : 1 ≤ (p ^ a) ^ (d % k) := Nat.one_le_pow _ _ (by omega)
      have h1 : ζ ^ ((p ^ a) ^ (d % k) - 1) * ζ = 1 * ζ := by
        rw [← pow_succ, Nat.sub_add_cancel hpos, hdk, one_mul]
      exact mul_right_cancel₀ hζ0 h1
    have hdvd := hζ.dvd_of_pow_eq_one _ hr
    have hlt : (p ^ a) ^ (d % k) < (p ^ a) ^ k := Nat.pow_lt_pow_right hq (Nat.mod_lt _ (by omega))
    have h0 : (p ^ a) ^ (d % k) - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    have h1 : (p ^ a) ^ (d % k) = 1 := by
      have := Nat.one_le_pow (d % k) (p ^ a) (by omega); omega
    rcases (Nat.pow_eq_one.1 h1) with h | h
    · omega
    · exact Nat.dvd_of_mod_eq_zero h

theorem exists_forall_apply_eq_frobenius_pow (σ : HE.GK K) (a : ℕ) (ha : 1 ≤ a) (hσ : ∀ x : HE.Cl K, x ^ p ^ a = x → σ x = x) {k : ℕ}
    (hk : 1 ≤ k) : ∃ i : ℕ, ∀ x : HE.Cl K, x ^ (p ^ a) ^ k = x → σ x = x ^ (p ^ a) ^ i := by
  obtain ⟨ζ, hζk, hgen, -⟩ := exists_finiteField_generator (K := K) (p := p) a ha hk
  obtain ⟨i, hi⟩ := exists_apply_eq_frobenius_pow σ a hσ hk hζk
  refine ⟨i, fun x hx => ?_⟩
  rcases hgen x hx with h0 | ⟨e, rfl⟩
  · subst h0
    rw [map_zero, zero_pow (pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))]
  · rw [map_pow, hi, ← pow_mul ζ, ← pow_mul ζ, mul_comm]

theorem dvd_sub_of_frobenius_pow_eq {a k : ℕ} {ζ : HE.Cl K} (hdiv : ∀ d, ζ ^ (p ^ a) ^ d = ζ → k ∣ d) {c c' : ℕ}
    (h : ζ ^ (p ^ a) ^ c = ζ ^ (p ^ a) ^ c') : (k : ℤ) ∣ (c : ℤ) - c' := by
  rcases le_total c' c with hc | hc
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
    have h2 : (ζ ^ (p ^ a) ^ d) ^ (p ^ a) ^ c' = ζ ^ (p ^ a) ^ c' := by
      rw [← pow_mul, ← pow_add, add_comm]; exact h
    have := hdiv d (eq_of_pow_prime_pow_pow_eq a c' h2)
    push_cast
    simpa using (Int.natCast_dvd_natCast.2 this)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
    have h2 : (ζ ^ (p ^ a) ^ d) ^ (p ^ a) ^ c = ζ ^ (p ^ a) ^ c := by
      rw [← pow_mul, ← pow_add, add_comm]; exact h.symm
    have := hdiv d (eq_of_pow_prime_pow_pow_eq a c h2)
    push_cast
    simpa using (Int.natCast_dvd_natCast.2 this)

theorem exists_pos_pow_apply_eq_self (g : HE.GK K) (x : HE.Cl K) : ∃ k : ℕ, 1 ≤ k ∧ (g ^ k) x = x := by
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hf0 : minpoly K x ≠ 0 := minpoly.ne_zero hint
  let φ : ℕ → ((minpoly K x).rootSet (HE.Cl K)) := fun n => ⟨(g ^ n) x, by
    rw [Polynomial.mem_rootSet]
    refine ⟨hf0, ?_⟩
    rw [show (g ^ n) x = (g ^ n).toAlgHom x from rfl, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite φ
  have he' : (g ^ i) x = (g ^ j) x := congrArg Subtype.val he
  rcases lt_or_gt_of_ne hij with h | h
  · refine ⟨j - i, by omega, ?_⟩
    have e : (g ^ j) x = (g ^ i) ((g ^ (j - i)) x) := by
      rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le]
    rw [e] at he'
    exact ((g ^ i).injective he').symm
  · refine ⟨i - j, by omega, ?_⟩
    have e : (g ^ i) x = (g ^ j) ((g ^ (i - j)) x) := by
      rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le]
    rw [e] at he'
    exact (g ^ j).injective he'

end G
end PadicSections
