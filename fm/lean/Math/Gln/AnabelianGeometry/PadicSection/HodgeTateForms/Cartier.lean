import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open IsLocalRing

variable {O M : Type} [CommRing O] [IsLocalRing O] [AddCommGroup M]

structure IsCartierOperator (p : ℕ) (d : Derivation ℤ O O) (t : O) (φ : O →+ M) (C : M →+ M) : Prop where
  pos : 0 < p
  derivation_self : d t = 1
  surjective : Function.Surjective φ
  eq_zero_iff : ∀ {a}, φ a = 0 ↔ a ∈ maximalIdeal O
  apply_eq : ∀ f h, C (φ (f ^ p * h ^ (p - 1) * d h)) = φ (f * d h)
  apply_eq_zero_iff : ∀ {ω}, C ω = 0 ↔ ∃ h, ω = φ (d h)

namespace IsCartierOperator
variable {p : ℕ} {d : Derivation ℤ O O} {t : O} {φ : O →+ M} {C : M →+ M}
  (hC : IsCartierOperator p d t φ C)
include hC

theorem eq_iff {a b : O} : φ a = φ b ↔ a - b ∈ maximalIdeal O := by
  rw [← hC.eq_zero_iff, map_sub, sub_eq_zero]

theorem iterate_apply_eq (m : ℕ) (f h : O) :
    C^[m] (φ (f ^ p ^ m * h ^ (p ^ m - 1) * d h)) = φ (f * d h) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : p ^ (m + 1) - 1 = (p ^ m - 1) * p + (p - 1) := by
      zify [hC.pos, pow_pos hC.pos m, pow_pos hC.pos (m + 1)]
      ring
    rw [← ih, ← hC.apply_eq (f ^ p ^ m * _), Function.iterate_succ_apply, e]
    congr 3
    ring

theorem exists_primitive (hp : (p : O) ∈ maximalIdeal O) {m : ℕ} {ω : M} (hω : C^[m] ω = 0) :
    ∃ a, ∃ H ∈ maximalIdeal O, d H = (p ^ m : ℕ) * a ∧ φ a = ω := by
  induction m generalizing ω with
  | zero => exact ⟨0, 0, zero_mem _, by simp, by simpa using hω.symm⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply', hC.apply_eq_zero_iff] at hω
    obtain ⟨h, hh⟩ := hω
    obtain ⟨a, H, -, hH, ha⟩ := ih (ω := ω - φ (h ^ (p ^ m - 1) * d h)) (by
      rw [iterate_map_sub, hh, sub_eq_zero]
      simpa using (hC.iterate_apply_eq m 1 h).symm)
    refine ⟨a + h ^ (p ^ m - 1) * d h, p * (H + h ^ p ^ m), Ideal.mul_mem_right _ _ hp, ?_, by simp [ha]⟩
    simp only [Derivation.leibniz, map_add, Derivation.leibniz_pow, Derivation.map_natCast, hH,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_pow]
    ring

theorem iterate_eq_zero [IsDomain O] [CharZero O] (hp : (p : O) ∈ maximalIdeal O)
    (hasse : ∀ n : ℕ, ∀ f ∈ maximalIdeal O, ∃ f' ∈ maximalIdeal O, d^[n] f = n.factorial * f')
    {m : ℕ} {a H : O} (hH : H ∈ maximalIdeal O) (ha : d H = (p ^ m : ℕ) * a) : C^[m] (φ a) = 0 := by
  obtain ⟨b, hb⟩ := hC.surjective (C^[m] (φ a))
  obtain ⟨a', H', hH', ha', e⟩ := hC.exists_primitive hp (m := m)
    (ω := φ (a - b ^ p ^ m * t ^ (p ^ m - 1) * d t)) (by
      rw [map_sub, iterate_map_sub, hC.iterate_apply_eq, hC.derivation_self, mul_one, hb, sub_self])
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_one.2 (pow_pos hC.pos m)
  rw [hq] at ha ha'
  rw [hC.eq_iff, hq, hC.derivation_self, Nat.add_sub_cancel] at e
  rw [← hb, hC.eq_zero_iff]
  intro (hu : IsUnit b)
  obtain ⟨u, hu⟩ := hu.exists_right_inv
  have hu' : b ^ (q + 1) * u ^ (q + 1) = 1 := by rw [← mul_pow, hu, one_pow]
  obtain ⟨r, hr, key⟩ : ∃ r ∈ maximalIdeal O,
      d ((H - H') * u ^ (q + 1) - t ^ (q + 1)) = (q + 1) • r := by
    refine ⟨_, sub_mem (Ideal.mul_mem_right (u ^ q * d u) _ (sub_mem hH hH'))
      (Ideal.mul_mem_right (u ^ (q + 1)) _ e), ?_⟩
    simp only [Derivation.leibniz, map_sub, Derivation.leibniz_pow, ha, ha', hC.derivation_self,
      smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    linear_combination ((q + 1 : ℕ) * t ^ q) * hu'
  have ht (n : ℕ) : d^[n] (t ^ n) = n.factorial := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply, Derivation.leibniz_pow, iterate_map_nsmul]
      simp [hC.derivation_self, ih, Nat.factorial_succ]
  obtain ⟨x, hx, ex⟩ := hasse (q + 1) _ (Ideal.mul_mem_right (u ^ (q + 1)) _ (sub_mem hH hH'))
  obtain ⟨y, hy, ey⟩ := hasse q r hr
  replace key := congrArg d^[q] key
  rw [← Function.iterate_succ_apply, iterate_map_sub, iterate_map_nsmul, ex, ey, ht, nsmul_eq_mul,
    ← mul_assoc, ← Nat.cast_mul, ← Nat.factorial_succ] at key
  have h₁ : x - y = 1 :=
    mul_left_cancel₀ (Nat.cast_ne_zero.2 (q + 1).factorial_ne_zero) (by linear_combination key)
  exact sub_mem hx hy (h₁ ▸ isUnit_one)

theorem eq_zero_of_sum_eq_zero (γ : O →+* O) (hγ : ∀ f ∈ maximalIdeal O, γ f ∈ maximalIdeal O)
    (chain : ∀ f, γ (d f) * d (γ t) = d (γ f)) {S : Set M} (hS : ∀ ω ∈ S, C ω ∈ S)
    (ho : ∀ f, φ (d f) ∈ S → φ (d (γ f)) = φ (d f)) {l m : ℕ} (hl : (l : O) ∉ maximalIdeal O) (a : ℕ → O)
    (ha : ∀ i, φ (a (i + 1)) = φ (γ (a i) * d (γ t))) (hsum : ∑ i ∈ Finset.range l, φ (a i) = 0)
    (haS : φ (a 0) ∈ S) (hm : C^[m] (φ (a 0)) = 0) : φ (a 0) = 0 := by
  have congr {x y : O} (h : φ x = φ y) : φ (γ x * d (γ t)) = φ (γ y * d (γ t)) := by
    rw [hC.eq_iff, ← sub_mul, ← map_sub]
    exact Ideal.mul_mem_right _ _ (hγ _ (hC.eq_iff.1 h))
  have comm {x y : O} (h : φ y = C (φ x)) : C (φ (γ x * d (γ t))) = φ (γ y * d (γ t)) := by
    obtain ⟨f, hf⟩ := (hC.apply_eq_zero_iff (ω := φ x - φ (y ^ p * t ^ (p - 1) * d t))).1 (by
      rw [map_sub, hC.apply_eq, hC.derivation_self, mul_one, h, sub_self])
    rw [sub_eq_iff_eq_add, ← map_add, hC.derivation_self, mul_one] at hf
    rw [congr hf, map_add, add_mul, chain, map_add, map_add, hC.apply_eq_zero_iff.2 ⟨_, rfl⟩, zero_add,
      map_mul γ, map_pow, map_pow, hC.apply_eq]
  induction m generalizing a with
  | zero => exact hm
  | succ m ih =>
    choose b hb using fun i => hC.surjective (C (φ (a i)))
    have h₀ := ih b (fun i => by rw [hb, ha, comm (hb i)])
      (by simp only [hb]; rw [← map_sum, hsum, map_zero]) (hb 0 ▸ hS _ haS) (hb 0 ▸ hm)
    obtain ⟨f, hf⟩ := hC.apply_eq_zero_iff.1 (hb 0 ▸ h₀)
    have all (i : ℕ) : φ (a i) = φ (d f) := by
      induction i with
      | zero => exact hf
      | succ i ih => rw [ha, congr ih, chain, ho f (hf ▸ haS)]
    simp only [all, Finset.sum_const, Finset.card_range] at hsum
    rw [← map_nsmul, nsmul_eq_mul, hC.eq_zero_iff] at hsum
    exact hf.trans (hC.eq_zero_iff.2 ((Ideal.IsPrime.mem_or_mem inferInstance hsum).resolve_left hl))

end IsCartierOperator

end MainClauses.AnabelianReciprocity.PadicSection.Forms
