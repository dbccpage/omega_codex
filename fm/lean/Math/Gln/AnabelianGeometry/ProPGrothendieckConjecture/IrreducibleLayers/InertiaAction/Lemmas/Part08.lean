import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions

noncomputable section
namespace ProPGrothendieck.IR.J2
open Polynomial
theorem one_add_mul_pow_prime_pow_mul_sub_one {A : Type} [CommRing A] {p : ℕ} (hp : p.Prime) (h : p ≠ 2) (t : A) (a e : ℕ) : ∃ s, (1 + p * t) ^ (p ^ a * e) - 1 = p ^ (a + 1) * s ∧ (p : A) ∣ s - e * t := by
  have h1 : ∃ q, (1 + p * t) ^ e = 1 + p * (e * t + p * q) := by
    induction e with
    | zero => exact ⟨0, by simp⟩
    | succ e i =>
      obtain ⟨q, i⟩ := i
      exact ⟨q + t * (e * t + p * q), by rw [pow_succ, i]; push_cast; ring⟩
  obtain ⟨q, h1⟩ := h1
  obtain ⟨y, h2⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (u := (p : A)) (v := p) hp dvd_rfl
    ((show (p : A) * p * p = p ^ 3 by ring) ▸ pow_dvd_pow _ (by have := hp.two_le; omega)) (e * t + p * q) a
  exact ⟨e * t + p * q + p * y, by rw [mul_comm _ e, pow_mul, h1, h2]; ring, q + y, by ring⟩
theorem exists_pow_one_add_mul_ne_one {K : Type} [Monoid K] {β : K} (h : β ≠ 1) : ∃ d ≠ 0, ∀ j, β ^ (1 + d * j) ≠ 1 := by
  by_cases o : orderOf β = 0
  · exact ⟨1, one_ne_zero, fun j => orderOf_eq_zero_iff'.1 o _ (by omega)⟩
  · exact ⟨_, o, fun j => by rwa [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one, pow_one]⟩
theorem polynomialMomentStatement_holds : PolynomialMomentStatement := by
  intro p hp Y f β R h2 hβ hf hR h0
  have np : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have i1 := inv_lt_one_of_one_lt₀ p1
  have lim : ∀ x : ℂ_[p], (∀ n : ℕ, ‖x‖ ≤ (p : ℝ)⁻¹ ^ n) → x = 0 := fun x o =>
    norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) i1) o)
  obtain ⟨d, d0, hd⟩ := exists_pow_one_add_mul_ne_one hβ
  obtain ⟨a, e, he, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd d0 p hp.out.ne_one
  have ne : ‖(e : ℂ_[p])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 he)
  obtain ⟨φ, hφ⟩ : ∃ φ : ℤ[X] →+* ℂ_[p][X], φ X = C (p : ℂ_[p])⁻¹ * (X - 1) := ⟨eval₂RingHom (Int.castRingHom _) (C (p : ℂ_[p])⁻¹ * (X - 1)), eval₂_X _ _⟩
  have hx : φ (1 + (p : ℤ[X]) * X) = X := by
    rw [map_add, map_mul, hφ, map_one, map_natCast, ← mul_assoc, ← C_eq_natCast, ← C_mul, mul_inv_cancel₀ p0]
    simp
  have sc : ∀ (c : ℤ) Q, R (X * φ (c * Q)) = c * R (X * φ Q) := fun c Q => by
    rw [← zsmul_eq_mul, map_zsmul, mul_smul_comm, map_zsmul, zsmul_eq_mul]
  have sn : ∀ (c k : ℕ) Q, R (X * φ (c ^ k * Q)) = c ^ k * R (X * φ Q) := fun c k Q => by simpa using sc (c ^ k) Q
  have all : ∀ b, (∀ k, ‖R (X * φ (X ^ k))‖ ≤ b) → ∀ Q, ‖R (X * φ Q)‖ ≤ b := fun b o Q => by
    induction Q using Polynomial.induction_on' with
    | add P Q i k =>
      rw [map_add, mul_add, map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le i k)
    | monomial k c =>
      rw [← C_mul_X_pow_eq_monomial, eq_intCast, sc, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ c)).trans (o k)
  have z : ∀ k j, R (X ^ (1 + p ^ a * e * j) * (X ^ (p ^ a * e) - 1) ^ k) = 0 := fun k => by
    induction k with
    | zero => exact fun j => by simpa using h0 _ (hd j)
    | succ k i =>
      intro j
      rw [← sub_zero 0]
      nth_rw 1 [← i (j + 1)]
      rw [← i j, ← map_sub]
      congr 1
      ring
  obtain ⟨s, s1, s2⟩ := one_add_mul_pow_prime_pow_mul_sub_one hp.out h2 (X : ℤ[X]) a e
  have zs : ∀ k, R (X * φ (s ^ k)) = 0 := fun k => by
    have := sn p ((a + 1) * k) (s ^ k)
    rw [pow_mul, ← mul_pow, ← s1, map_pow, map_sub, map_pow, hx, map_one] at this
    exact (mul_eq_zero.1 (this.symm.trans (by simpa using z k 0))).resolve_left (pow_ne_zero _ p0)
  have bd : ∀ (n : ℕ) Q, ‖R (X * φ Q)‖ ≤ (p : ℝ)⁻¹ ^ n := fun n => by
    induction n with
    | zero =>
      refine all _ fun k => hR _ _ (by simp) fun y => ?_
      have b1 : ‖f y‖ ≤ 1 := by
        simpa using (IsUltrametricDist.norm_add_le_max (f y - 1) 1).trans (max_le ((hf y).trans i1.le) norm_one.le)
      have b2 : ‖(p : ℂ_[p])⁻¹ * (f y - 1)‖ ≤ 1 := by
        rw [norm_mul, norm_inv, np, inv_mul_le_iff₀ (by positivity), mul_one]
        exact hf y
      rw [map_pow, hφ, eval_mul, eval_pow, eval_mul, eval_sub, eval_X, eval_C, eval_one, norm_mul, norm_pow, pow_zero]
      exact mul_le_one₀ b1 (by positivity) (pow_le_one₀ (norm_nonneg _) b2)
    | succ n i =>
      refine all _ fun k => ?_
      obtain ⟨Q, o⟩ := s2.trans (sub_dvd_pow_sub_pow _ _ k)
      have := congrArg (fun Q => ‖R (X * φ Q)‖) o
      rw [map_sub, mul_sub, map_sub, zs, zero_sub, norm_neg, mul_pow, sn, ← pow_one (p : ℤ[X]), sn, norm_mul, norm_mul, norm_pow, ne, one_pow, one_mul, pow_one, np] at this
      rw [this, pow_succ']
      exact mul_le_mul_of_nonneg_left (i Q) (by positivity)
  have fin : ∀ n : ℕ, R ((1 - X) ^ n) = R 1 := fun n => by
    induction n with
    | zero => rw [pow_zero]
    | succ n i =>
      have := lim _ fun m => bd m ((1 - (1 + (p : ℤ[X]) * X)) ^ n)
      rw [map_pow, map_sub, hx, map_one] at this
      rw [pow_succ', sub_mul, map_sub, this, one_mul, sub_zero, i]
  refine lim _ fun n => fin n ▸ hR _ _ (by positivity) fun y => ?_
  rw [eval_pow, eval_sub, eval_one, eval_X, norm_pow, norm_sub_rev]
  exact pow_le_pow_left₀ (norm_nonneg _) (hf y) n
end ProPGrothendieck.IR.J2
