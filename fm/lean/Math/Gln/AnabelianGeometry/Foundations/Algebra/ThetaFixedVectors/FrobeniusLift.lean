import Gln.AnabelianGeometry.Foundations.Algebra.ThetaFixedVectors.ThetaSemilinear

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open PsiSemilinearData

theorem exists_pow_prime_pow_sub_eq_pow_succ_mul {A : Type} [CommRing A] (π u : A) (p : ℕ) (hp : p.Prime)
    (hpu : (p : A) = π * u) (a b c : A) (h : a - b = π * c) :
    ∀ j : ℕ, ∃ c' : A, a ^ (p ^ j) - b ^ (p ^ j) = π ^ (j + 1) * c' := by
  intro j
  induction j with
  | zero => exact ⟨c, by simpa using h⟩
  | succ j ih =>
    obtain ⟨c', hc'⟩ := ih
    have hA : a ^ (p ^ j) = b ^ (p ^ j) + π ^ (j + 1) * c' := by rw [← hc']; ring
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (b ^ (p ^ j)) (π ^ (j + 1) * c')
    obtain ⟨k, hk⟩ : ∃ k, (j + 1) * p = (j + 2) + k := by
      have h2 : (j + 1) * 2 ≤ (j + 1) * p := Nat.mul_le_mul_left _ hp.two_le
      exact ⟨(j + 1) * p - (j + 2), by omega⟩
    refine ⟨π ^ k * c' ^ p + u * b ^ (p ^ j) * c' * r, ?_⟩
    rw [pow_succ p j, pow_mul, pow_mul, hA, hr, mul_pow, ← pow_mul π, hk, pow_add, hpu]
    ring

variable (X : FrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ)

theorem H_index_eq_y_pow_mul₂ (hX : X.IsFrobeniusLevelData) : X.H X.ist = X.Dt.y ^ (X.p ^ X.b * X.q ^ (X.κ - 1)) := by
  obtain ⟨hκ, hmax, hpk, hfin, hchar, hp, hF1, hyu, hsiW, hsiy, hsimod, hredW, hker, hfd, hgal, hff, hD0, hD0c, hrange, hact, hhist, hcard⟩ := hX
  unfold H; rw [hhist, ← pow_mul]

theorem Th_add_q_pow_eq_H_mul (hX : X.IsFrobeniusLevelData) (i : ℕ) (a : X.A) :
    X.ThetaOperator₂ n0 x0 (i + X.q ^ n0) a = X.H X.ist * X.ThetaOperator₂ n0 x0 i a := by
  have hZ := H_index_eq_y_pow_mul₂ X hX
  obtain ⟨hκ, hmax, hpk, hfin, hchar, hp, hF1, hyu, hsiW, hsiy, hsimod, hredW, hker, hfd, hgal, hff, hD0, hD0c, hrange, hact, hhist, hcard⟩ := hX
  rw [thetaOperator_index_add, hZ, ← pow_mul, mul_comm _ (X.q ^ n0), pow_mul, thetaOperator_coordinate_pow_q_pow_mul X n0 x0 hsiy]

theorem theta_add_pow_mul (hX : X.IsFrobeniusLevelData) (r s : ℕ) (a : X.A) :
    X.ThetaOperator₂ n0 x0 (r + X.q ^ n0 * s) a = X.H X.ist ^ s * X.ThetaOperator₂ n0 x0 r a := by
  induction s with
  | zero => simp
  | succ s ih => rw [mul_add, mul_one, ← add_assoc, Th_add_q_pow_eq_H_mul X n0 x0 hX, ih, pow_succ', mul_assoc]

theorem frobenius_lift_pow_eq_of_sub_mem_pIdeal (hX : X.IsFrobeniusLevelData) (a b : X.A) (h : a - b ∈ X.pA) :
    a ^ (X.q ^ (X.κ - 1)) = b ^ (X.q ^ (X.κ - 1)) := by
  obtain ⟨hκ, hmax, hpk, hfin, hchar, hp, hF1, hyu, hsiW, hsiy, hsimod, hredW, hker, hfd, hgal, hff, hD0, hD0c, hrange, hact, hhist, hcard⟩ := hX
  have := hchar
  letI := Fintype.ofFinite X.k
  obtain ⟨n, -, hn⟩ := FiniteField.card X.k X.p
  have hq : X.q = X.p ^ (n : ℕ) := by show Nat.card X.k = _; rw [Nat.card_eq_fintype_card, hn]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  have hpm : (X.p : X.Wk) ∈ IsLocalRing.maximalIdeal X.Wk := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]; exact CharP.cast_eq_zero X.k X.p
  rw [hmax] at hpm
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hpm
  have hpu : (X.p : X.A) = algebraMap X.Wk X.A X.pk * algebraMap X.Wk X.A u := by
    rw [← map_mul, mul_comm, hu, map_natCast]
  obtain ⟨c', hc'⟩ := exists_pow_prime_pow_sub_eq_pow_succ_mul (algebraMap X.Wk X.A X.pk) _ X.p hp hpu a b c
    (by rw [← hc, mul_comm]) ((n : ℕ) * (X.κ - 1))
  have hz : (algebraMap X.Wk X.A X.pk) ^ ((n : ℕ) * (X.κ - 1) + 1) = 0 := by
    have hle : X.κ ≤ (n : ℕ) * (X.κ - 1) + 1 := by
      have : 1 ≤ (n : ℕ) := n.2
      have : 1 * (X.κ - 1) ≤ (n : ℕ) * (X.κ - 1) := Nat.mul_le_mul_right _ this
      omega
    rw [← Nat.add_sub_cancel' hle, pow_add, ← map_pow, hpk, map_zero, zero_mul]
  rw [hz, zero_mul] at hc'
  rw [hq, ← pow_mul]
  exact sub_eq_zero.mp hc'

end FrobeniusLevelData
end Hzk
end G
end PadicSections
