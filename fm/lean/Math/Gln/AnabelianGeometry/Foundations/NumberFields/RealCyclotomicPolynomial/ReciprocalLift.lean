import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.RealCyclotomicPolynomial.CyclotomicSum
noncomputable section
open Polynomial
namespace PadicSections.G.ReciprocalLift
open PadicSections.G.CyclotomicSum

theorem gen {R : Type} [CommRing R] [Algebra ℤ R] (p t m : ℕ) (hp : p.Prime) (hl : p = 2 * t + 1) (x y : R) (hxy : x * y = 1)
    (hΦ : aeval x (cyclotomic (p ^ (m + 1)) ℤ) = 0) : aeval (x + y) (P t (p ^ m)) = 0 := by
  obtain rfl : ‹Algebra ℤ R› = Ring.toIntAlgebra R := Subsingleton.elim _ _
  have k := key x y hxy t (p ^ m)
  have hs : aeval x (cyclotomic (p ^ (m + 1)) ℤ) = ∑ k ∈ Finset.range (2 * t + 1), (x ^ p ^ m) ^ k := by
    rw [cyclotomic_prime_pow_eq_geom_sum hp, hl]; simp [map_sum]
  rw [← hs, hΦ] at k
  have hu : IsUnit ((x ^ p ^ m) ^ t) := (((Units.mkOfMulEqOne x y hxy).isUnit).pow _).pow _
  exact (hu.mul_right_eq_zero).mp k

theorem dvd (p t m : ℕ) (hp : p.Prime) (hl : p = 2 * t + 1) :
    cyclotomic (p ^ (m + 1)) ℤ ∣ (P t (p ^ m)).comp (X + X ^ (p ^ (m + 1) - 1)) := by
  set f := cyclotomic (p ^ (m + 1)) ℤ with hf
  have hpos : 0 < p ^ (m + 1) := pow_pos hp.pos _
  have hn : AdjoinRoot.root f ^ p ^ (m + 1) = 1 := by
    have h0 : AdjoinRoot.mk f (X ^ p ^ (m + 1) - 1) = 0 :=
      AdjoinRoot.mk_eq_zero.mpr (cyclotomic.dvd_X_pow_sub_one _ ℤ)
    rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at h0
    exact h0
  have hxy : AdjoinRoot.root f * AdjoinRoot.root f ^ (p ^ (m + 1) - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hpos]; exact hn
  have hΦ : aeval (AdjoinRoot.root f) f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, aeval_comp]
  have := gen p t m hp hl _ _ hxy hΦ
  simpa using this

theorem low {K L : Type} [Field K] [Field L] [Algebra K L] (f : K[X]) (hf : f.Monic) (θ : L) (hθ : θ ≠ 0) :
    ∃ R : K[X], R.Monic ∧ R.natDegree = 2 * f.natDegree ∧ aeval θ R = θ ^ f.natDegree * aeval (θ + θ⁻¹) f := by
  set δ := f.natDegree with hδ
  let rest : K[X] := ∑ i ∈ Finset.range δ, C (f.coeff i) * (X ^ 2 + C 1) ^ i * X ^ (δ - i)
  have hm : ((X ^ 2 + C (1 : K)) ^ δ).Monic := (monic_X_pow_add_C 1 two_ne_zero).pow δ
  have hmd : ((X ^ 2 + C (1 : K)) ^ δ).natDegree = 2 * δ := by
    rw [natDegree_pow, natDegree_X_pow_add_C]; ring
  have hlt : rest.degree < ((X ^ 2 + C (1 : K)) ^ δ).degree := by
    rcases Nat.eq_zero_or_pos δ with h0 | h0
    · have h1 : rest = 0 := by simp [rest, h0]
      rw [h1, degree_zero]
      exact bot_lt_iff_ne_bot.mpr (by rw [Ne, degree_eq_bot]; exact hm.ne_zero)
    · refine degree_lt_degree (lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := 2 * δ - 1) fun i hi => ?_) ?_)
      · have hi' := Finset.mem_range.mp hi
        refine (natDegree_mul_le).trans ?_
        refine (add_le_add ((natDegree_C_mul_le _ _).trans (natDegree_pow_le)) (natDegree_X_pow_le _)).trans ?_
        rw [natDegree_X_pow_add_C]; omega
      · rw [hmd]; omega
  refine ⟨(X ^ 2 + C 1) ^ δ + rest, hm.add_of_left hlt, ?_, ?_⟩
  · rw [natDegree_add_eq_left_of_degree_lt hlt, hmd]
  · have hc : θ * (θ + θ⁻¹) = θ ^ 2 + 1 := by rw [mul_add, mul_inv_cancel₀ hθ]; ring
    have term : ∀ i ≤ δ, θ ^ δ * (algebraMap K L (f.coeff i) * (θ + θ⁻¹) ^ i)
        = algebraMap K L (f.coeff i) * (θ ^ 2 + 1) ^ i * θ ^ (δ - i) := by
      intro i hi
      rw [← hc, mul_pow]
      conv_lhs => rw [show δ = i + (δ - i) by omega, pow_add]
      ring
    rw [aeval_eq_sum_range (p := f) (θ + θ⁻¹)]
    simp only [Algebra.smul_def]
    rw [Finset.mul_sum, Finset.sum_range_succ, term δ le_rfl]
    simp only [rest, map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C, map_one, Nat.sub_self, pow_zero, mul_one]
    rw [show f.coeff δ = 1 from hf, map_one, one_mul, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i hi => (term i (Finset.mem_range.mp hi).le).symm

end PadicSections.G.ReciprocalLift
