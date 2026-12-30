import Gln.ForMathlib.Valuation.Congruence

open Polynomial

namespace Valuation

variable {R A Γ σ : Type*} [CommRing A] [LinearOrderedCommGroupWithZero Γ] (v : Valuation A Γ)

theorem map_leadingCoeff_mul_root_le [Semiring R] {φ : R →+* A} {p : R[X]} {x : A} {M : Γ}
    (bound : ∀ i, v (φ (p.coeff i)) ≤ M) (root : p.eval₂ φ x = 0) :
    v (φ p.leadingCoeff) * v x ≤ M := by
  obtain le | lt := le_or_gt (v x) 1
  · exact mul_le_of_le_of_le_one (bound _) le
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_eq_neg] at root
  refine le_of_mul_le_mul_right ?_ (pow_pos (zero_lt_one.trans lt) p.natDegree)
  calc v (φ p.leadingCoeff) * v x * v x ^ p.natDegree
      = v (∑ i ∈ Finset.range p.natDegree, φ (p.coeff i) * x ^ (i + 1)) := by
        simp [pow_succ, ← mul_assoc, ← Finset.sum_mul, root, mul_right_comm _ (v x)]
    _ ≤ M * v x ^ p.natDegree := v.map_sum_le fun i hi ↦ by
        rw [map_mul, map_pow]
        exact mul_le_mul' (bound i) (pow_le_pow_right₀ lt.le (Finset.mem_range.1 hi))

theorem map_eval_le_pow {p : A[X]} {n : ℕ} (hp : ∀ j, v (p.coeff j) ≤ 1)
    (degree_le : p.natDegree ≤ n)
    (y : A) : v (p.eval y) ≤ max 1 (v y) ^ n := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le degree_le)]
  refine v.map_sum_le fun j hj ↦ ?_
  grw [map_mul, map_pow, hp, one_mul, le_max_right 1 (v y)]
  exact pow_le_pow_right₀ (le_max_left ..) (Finset.mem_range_succ_iff.1 hj)

variable [CommRing R] [Algebra R A]

theorem map_aeval_le_mul_pow {P : MvPolynomial σ R} {M γ : Γ} {d : ℕ} {x : σ → A}
    (bound : ∀ ν, v (algebraMap R A (P.coeff ν)) ≤ M) (one_le : 1 ≤ γ) (hx : ∀ i, v (x i) ≤ γ)
    (degree_le : P.totalDegree ≤ d) : v (MvPolynomial.aeval x P) ≤ M * γ ^ d := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine v.map_sum_le fun ν hν ↦ ?_
  simp only [map_mul, map_prod, map_pow]
  grw [bound, hx, Finset.prod_pow_eq_pow_sum, ← degree_le, ← MvPolynomial.le_totalDegree hν]
  exacts [le_rfl, fun _ _ ↦ zero_le]

theorem map_aeval_le {P : MvPolynomial σ R} {M : Γ}
    (bound : ∀ d, v (algebraMap R A (P.coeff d)) ≤ M) {x : σ → A} (hx : ∀ i, v (x i) ≤ 1) :
    v (MvPolynomial.aeval x P) ≤ M := by
  simpa using v.map_aeval_le_mul_pow bound le_rfl hx le_rfl

end Valuation

namespace ValuationSubring

variable {K : Type*} [Field K]

theorem mem_of_root_of_valuation_leadingCoeff_eq_one {R : Type*} [Semiring R]
    (E : ValuationSubring K) {φ : R →+* K}
    {p : R[X]} (hcoeff : ∀ i, φ (p.coeff i) ∈ E) (hlead : E.valuation (φ p.leadingCoeff) = 1)
    {x : K} (hx : p.eval₂ φ x = 0) : x ∈ E := by
  simp only [← E.valuation_le_one_iff] at hcoeff ⊢
  simpa [hlead] using E.valuation.map_leadingCoeff_mul_root_le hcoeff hx

theorem map_mem_of_isIntegral {R A L : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Field L] (O : ValuationSubring L) (f : A →+* L)
    (mem : ∀ r, f (algebraMap R A r) ∈ O) {x : A} (hx : IsIntegral R x) : f x ∈ O := by
  let φ : R →+* O := (f.comp (algebraMap R A)).codRestrict O mem
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.map_of_comp_eq φ f rfl)
  exact hy ▸ y.2

theorem mem_of_isIntegral_comap {F : Type*} [Field F] [Algebra F K] {O : ValuationSubring K} {x : K}
    (hx : IsIntegral (O.comap (algebraMap F K)) x) : x ∈ O :=
  O.map_mem_of_isIntegral (.id K) (fun c : O.comap (algebraMap F K) ↦ c.2) hx

theorem mem_of_isAlgebraic {E : Type*} [Field E] [Algebra E K] {O : ValuationSubring K}
    (hE : ∀ c : E, algebraMap E K c ∈ O) {a : K} (ha : IsAlgebraic E a) : a ∈ O :=
  O.map_mem_of_isIntegral (.id K) hE ha.isIntegral

end ValuationSubring
