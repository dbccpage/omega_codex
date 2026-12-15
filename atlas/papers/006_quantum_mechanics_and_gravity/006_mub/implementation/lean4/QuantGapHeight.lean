import QuantGapReduction
import Tfqm_ExtensionCurvatureObstruction
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-!
# MUB.QuantGapHeight (`Q6-HEIGHT`)

Formalizes Section 3 of `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/research/quantitative-gap/proof.md`:
1. `q6N := 9 ^ 156` and `q6N_lt_pow10 : q6N < 10 ^ 156`.
2. `q6_exists_cube_min`: compactness attainment of the minimum `μ = min_{Cube156} F > 0`
   via `ExtensionCurvatureObstruction.exists_min_on_compact`.
3. `polyL1Norm` and the elementary positive-root lower bound `poly_pos_root_ge_inv_l1Norm`.
4. Exact height bounds `q6_entry_height_lt` and `q6_det_height_le`.
5. `Q6AlgebraicHeightTerms` staging the multivariable `G_t` face-perturbation and
   Laurent-determinant elimination `d(10μ) = 0`, and `ten_mu_ge_pow10` proving
   `10μ ≥ 10 ^ (-(12756 * q6N))`.

All proved theorems use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry` and zero `opaque`.
-/

namespace MUB

open scoped BigOperators

noncomputable section

/-- Face monomial bound `N = 9 ^ 156`. -/
def q6N : ℕ := 9 ^ 156

theorem q6N_lt_pow10 : q6N < 10 ^ 156 := by
  unfold q6N
  exact Nat.pow_lt_pow_left (by decide) (by decide)

theorem q6N_ge_three : 3 ≤ q6N := by
  unfold q6N
  exact le_trans (by decide : 3 ≤ 9 ^ 1) (Nat.pow_le_pow_right (by decide) (by decide))

private lemma continuous_evalReal (P : Poly156) :
    Continuous (fun x : Cube156 => evalReal P (fun i => (x i).val)) := by
  have hcoord : ∀ i : Fin 156, Continuous (fun x : Cube156 => (x i).val) :=
    fun i => continuous_subtype_val.comp (continuous_apply i)
  have hprod : ∀ m : Fin 156 →₀ ℕ,
      Continuous (fun x : Cube156 => ∏ i : Fin 156, (x i).val ^ m i) := by
    intro m
    refine Finset.induction_on (Finset.univ : Finset (Fin 156)) ?_ ?_
    · simpa using continuous_const
    · intro i s hi ih
      have hsub : (fun x : Cube156 => ∏ j ∈ insert i s, (x j).val ^ m j) =
          (fun x : Cube156 => (x i).val ^ m i * ∏ j ∈ s, (x j).val ^ m j) := by
        funext x; exact Finset.prod_insert hi
      rw [hsub]
      exact ((hcoord i).pow (m i)).mul ih
  have hsum : ∀ s : Finset (Fin 156 →₀ ℕ),
      Continuous (fun x : Cube156 =>
        ∑ m ∈ s, ((P.coeff m : ℤ) : ℝ) * ∏ i : Fin 156, (x i).val ^ m i) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using continuous_const
    · intro m s hm ih
      have hsub : (fun x : Cube156 =>
            ∑ k ∈ insert m s, ((P.coeff k : ℤ) : ℝ) * ∏ i : Fin 156, (x i).val ^ k i) =
          (fun x : Cube156 => ((P.coeff m : ℤ) : ℝ) * ∏ i : Fin 156, (x i).val ^ m i +
            ∑ k ∈ s, ((P.coeff k : ℤ) : ℝ) * ∏ i : Fin 156, (x i).val ^ k i) := by
        funext x; exact Finset.sum_insert hm
      rw [hsub]
      exact (continuous_const.mul (hprod m)).add ih
  have heq : (fun x : Cube156 => evalReal P (fun i => (x i).val)) =
      fun x : Cube156 => ∑ m ∈ P.support, ((P.coeff m : ℤ) : ℝ) *
        ∏ i : Fin 156, (x i).val ^ m i := by
    funext x
    exact MvPolynomial.eval₂_eq' (Int.castRingHom ℝ) (fun i => (x i).val) P
  rw [heq]
  exact hsum P.support

/-- Compactness attainment of the global minimum `μ = min_{Cube156} F > 0`. -/
theorem q6_exists_cube_min
    (hpos : ∀ x : Cube156, 0 < evalReal q6ResidualPoly (fun i => (x i).val)) :
    ∃ μ : ℝ, 0 < μ ∧
      (∀ x : Cube156, μ ≤ evalReal q6ResidualPoly (fun i => (x i).val)) ∧
      (∃ x₀ : Cube156, evalReal q6ResidualPoly (fun i => (x₀ i).val) = μ) := by
  let f : Cube156 → ℝ := fun x => evalReal q6ResidualPoly (fun i => (x i).val)
  obtain ⟨x₀, hx₀⟩ :=
    MUB.ExtensionCurvatureObstruction.exists_min_on_compact f (continuous_evalReal q6ResidualPoly)
  exact ⟨f x₀, hpos x₀, hx₀, x₀, rfl⟩

/-- Coefficient-sum norm `‖d‖₁ = ∑_k |c_k|` of an integer univariate polynomial. -/
def polyL1Norm (d : Polynomial ℤ) : ℕ :=
  ∑ k ∈ d.support, (d.coeff k).natAbs

/-- Elementary positive-root lower bound: any positive real root `z > 0` of a nonzero
integer polynomial `d` with `polyL1Norm d ≤ B` (`1 ≤ B`) satisfies `z ≥ B⁻¹`. -/
theorem poly_pos_root_ge_inv_l1Norm {d : Polynomial ℤ} (hd : d ≠ 0) {B : ℕ}
    (hB1 : 1 ≤ B) (hBd : polyL1Norm d ≤ B) {z : ℝ} (hz : 0 < z)
    (hroot : Polynomial.aeval z d = 0) :
    ((B : ℝ)⁻¹) ≤ z := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hB1)
  rcases le_or_gt (1 : ℝ) z with hz1 | hz1
  · have hBinv : (B : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hB1)
    exact le_trans hBinv hz1
  · let k : ℕ := d.natTrailingDegree
    have hck_ne : d.coeff k ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hd
    have hk_mem : k ∈ d.support := Polynomial.mem_support_iff.mpr hck_ne
    have hk_le : ∀ i ∈ d.support, k ≤ i :=
      fun i hi => Polynomial.natTrailingDegree_le_of_ne_zero (Polynomial.mem_support_iff.mp hi)
    have heval : (∑ i ∈ d.support, (d.coeff i : ℝ) * z ^ i) = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] using hroot
    have hsplit : (d.coeff k : ℝ) * z ^ k +
        ∑ i ∈ d.support.erase k, (d.coeff i : ℝ) * z ^ i = 0 := by
      rw [Finset.add_sum_erase d.support (fun i => (d.coeff i : ℝ) * z ^ i) hk_mem]
      exact heval
    have htail : ∑ i ∈ d.support.erase k, (d.coeff i : ℝ) * z ^ i =
        z ^ k * (z * ∑ i ∈ d.support.erase k, (d.coeff i : ℝ) * z ^ (i - k - 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_mem : i ∈ d.support := Finset.mem_of_mem_erase hi
      have hi_ne : i ≠ k := Finset.ne_of_mem_erase hi
      have hki : k + 1 ≤ i := Nat.lt_of_le_of_ne (hk_le i hi_mem) hi_ne.symm
      have hpow : z ^ i = z ^ k * (z * z ^ (i - k - 1)) := by
        rw [← pow_succ', ← pow_add]
        congr 1
        omega
      rw [hpow]
      ring
    rw [htail] at hsplit
    have hzk_ne : z ^ k ≠ 0 := pow_ne_zero k hz.ne'
    have hfactor : z ^ k * ((d.coeff k : ℝ) +
        z * ∑ i ∈ d.support.erase k, (d.coeff i : ℝ) * z ^ (i - k - 1)) = 0 := by
      linarith
    have hlin : (d.coeff k : ℝ) +
        z * ∑ i ∈ d.support.erase k, (d.coeff i : ℝ) * z ^ (i - k - 1) = 0 :=
      (mul_eq_zero.mp hfactor).resolve_left hzk_ne
    have hck_eq : (d.coeff k : ℝ) =
        -(z * ∑ i ∈ d.support.erase k, (d.coeff i : ℝ) * z ^ (i - k - 1)) :=
      eq_neg_of_add_eq_zero_left hlin
    have habs_ck : (1 : ℝ) ≤ |(d.coeff k : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |d.coeff k| := Int.one_le_abs hck_ne
      exact_mod_cast h1
    have hsum_bound : |∑ i ∈ d.support.erase k, (d.coeff i : ℝ) * z ^ (i - k - 1)| ≤
        (polyL1Norm d : ℝ) := by
      calc
        |∑ i ∈ d.support.erase k, (d.coeff i : ℝ) * z ^ (i - k - 1)|
            ≤ ∑ i ∈ d.support.erase k, |(d.coeff i : ℝ) * z ^ (i - k - 1)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ d.support.erase k, |(d.coeff i : ℝ)| * |z ^ (i - k - 1)| := by
              refine Finset.sum_congr rfl fun i _ => abs_mul _ _
        _ ≤ ∑ i ∈ d.support.erase k, |(d.coeff i : ℝ)| * 1 := by
              refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              rw [abs_of_nonneg (pow_nonneg hz.le _)]
              exact pow_le_one₀ hz.le hz1.le
        _ = ∑ i ∈ d.support.erase k, ((d.coeff i).natAbs : ℝ) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [mul_one, ← Int.cast_abs]
              exact congrArg Int.cast (Int.natCast_natAbs (d.coeff i)).symm
        _ ≤ ∑ i ∈ d.support, ((d.coeff i).natAbs : ℝ) := by
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k d.support)
                (fun _ _ _ => Nat.cast_nonneg _)
        _ = (polyL1Norm d : ℝ) := by
              simp [polyL1Norm]
    have hmul_bound : (1 : ℝ) ≤ z * (B : ℝ) := by
      calc
        (1 : ℝ) ≤ |(d.coeff k : ℝ)| := habs_ck
        _ = |-(z * ∑ i ∈ d.support.erase k, (d.coeff i : ℝ) * z ^ (i - k - 1))| := by
              rw [hck_eq]
        _ = z * |∑ i ∈ d.support.erase k, (d.coeff i : ℝ) * z ^ (i - k - 1)| := by
              rw [abs_neg, abs_mul, abs_of_pos hz]
        _ ≤ z * (polyL1Norm d : ℝ) := mul_le_mul_of_nonneg_left hsum_bound hz.le
        _ ≤ z * (B : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hBd) hz.le
    rw [mul_comm] at hmul_bound
    exact (inv_le_iff_one_le_mul₀' hBpos).mpr hmul_bound

private lemma entry_height_gen (a k M : ℕ) (ha : a ≤ 10 ^ 10) (hk : 10 * k + 20 = M) :
    1 + (10 ^ 10 + 156) * a ^ k < 10 ^ M := by
  have h1 : a ^ k ≤ (10 ^ 10) ^ k := Nat.pow_le_pow_left ha k
  have h2 : (10 ^ 10 : ℕ) ^ k = 10 ^ (10 * k) := (pow_mul 10 10 k).symm
  have h3 : 10 ^ 10 + 156 < 10 ^ 11 := by decide
  have h4 : (10 ^ 10 + 156) * a ^ k < 10 ^ 11 * 10 ^ (10 * k) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (le_trans h1 h2.le))
      (Nat.mul_lt_mul_of_pos_right h3 (Nat.pow_pos (by decide)))
  have h5 : (10 ^ 11 : ℕ) * 10 ^ (10 * k) = 10 ^ (10 * k + 11) := by
    rw [← pow_add, Nat.add_comm 11 (10 * k)]
  have hlt1 : 1 + (10 ^ 10 + 156) * a ^ k ≤ 10 ^ (10 * k + 11) := by
    have hs := Nat.succ_le_of_lt (lt_of_lt_of_eq h4 h5)
    rwa [Nat.add_comm 1 _]
  have h6 : (10 ^ (10 * k + 11) : ℕ) < 10 ^ (10 * k + 11) * 2 :=
    lt_mul_of_one_lt_right (Nat.pow_pos (by decide)) (by decide : 1 < 2)
  have h7 : (10 ^ (10 * k + 11) : ℕ) * 2 ≤ 10 ^ M := by
    have h9 : (10 ^ (10 * k + 11) : ℕ) * 10 ^ 9 = 10 ^ M := by
      rw [← pow_add]
      exact congrArg ((10 : ℕ) ^ ·) (by omega)
    exact le_trans (Nat.mul_le_mul_left _ (by decide : 2 ≤ 10 ^ 9)) h9.le
  exact lt_of_le_of_lt hlt1 (lt_of_lt_of_le h6 h7)

/-- Exact matrix-entry height bound from `research/quantitative-gap/proof.md` §3:
`1 + (10^10 + 156) * (8 * 10^9)^1258 < 10^12600`. -/
theorem q6_entry_height_lt :
    1 + (10 ^ 10 + 156) * (8 * 10 ^ 9) ^ 1258 < 10 ^ 12600 :=
  entry_height_gen (8 * 10 ^ 9) 1258 12600 (by decide) (by decide)

private lemma det_height_le_gen {q N : ℕ} (hq : q ≤ N) (hN : N < 10 ^ 156) :
    Nat.factorial q * (10 ^ 12600) ^ q ≤ 10 ^ (12756 * N) := by
  have h12756 : 156 + 12600 = 12756 := by decide
  have hq_lt : q < 10 ^ 156 := lt_of_le_of_lt hq hN
  have hmul : Nat.factorial q * (10 ^ 12600) ^ q ≤ (10 ^ 156) ^ q * (10 ^ 12600) ^ q :=
    Nat.mul_le_mul_right _ (le_trans (Nat.factorial_le_pow q) (Nat.pow_le_pow_left hq_lt.le q))
  have hpow : (10 ^ 156) ^ q * (10 ^ 12600) ^ q = 10 ^ (12756 * q) := by
    rw [← mul_pow, ← pow_add, h12756, ← pow_mul]
  rw [hpow] at hmul
  exact le_trans hmul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 12756 hq))

/-- Exact determinant height bound `q! * (10^12600)^q ≤ 10^(12756 * q6N)` for `q ≤ q6N`. -/
theorem q6_det_height_le {q : ℕ} (hq : q ≤ q6N) :
    Nat.factorial q * (10 ^ 12600) ^ q ≤ 10 ^ (12756 * q6N) :=
  det_height_le_gen hq q6N_lt_pow10

/-- Explicit `Terms` record for the multivariable `G_t(x) = 10 F(x) + t ∑ x_i^10`
face-perturbation and Laurent-determinant elimination `d(10μ) = 0` of `proof.md` §3. -/
structure Q6AlgebraicHeightTerms (F : Poly156) where
  hDeg : F.totalDegree ≤ 8
  hL1 : l1Norm F < 10 ^ 9
  minVal : ℝ
  hMinPos : 0 < minVal
  hMinIsInf :
    (∀ x : Cube156, minVal ≤ evalReal F (fun i => (x i).val)) ∧
    (∃ x₀ : Cube156, evalReal F (fun i => (x₀ i).val) = minVal)
  faceMonomialCount : ℕ
  hFaceCount : faceMonomialCount ≤ q6N
  charPoly : Polynomial ℤ
  hCharPolyNe : charPoly ≠ 0
  hCharPolyBound :
    polyL1Norm charPoly ≤
      Nat.factorial faceMonomialCount *
        (1 + (10 ^ 10 + 156) * (8 * 10 ^ 9) ^ 1258) ^ faceMonomialCount
  hCharPolyRoot : Polynomial.aeval (10 * minVal) charPoly = 0

private lemma ten_mu_ge_pow10_gen (N : ℕ) (hN : N < 10 ^ 156)
    (faceCount : ℕ) (hFaceCount : faceCount ≤ N)
    (charPoly : Polynomial ℤ) (hNe : charPoly ≠ 0)
    (hBound : polyL1Norm charPoly ≤
      Nat.factorial faceCount * (1 + (10 ^ 10 + 156) * (8 * 10 ^ 9) ^ 1258) ^ faceCount)
    (z : ℝ) (hz : 0 < z) (hRoot : Polynomial.aeval z charPoly = 0) :
    ((10 : ℝ) ^ (-(12756 * (N : ℤ)))) ≤ z := by
  have hEntry : (1 + (10 ^ 10 + 156) * (8 * 10 ^ 9) ^ 1258) ^ faceCount ≤
      (10 ^ 12600) ^ faceCount :=
    Nat.pow_le_pow_left q6_entry_height_lt.le faceCount
  have hDet : polyL1Norm charPoly ≤ 10 ^ (12756 * N) := by
    refine le_trans hBound ?_
    refine le_trans (Nat.mul_le_mul_left _ hEntry) ?_
    exact det_height_le_gen hFaceCount hN
  have hB1 : 1 ≤ 10 ^ (12756 * N) := Nat.one_le_pow _ _ (by decide)
  have hRoot' := poly_pos_root_ge_inv_l1Norm hNe hB1 hDet hz hRoot
  have hExp : (12756 * (N : ℤ)) = ((12756 * N : ℕ) : ℤ) := by simp
  have hCast : (((10 ^ (12756 * N) : ℕ) : ℝ)⁻¹) = (10 : ℝ) ^ (-(12756 * (N : ℤ))) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, zpow_neg, hExp, zpow_natCast]
  rw [← hCast]
  exact hRoot'

/-- Assembled `Q6-HEIGHT` floor: `10μ ≥ 10 ^ (-(12756 * q6N))`. -/
theorem ten_mu_ge_pow10 (F : Poly156) (hH : Q6AlgebraicHeightTerms F) :
    ((10 : ℝ) ^ (-(12756 * (q6N : ℤ)))) ≤ 10 * hH.minVal :=
  ten_mu_ge_pow10_gen q6N q6N_lt_pow10 hH.faceMonomialCount hH.hFaceCount
    hH.charPoly hH.hCharPolyNe hH.hCharPolyBound (10 * hH.minVal)
    (mul_pos (by norm_num) hH.hMinPos) hH.hCharPolyRoot

end

end MUB
