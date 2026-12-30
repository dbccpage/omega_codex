import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.BoundedElements.DegreeAbsoluteValue

noncomputable section

namespace PadicSections.G.GaussLemmaMvPolynomial

open PadicSections.G.NorthcottReduction PadicSections.G.BoundedPolynomialFiniteness PadicSections.G.MinpolyDegreeBoundStatements PadicSections.G.TotalDegreeAbsoluteValue Polynomial

theorem exists_algebraMap_eq_of_eq_C_mul_pow (p d : ℕ) [Fact p.Prime] (m Q : (Ap p d)[X]) (a : MvRatFuncZMod p d) (s : ℕ)
    (hprim : m.IsPrimitive)
    (hrel : Q.map (algebraMap (Ap p d) (MvRatFuncZMod p d)) = C a * (m.map (algebraMap (Ap p d) (MvRatFuncZMod p d))) ^ s) :
    ∃ a' : Ap p d, algebraMap (Ap p d) (MvRatFuncZMod p d) a' = a := by
  obtain ⟨α, β, hrp, hab⟩ := IsFractionRing.exists_reduced_fraction (Ap p d) a
  have hβ0 : (β : Ap p d) ≠ 0 := nonZeroDivisors.ne_zero β.2
  have hinj := IsFractionRing.injective (Ap p d) (MvRatFuncZMod p d)
  have hmul : C (β : Ap p d) * Q = C α * m ^ s := by
    apply Polynomial.map_injective _ hinj
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, hrel, map_C, map_C, ← hab,
      ← mul_assoc, ← C_mul, IsLocalization.mk'_spec']
  have hdvd : C (β : Ap p d) ∣ m ^ s := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have h1 : (β : Ap p d) ∣ α * (m ^ s).coeff i := by
      rw [← coeff_C_mul, ← hmul, coeff_C_mul]; exact dvd_mul_right _ _
    rw [mul_comm] at h1
    exact hrp.symm.dvd_of_dvd_mul_right h1
  have hunit : IsUnit (β : Ap p d) := by
    by_contra hnu
    obtain ⟨π, hπ, hπβ⟩ := WfDvdMonoid.exists_irreducible_factor hnu hβ0
    have hpπ : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
    have hCπ : Prime (C π) := Polynomial.prime_C_iff.mpr hpπ
    have h2 : C π ∣ m ^ s := (map_dvd C hπβ).trans hdvd
    have h3 : C π ∣ m := hCπ.dvd_of_dvd_pow h2
    exact hπ.not_isUnit (hprim π h3)
  refine ⟨α * ↑(hunit.unit⁻¹), ?_⟩
  rw [← hab, IsLocalization.mk'_eq_mul_mk'_one, map_mul]
  congr 1
  symm
  rw [IsLocalization.mk'_eq_iff_eq_mul, ← map_mul, IsUnit.val_inv_mul, map_one]

theorem gaussLemma_holds : DGauss := by
  intro p _ d m Q a s B hprim hs ha hrel hQ j
  obtain ⟨a', ha'⟩ := exists_algebraMap_eq_of_eq_C_mul_pow p d m Q a s hprim hrel
  have hinj := IsFractionRing.injective (Ap p d) (MvRatFuncZMod p d)
  have hQe : Q = C a' * m ^ s := by
    apply Polynomial.map_injective _ hinj
    rw [hrel, Polynomial.map_mul, Polynomial.map_pow, map_C, ha']
  have ha0 : a' ≠ 0 := by rintro rfl; apply ha; rw [← ha', map_zero]
  by_cases hmj : m.coeff j = 0
  · rw [hmj, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  set v := absDeg p d
  have hna := isNonarchimedean_absDeg p d
  have hgm : ∀ P R' : (Ap p d)[X], (P * R').gaussNorm v 1 = P.gaussNorm v 1 * R'.gaussNorm v 1 :=
    fun P R' => Polynomial.gaussNorm_mul hna one_pos P R'
  have hpow : ∀ n : ℕ, (m ^ n).gaussNorm v 1 = m.gaussNorm v 1 ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, ← C_1, Polynomial.gaussNorm_C, map_one]
    | succ n ih => rw [pow_succ, hgm, ih, pow_succ]
  have hQn : Q.gaussNorm v 1 = v a' * m.gaussNorm v 1 ^ s := by
    rw [hQe, hgm, Polynomial.gaussNorm_C, hpow]
  have hup : Q.gaussNorm v 1 ≤ 2 ^ (s * B) := by
    obtain ⟨i, hi⟩ := Polynomial.exists_eq_gaussNorm (v := v) (c := 1) Q
    rw [hi, one_pow, mul_one]
    by_cases hqi : Q.coeff i = 0
    · rw [hqi, map_zero]; positivity
    · rw [absDeg_eq_two_pow_totalDegree p d _ hqi]; exact pow_le_pow_right₀ (by norm_num) (hQ i)
  have hlow : (2 : ℝ) ^ (m.coeff j).totalDegree ≤ m.gaussNorm v 1 := by
    have := Polynomial.le_gaussNorm (v := v) (p := m) (zero_le_one) j
    rw [one_pow, mul_one, absDeg_eq_two_pow_totalDegree p d _ hmj] at this
    exact this
  have hva : 1 ≤ v a' := by
    rw [absDeg_eq_two_pow_totalDegree p d _ ha0]; exact one_le_pow₀ (by norm_num)
  have hm0 : 0 ≤ m.gaussNorm v 1 := (by positivity : (0 : ℝ) ≤ 2 ^ _).trans hlow
  have key : ((2 : ℝ) ^ (m.coeff j).totalDegree) ^ s ≤ ((2 : ℝ) ^ B) ^ s := by
    calc ((2 : ℝ) ^ (m.coeff j).totalDegree) ^ s ≤ m.gaussNorm v 1 ^ s :=
          pow_le_pow_left₀ (by positivity) hlow s
      _ ≤ v a' * m.gaussNorm v 1 ^ s := le_mul_of_one_le_left (pow_nonneg hm0 s) hva
      _ = Q.gaussNorm v 1 := hQn.symm
      _ ≤ 2 ^ (s * B) := hup
      _ = ((2 : ℝ) ^ B) ^ s := by rw [← pow_mul, mul_comm]
  have k2 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) hs.ne').mp key
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp k2

end PadicSections.G.GaussLemmaMvPolynomial
