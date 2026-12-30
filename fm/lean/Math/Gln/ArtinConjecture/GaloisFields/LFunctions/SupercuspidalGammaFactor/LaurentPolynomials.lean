import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.LocalFactors
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LaurentFunctionalEquation
open LocalCorrespondence LocalCorrespondence.LF
variable {x : LocalCorrespondence.LF}

def IsLaurentPolynomialInCpow (x : LocalCorrespondence.LF) (e : ℂ → ℂ) : Prop :=
  ∃ (p : Polynomial ℂ) (N : ℕ), ∀ s, e s * ((x.q : ℂ) ^ s) ^ N = p.eval ((x.q : ℂ) ^ s)

theorem q_ne (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 0 := by
  simpa [LocalCorrespondence.LF.q, Ideal.absNorm_eq_zero_iff] using x.v.ne_bot

theorem q_gt (x : LocalCorrespondence.LF) : 1 < x.q := by
  have h0 : x.q ≠ 0 := by exact_mod_cast q_ne x
  have h1 : x.q ≠ 1 := fun h => x.v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

theorem cpow_ne (x : LocalCorrespondence.LF) (s : ℂ) : (x.q : ℂ) ^ s ≠ 0 := by
  simp [Complex.cpow_eq_zero_iff, q_ne x]

theorem IsLaurentPolynomialInCpow.const (c : ℂ) : IsLaurentPolynomialInCpow x (fun _ => c) := ⟨Polynomial.C c, 0, fun s => by simp⟩

theorem IsLaurentPolynomialInCpow.add {e f : ℂ → ℂ} (he : IsLaurentPolynomialInCpow x e) (hf : IsLaurentPolynomialInCpow x f) : IsLaurentPolynomialInCpow x (e + f) := by
  obtain ⟨p, N, hp⟩ := he
  obtain ⟨q, M, hq⟩ := hf
  refine ⟨p * Polynomial.X ^ M + q * Polynomial.X ^ N, N + M, fun s => ?_⟩
  simp [← hp s, ← hq s, pow_add]; ring

theorem IsLaurentPolynomialInCpow.smul {e : ℂ → ℂ} (c : ℂ) (he : IsLaurentPolynomialInCpow x e) : IsLaurentPolynomialInCpow x (c • e) := by
  obtain ⟨p, N, hp⟩ := he
  refine ⟨Polynomial.C c * p, N, fun s => ?_⟩
  simp [← hp s]; ring

theorem IsLaurentPolynomialInCpow.isLaurentPolynomialInCpow_mul_polynomial {e P : ℂ → ℂ} (he : IsLaurentPolynomialInCpow x e)
    (hP : ∃ p : Polynomial ℂ, ∀ s, P s = p.eval ((x.q : ℂ) ^ (-s))) : IsLaurentPolynomialInCpow x (e * P) := by
  obtain ⟨p, N, hp⟩ := he
  obtain ⟨q, hq⟩ := hP
  refine ⟨p * q.reverse, N + q.natDegree, fun s => ?_⟩
  have hu : (x.q : ℂ) ^ (-s) = ((x.q : ℂ) ^ s)⁻¹ := Complex.cpow_neg _ _
  have : Invertible ((x.q : ℂ) ^ (-s)) := invertibleOfNonzero (cpow_ne x _)
  have key := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) ((x.q : ℂ) ^ (-s)) q
  simp only [Polynomial.eval₂_id, invOf_eq_inv, hu, inv_inv, inv_pow] at key
  simp only [Pi.mul_apply, Polynomial.eval_mul, ← hp s, hq s, hu, pow_add]
  rw [← key]
  field_simp [cpow_ne x s]

theorem IsLaurentPolynomialInCpow.eq {e f : ℂ → ℂ} (he : IsLaurentPolynomialInCpow x e) (hf : IsLaurentPolynomialInCpow x f) (c : ℝ) (h : ∀ s : ℂ, c < s.re → e s = f s)
    (s : ℂ) : e s = f s := by
  obtain ⟨p, N, hp⟩ := he
  obtain ⟨q, M, hq⟩ := hf
  have h2 : p * Polynomial.X ^ M = q * Polynomial.X ^ N := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => ((x.q : ℂ) ^ ((⌈|c|⌉₊ + 1 + k : ℕ) : ℂ))) ?_ fun k => ?_)
    · intro i j hij
      simp only [Complex.cpow_natCast] at hij
      have hij' : x.q ^ (⌈|c|⌉₊ + 1 + i) = x.q ^ (⌈|c|⌉₊ + 1 + j) := by exact_mod_cast hij
      have := Nat.pow_right_injective (q_gt x) hij'
      omega
    · have hc : c < (((⌈|c|⌉₊ + 1 + k : ℕ) : ℂ)).re := by
        rw [Complex.natCast_re]; push_cast
        have := Nat.le_ceil |c|
        have := le_abs_self c
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      show Polynomial.eval _ _ = Polynomial.eval _ _
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← hp, ← hq, h _ hc]
      ring
  have h3 := congrArg (Polynomial.eval ((x.q : ℂ) ^ s)) h2
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← hp, ← hq] at h3
  exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero N (cpow_ne x s)) (pow_ne_zero M (cpow_ne x s)))
    (by linear_combination h3)



theorem laurent_eq_of_eq_on_left_halfPlane {e f : ℂ → ℂ} (he : IsLaurentPolynomialInCpow x e) (hf : IsLaurentPolynomialInCpow x f) (c : ℝ) (h : ∀ s : ℂ, s.re < c → e s = f s)
    (s : ℂ) : e s = f s := by
  obtain ⟨p, N, hp⟩ := he
  obtain ⟨q, M, hq⟩ := hf
  have h2 : p * Polynomial.X ^ M = q * Polynomial.X ^ N := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => ((x.q : ℂ) ^ (-((⌈|c|⌉₊ + 1 + k : ℕ) : ℂ)))) ?_ fun k => ?_)
    · intro i j hij
      simp only [Complex.cpow_neg, Complex.cpow_natCast, _root_.inv_inj] at hij
      have hij' : x.q ^ (⌈|c|⌉₊ + 1 + i) = x.q ^ (⌈|c|⌉₊ + 1 + j) := by exact_mod_cast hij
      have := Nat.pow_right_injective (q_gt x) hij'
      omega
    · have hc : (-((⌈|c|⌉₊ + 1 + k : ℕ) : ℂ)).re < c := by
        rw [Complex.neg_re, Complex.natCast_re]; push_cast
        have := Nat.le_ceil |c|
        have := neg_abs_le c
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      show Polynomial.eval _ _ = Polynomial.eval _ _
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← hp, ← hq, h _ hc]
      ring
  have h3 := congrArg (Polynomial.eval ((x.q : ℂ) ^ s)) h2
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← hp, ← hq] at h3
  exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero N (cpow_ne x s)) (pow_ne_zero M (cpow_ne x s)))
    (by linear_combination h3)

theorem cpow_neg' (s : ℂ) : (x.q : ℂ) ^ (-s) = ((x.q : ℂ) ^ s)⁻¹ := Complex.cpow_neg _ _

theorem laurent_monomial₂ (c : ℂ) (k : ℤ) : IsLaurentPolynomialInCpow x (fun s => c * ((x.q : ℂ) ^ (-s)) ^ k) := by
  refine ⟨Polynomial.C c * Polynomial.X ^ ((k.natAbs : ℤ) - k).toNat, k.natAbs, fun s => ?_⟩
  have hY := cpow_ne x s
  have hnn : (0 : ℤ) ≤ (k.natAbs : ℤ) - k := by omega
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, cpow_neg']
  generalize (x.q : ℂ) ^ s = Y at hY ⊢
  rw [_root_.inv_zpow', ← zpow_natCast Y k.natAbs, mul_assoc, ← zpow_add₀ hY,
    ← zpow_natCast Y ((k.natAbs : ℤ) - k).toNat, Int.toNat_of_nonneg hnn]
  congr 2; ring

theorem isLaurentPolynomialInCpow_mul {e f : ℂ → ℂ} (he : IsLaurentPolynomialInCpow x e) (hf : IsLaurentPolynomialInCpow x f) : IsLaurentPolynomialInCpow x (fun s => e s * f s) := by
  obtain ⟨p, N, hp⟩ := he
  obtain ⟨q, M, hq⟩ := hf
  refine ⟨p * q, N + M, fun s => ?_⟩
  rw [Polynomial.eval_mul, ← hp, ← hq, pow_add]; ring

theorem laurent_eval_cpow_neg_sub (p : Polynomial ℂ) (a : ℂ) : IsLaurentPolynomialInCpow x (fun s => p.eval ((x.q : ℂ) ^ (-(a - s)))) := by
  refine ⟨p.comp (Polynomial.C ((x.q : ℂ) ^ (-a)) * Polynomial.X), 0, fun s => ?_⟩
  have : -(a - s) = -a + s := by ring
  dsimp only
  rw [pow_zero, mul_one, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, this,
    Complex.cpow_add _ _ (q_ne x)]

theorem laurent_eval_cpow_neg_add (p : Polynomial ℂ) (a : ℂ) : IsLaurentPolynomialInCpow x (fun s => p.eval ((x.q : ℂ) ^ (-(a + s)))) := by
  have h := IsLaurentPolynomialInCpow.isLaurentPolynomialInCpow_mul_polynomial (x := x) (IsLaurentPolynomialInCpow.const (x := x) 1)
    ⟨p.comp (Polynomial.C ((x.q : ℂ) ^ (-a)) * Polynomial.X), fun s => rfl⟩
  obtain ⟨r, N, hr⟩ := h
  refine ⟨r, N, fun s => ?_⟩
  rw [← hr s]
  have : -(a + s) = -a + -s := by ring
  simp only [Pi.mul_apply, one_mul, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, this, Complex.cpow_add _ _ (q_ne x)]

theorem exists_cpow_eq {y : ℂ} (hy : y ≠ 0) : ∃ s : ℂ, (x.q : ℂ) ^ (-s) = y := by
  have hq1 : (1 : ℝ) < x.q := by exact_mod_cast q_gt x
  have hl : Complex.log (x.q : ℂ) ≠ 0 := by
    rw [show ((x.q : ℂ)) = ((x.q : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log (by positivity)]
    exact_mod_cast (Real.log_pos hq1).ne'
  refine ⟨-(Complex.log y / Complex.log (x.q : ℂ)), ?_⟩
  rw [neg_neg, Complex.cpow_def_of_ne_zero (q_ne x), mul_div_cancel₀ _ hl, Complex.exp_log hy]

theorem poly_one {p : Polynomial ℂ} (h0 : p.coeff 0 = 1) (h : ∀ y : ℂ, y ≠ 0 → p.eval y ≠ 0) : p = 1 := by
  by_cases hd : p.degree = 0
  · rw [Polynomial.eq_C_of_degree_eq_zero hd, h0, Polynomial.C_1]
  · have hne : p ≠ 0 := fun h' => by simp [h'] at h0
    have hd' : p.degree ≠ 0 := hd
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root p hd'
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero, h0] at hy
      exact one_ne_zero hy
    exact absurd hy (h y hy0)
end ArtinGaloisProofs.LaurentFunctionalEquation
