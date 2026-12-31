import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open PowerSeries (coeff)
open scoped Polynomial

variable {K : Type} [NormedField K] [IsUltrametricDist K] {P Q : PowerSeries K}

theorem norm_coeff_mul_le_mul {M N : ℝ} (hP : ∀ i, ‖coeff i P‖ ≤ M) (hQ : ∀ i, ‖coeff i Q‖ ≤ N) (n : ℕ) :
    ‖coeff n (P * Q)‖ ≤ M * N := by
  rw [PowerSeries.coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty ⟨(0, n), by simp⟩
    fun x _ => norm_mul_le_of_le (hP _) (hQ _)

theorem exists_norm_coeff_mul_le (P Q : PowerSeries K) (n : ℕ) :
    ∃ i j, i + j = n ∧ ‖coeff n (P * Q)‖ ≤ ‖coeff i P‖ * ‖coeff j Q‖ := by
  obtain ⟨x, hx, h⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (t := Finset.HasAntidiagonal.antidiagonal n) ⟨(0, n), by simp⟩
    fun x => coeff x.1 P * coeff x.2 Q
  exact ⟨x.1, x.2, by simpa using hx, by rwa [PowerSeries.coeff_mul, ← norm_mul]⟩

theorem norm_coeff_derivative_le_succ (P : PowerSeries K) (i : ℕ) :
    ‖coeff i (PowerSeries.derivative (R := K) P)‖ ≤ ‖coeff (i + 1) P‖ := by
  rw [PowerSeries.coeff_derivative, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (by simpa using IsUltrametricDist.norm_natCast_le_one K (i + 1))

theorem norm_coeff_le_one_of_mul_eq_one (hP : ∀ i, ‖coeff i P‖ ≤ 1) (h₀ : P.constantCoeff = 1)
    (h : P * Q = 1) (n : ℕ) : ‖coeff n Q‖ ≤ 1 := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  have e := congrArg (coeff n) h
  rcases n with _ | n
  · exact le_of_eq (by simpa [h₀] using congrArg norm e)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ] at e
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, h₀, one_mul, PowerSeries.coeff_one,
    n.succ_ne_zero, ↓reduceIte] at e
  rw [eq_neg_of_add_eq_zero_left e, norm_neg]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x hx => ?_
  have : x.1 + x.2 = n := by simpa using hx
  exact (norm_mul_le_of_le (hP _) (ih _ (by omega))).trans (one_mul 1).le

theorem exists_one_le_norm_coeff_mul (hP : ∀ i, ‖coeff i P‖ ≤ 1) (hQ : ∀ i, ‖coeff i Q‖ ≤ 1)
    (hP' : ∃ i, 1 ≤ ‖coeff i P‖) (hQ' : ∃ i, 1 ≤ ‖coeff i Q‖) : ∃ i, 1 ≤ ‖coeff i (P * Q)‖ := by
  classical
  have h₁ : 1 ≤ ‖coeff (Nat.find hP') P * coeff (Nat.find hQ') Q‖ := by
    rw [norm_mul]
    exact one_le_mul_of_one_le_of_one_le (Nat.find_spec hP') (Nat.find_spec hQ')
  refine ⟨Nat.find hP' + Nat.find hQ', h₁.trans (Eq.ge ?_)⟩
  rw [PowerSeries.coeff_mul]
  refine congrArg NNReal.toReal ((NormedField.valuation (K := K)).map_sum_eq_of_lt
    (f := fun x : ℕ × ℕ => coeff x.1 P * coeff x.2 Q) (j := (Nat.find hP', Nat.find hQ'))
    (by simp) fun x hx => ?_)
  suffices h : ‖coeff x.1 P * coeff x.2 Q‖ < 1 from h.trans_le h₁
  rw [Finset.mem_sdiff, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton,
    Prod.ext_iff] at hx
  rw [norm_mul]
  obtain h | h : x.1 < Nat.find hP' ∨ x.2 < Nat.find hQ' := by omega
  · exact (mul_le_of_le_one_right (norm_nonneg _) (hQ _)).trans_lt (not_le.1 (Nat.find_min hP' h))
  · exact (mul_le_of_le_one_left (norm_nonneg _) (hP _)).trans_lt (not_le.1 (Nat.find_min hQ' h))

namespace Eisenstein

theorem exists_bound (hQ : Q ∈ Algebra.adjoin K[X] {P}) {M : ℝ} (hM : 0 ≤ M) :
    ∃ N, 0 ≤ N ∧ ∀ (ρ : ℝ) (n : ℕ), 0 ≤ ρ → ρ ≤ 1 → (∀ i ≤ n, ‖coeff i P‖ * ρ ^ i ≤ M) →
      ‖coeff n Q‖ * ρ ^ n ≤ N := by
  induction hQ using Algebra.adjoin_induction with
  | mem x hx => exact ⟨M, hM, fun ρ n _ _ h => hx ▸ h n le_rfl⟩
  | algebraMap q =>
    refine ⟨q.supNorm, q.supNorm_nonneg, fun ρ n h₀ h₁ _ => ?_⟩
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ h₀ h₁)).trans ?_
    simpa [PowerSeries.algebraMap_apply'] using q.le_supNorm n
  | add x y _ _ hx hy =>
    obtain ⟨⟨A, hA, hx⟩, B, hB, hy⟩ := And.intro hx hy
    refine ⟨A + B, add_nonneg hA hB, fun ρ n h₀ h₁ h => ?_⟩
    refine le_trans ?_ (add_le_add (hx ρ n h₀ h₁ h) (hy ρ n h₀ h₁ h))
    rw [← add_mul, map_add]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
  | mul x y _ _ hx hy =>
    obtain ⟨⟨A, hA, hx⟩, B, hB, hy⟩ := And.intro hx hy
    refine ⟨A * B, mul_nonneg hA hB, fun ρ n h₀ h₁ h => ?_⟩
    obtain ⟨i, j, rfl, hn⟩ := exists_norm_coeff_mul_le x y n
    refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
    rw [pow_add, mul_mul_mul_comm]
    exact mul_le_mul (hx ρ i h₀ h₁ fun l hl => h l (by omega)) (hy ρ j h₀ h₁ fun l hl => h l (by omega))
      (by positivity) hA

theorem exists_radius_of_recursion (hQ : Q ∈ Algebra.adjoin K[X] {P})
    (h : ∀ n, coeff (n + 1) P = coeff n Q) :
    ∃ ρ M : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ i, ‖coeff i P‖ * ρ ^ i ≤ M := by
  obtain ⟨N, hN, H⟩ := exists_bound hQ (M := max ‖coeff 0 P‖ 1) (by positivity)
  have h₀ : 0 < (N + 1)⁻¹ := by positivity
  have h₁ : (N + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨_, max ‖coeff 0 P‖ 1, h₀, h₁, fun n => ?_⟩
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  rcases n with _ | n
  · simp
  refine le_max_of_le_right ?_
  rw [h, pow_succ, ← mul_assoc, mul_inv_le_iff₀ (by positivity)]
  linarith [H _ n h₀.le h₁ fun i hi => ih i (by omega)]

omit [IsUltrametricDist K] in
theorem exists_simple_root [CharZero K] (hP : IsAlgebraic K[X] P) :
    ∃ F : K[X][X], F.aeval P = 0 ∧ F.derivative.aeval P ≠ 0 := by
  obtain ⟨F, h₀, hF⟩ := hP
  induction hn : F.natDegree using Nat.strong_induction_on generalizing F with | _ n ih => ?_
  have hd : 0 < F.natDegree := Polynomial.natDegree_pos_of_aeval_root h₀ hF fun q hq => by
    simpa [PowerSeries.algebraMap_apply'] using hq
  by_cases h : F.derivative.aeval P = 0
  · exact ih _ (hn ▸ Polynomial.natDegree_derivative_lt hd.ne') _
      (fun e => hd.ne' (Polynomial.derivative_eq_zero.1 e)) h rfl
  · exact ⟨F, hF, h⟩

omit [IsUltrametricDist K] in
theorem exists_recursion [CharZero K] (hP : IsAlgebraic K[X] P) :
    ∃ G : PowerSeries K, P ∈ Algebra.adjoin K[X] {G} ∧
      ∃ Q ∈ Algebra.adjoin K[X] {G}, ∀ n, coeff (n + 1) G = coeff n Q := by
  obtain ⟨F, hF, hF'⟩ := exists_simple_root hP
  have coe (q : K[X]) : algebraMap K[X] (PowerSeries K) q = q := by
    simp [PowerSeries.algebraMap_apply']
  have dvd {q : K[X]} {n : ℕ} (h : .X ^ n ∣ (q : PowerSeries K)) : .X ^ n ∣ q := by
    simpa [Polynomial.X_pow_dvd_iff, PowerSeries.X_pow_dvd_iff] using h
  obtain ⟨m, U, hU, hm⟩ : ∃ (m : ℕ) (U : PowerSeries K), U.constantCoeff ≠ 0 ∧
      .X ^ m * U = F.derivative.aeval P :=
    ⟨_, _, mt PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.1 hF',
      PowerSeries.X_pow_order_mul_divXPowOrder⟩
  obtain ⟨P₀, G, rfl⟩ : ∃ (P₀ : K[X]) (G : PowerSeries K), P = P₀ + .X ^ (m + 1) * G :=
    ⟨_, _, (P.eq_X_pow_mul_shift_add_trunc (m + 1)).trans (add_comm _ _)⟩
  let A := Algebra.adjoin K[X] {G}
  have hG : G ∈ A := Algebra.self_mem_adjoin_singleton _ _
  have hA (q : K[X]) : (q : PowerSeries K) ∈ A := coe q ▸ A.algebraMap_mem q
  have hy : .X ^ (m + 1) * G ∈ A := mul_mem (by simpa using hA (.X ^ (m + 1))) hG
  have taylor (F : K[X][X]) : ∃ R ∈ A, F.aeval (P₀ + .X ^ (m + 1) * G) =
      ↑(F.eval P₀) + ↑(F.derivative.eval P₀) * (.X ^ (m + 1) * G) + R * (.X ^ (m + 1) * G) ^ 2 := by
    obtain ⟨R, hR⟩ := (F.map (algebraMap _ A)).binomExpansion (algebraMap _ A P₀) ⟨_, hy⟩
    simp only [Polynomial.derivative_map, Polynomial.eval_map_algebraMap,
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at hR
    exact ⟨R, R.2, by simpa [coe, Polynomial.aeval_subalgebra_coe] using congrArg Subtype.val hR⟩
  obtain ⟨R, hR, e⟩ := taylor F
  obtain ⟨S, hS⟩ : ∃ S, ↑(F.derivative.eval P₀) = .X ^ m * (U - .X * S) := by
    obtain ⟨R', -, e'⟩ := taylor F.derivative
    exact ⟨↑(F.derivative.derivative.eval P₀) * G + R' * .X ^ (m + 1) * G ^ 2,
      by linear_combination -hm - e'⟩
  obtain ⟨u, hu⟩ := dvd ⟨_, hS⟩
  rw [hu, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X] at hS e
  have hu₀ : u.coeff 0 ≠ 0 := by
    have := congrArg PowerSeries.constantCoeff (PowerSeries.X_pow_mul_cancel hS)
    exact ne_of_eq_of_ne (by simpa using this) hU
  have e₁ : ↑(F.eval P₀) = .X ^ (2 * m + 1) * -(u * G + .X * R * G ^ 2) := by
    linear_combination hF - e
  obtain ⟨q, hq⟩ := dvd ⟨_, e₁⟩
  rw [hq, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X] at e₁
  have e₂ := PowerSeries.X_pow_mul_cancel e₁
  rw [← q.X_mul_divX_add, ← u.X_mul_divX_add] at e₂
  push_cast at e₂
  obtain ⟨H, hH, e₃⟩ : ∃ H ∈ A, .C (u.coeff 0) * G = .X * H - .C (q.coeff 0) :=
    ⟨-(q.divX + u.divX * G + R * G ^ 2),
      neg_mem (add_mem (add_mem (hA _) (mul_mem (hA _) hG)) (mul_mem hR (pow_mem hG 2))),
      by linear_combination e₂⟩
  refine ⟨G, add_mem (hA _) hy, _, mul_mem (hA (.C (u.coeff 0)⁻¹)) hH, fun n => ?_⟩
  simpa [eq_inv_mul_iff_mul_eq₀ hu₀] using congrArg (coeff (n + 1)) e₃

end Eisenstein

theorem exists_radius_of_isAlgebraic [CharZero K] (hP : IsAlgebraic K[X] P) :
    ∃ ρ > (0 : ℝ), ∀ i ≠ 0, ‖coeff i P‖ * ρ ^ i ≤ 1 := by
  obtain ⟨G, hG, Q, hQ, h⟩ := Eisenstein.exists_recursion hP
  obtain ⟨ρ, M, h₀, h₁, hM⟩ := Eisenstein.exists_radius_of_recursion hQ h
  obtain ⟨N, hN, H⟩ := Eisenstein.exists_bound hG (le_trans (by positivity) (hM 0))
  refine ⟨ρ / (N + 1), by positivity, fun i hi => ?_⟩
  rw [div_pow, ← mul_div_assoc, div_le_one (by positivity)]
  linarith [H ρ i h₀.le h₁ fun j _ => hM j, le_self_pow₀ (show 1 ≤ N + 1 by linarith) hi]

end MainClauses.AnabelianReciprocity.PadicSection.Forms
