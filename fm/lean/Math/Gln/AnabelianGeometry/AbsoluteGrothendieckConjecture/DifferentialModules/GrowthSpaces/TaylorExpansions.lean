import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GrowthSpaces.LeibnizRules

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r : ℕ}

namespace Point
variable (y : Point CC μ0 r)

theorem gr_aeval_monomial_apply (n : ℕ) (c : CC) (w : Fin r → y.Ψ) :
    aeval y.na (monomial n c) w = c • (y.na ^ n) w := by
  rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]

theorem gr_aeval_smul (P : CC[X]) (N : ℕ) (hN : P.natDegree < N) (f : y.Ψ) (w : Fin r → y.Ψ) :
    aeval y.na P (f • w) =
      ∑ k ∈ Finset.range N, (⇑y.D)^[k] f • aeval y.na (hasseDeriv k P) w := by
  have key : ∀ n ∈ Finset.range N, aeval y.na (monomial n (P.coeff n)) (f • w) =
      ∑ k ∈ Finset.range N,
        (⇑y.D)^[k] f • aeval y.na (hasseDeriv k (monomial n (P.coeff n))) w := by
    intro n hn
    rw [Finset.mem_range] at hn
    have hna : y.na ^ n = y.sh 0 ^ n := by rw [gr_sh_zero]
    rw [gr_aeval_monomial_apply, hna, gr_sh_pow_smul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
    rw [← Finset.sum_subset (Finset.range_subset_range.2 (Nat.succ_le_of_lt hn))]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hasseDeriv_monomial, gr_aeval_monomial_apply, gr_sh_zero,
        ← Nat.cast_smul_eq_nsmul y.Ψ, ← algebraMap_smul y.Ψ (P.coeff n),
        ← algebraMap_smul y.Ψ ((n.choose k : CC) * P.coeff n)]
      simp only [smul_smul, map_mul, map_natCast]
      congr 1
      ring
    · intro k _ hk
      rw [Finset.mem_range, not_lt] at hk
      rw [hasseDeriv_monomial, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  conv_lhs => rw [as_sum_range' P N hN]
  rw [map_sum, LinearMap.sum_apply, Finset.sum_congr rfl key, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => rw [as_sum_range' P N hN]
  rw [map_sum, map_sum, LinearMap.sum_apply, Finset.smul_sum]

theorem gr_aeval_eq_taylor (x : CC) (P : CC[X]) :
    aeval y.na P = aeval (y.sh x) (taylor x P) := by
  have hP : P = (taylor x P).comp (X - C x) := by
    rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
  conv_lhs => rw [hP]
  rw [aeval_comp]
  congr 1
  simp [sh, Algebra.algebraMap_eq_smul_one]

theorem gr_aeval_bound (x : CC) (P : CC[X]) (lam M B : ℝ) (u : Fin r → y.Ψ)
    (hu : ∀ n, ‖(y.sh x ^ n) u‖ ≤ M * lam ^ n) (hP : ∀ n, ‖(taylor x P).coeff n‖ * lam ^ n ≤ B) :
    ‖aeval y.na P u‖ ≤ M * B := by
  have hM : 0 ≤ M := by
    have h := hu 0
    simp only [pow_zero, Module.End.one_apply, mul_one] at h
    exact (norm_nonneg _).trans h
  have hB : 0 ≤ B := by
    have h := hP 0
    simp only [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  rw [gr_aeval_eq_taylor y x, aeval_eq_sum_range, LinearMap.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hM hB) fun n _ => ?_
  rw [LinearMap.smul_apply]
  refine (norm_smul_le _ _).trans ?_
  calc ‖(taylor x P).coeff n‖ * ‖(y.sh x ^ n) u‖
        ≤ ‖(taylor x P).coeff n‖ * (M * lam ^ n) :=
          mul_le_mul_of_nonneg_left (hu n) (norm_nonneg _)
    _ = M * (‖(taylor x P).coeff n‖ * lam ^ n) := by ring
    _ ≤ M * B := mul_le_mul_of_nonneg_left (hP n) hM

theorem gr_shift_bound (x x' : CC) (m : ℕ) (u : Fin r → y.Ψ) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i l : ℕ, i + l = m → ‖x - x'‖ ^ l * ‖(y.sh x ^ i) u‖ ≤ R) :
    ‖(y.sh x' ^ m) u‖ ≤ R := by
  have he : y.sh x' = y.sh x + (x - x') • (1 : Module.End CC (Fin r → y.Ψ)) := by
    simp only [sh, sub_smul]
    abel
  have hc : Commute (y.sh x) ((x - x') • (1 : Module.End CC (Fin r → y.Ψ))) :=
    (Commute.one_right _).smul_right _
  let ev : Module.End CC (Fin r → y.Ψ) →+ (Fin r → y.Ψ) :=
    { toFun := fun T => T u, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hev : ∀ T, ev T = T u := fun _ => rfl
  rw [he, hc.add_pow', ← hev, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hR fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  rw [map_nsmul]
  refine (IsUltrametricDist.norm_nsmul_le _ _).trans ?_
  rw [hev, _root_.smul_pow, one_pow, Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
    map_smul, norm_smul, norm_pow]
  exact h q.1 q.2 hq

theorem gr_smul_bound (x : CC) (f : y.Ψ) (v : Fin r → y.Ψ) {K s : ℝ} (hs : μ0 ≤ s)
    (hv : ∀ n, ‖(y.sh x ^ n) v‖ ≤ K * s ^ n) (n : ℕ) :
    ‖(y.sh x ^ n) (f • v)‖ ≤ ‖f‖ * K * s ^ n := by
  have hK : 0 ≤ K := by
    have h := hv 0
    simp only [pow_zero, Module.End.one_apply, mul_one] at h
    exact (norm_nonneg _).trans h
  have h0 := y.point_derivation_bound_nonneg
  have hs0 : 0 ≤ s := h0.trans hs
  rw [gr_sh_pow_smul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (mul_nonneg (norm_nonneg _) hK) (pow_nonneg hs0 _)) fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  refine (IsUltrametricDist.norm_nsmul_le _ _).trans ?_
  refine (norm_smul_le _ _).trans ?_
  calc ‖(⇑y.D)^[q.1] f‖ * ‖(y.sh x ^ q.2) v‖ ≤ (μ0 ^ q.1 * ‖f‖) * (K * s ^ q.2) :=
        mul_le_mul (y.gr_D_iter_le f q.1) (hv q.2) (norm_nonneg _)
          (mul_nonneg (pow_nonneg h0 _) (norm_nonneg _))
    _ ≤ (s ^ q.1 * ‖f‖) * (K * s ^ q.2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hs _)
          (norm_nonneg _)) (mul_nonneg hK (pow_nonneg hs0 _))
    _ = ‖f‖ * K * s ^ n := by rw [← hq, pow_add]; ring

end Point

variable [IsUltrametricDist CC]

theorem polynomialBoundedOnDiscs_hasseDeriv {Γ : Finset CC} {μ : ℝ} {P : CC[X]} {B : ℝ} (hμ : 0 < μ) (h : PolynomialBoundedOnDiscs Γ μ P B)
    (k : ℕ) : PolynomialBoundedOnDiscs Γ μ (hasseDeriv k P) (B / μ ^ k) := by
  intro γ hγ n
  have e : (taylor γ (hasseDeriv k P)).coeff n =
      (n + k).choose n • (taylor γ P).coeff (n + k) := by
    rw [taylor_coeff, taylor_coeff, ← LinearMap.comp_apply, hasseDeriv_comp, LinearMap.smul_apply,
      eval_smul]
  rw [e, le_div_iff₀ (pow_pos hμ k)]
  calc ‖(n + k).choose n • (taylor γ P).coeff (n + k)‖ * μ ^ n * μ ^ k
        ≤ ‖(taylor γ P).coeff (n + k)‖ * μ ^ (n + k) := by
          rw [mul_assoc, ← pow_add]
          exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_nsmul_le _ _) (by positivity)
    _ ≤ B := h γ hγ (n + k)

theorem polynomialBoundedOnDiscs_of_cover {Γ Γ' : Finset CC} {μ μ' : ℝ} {P : CC[X]} {B : ℝ} (hμ : 0 < μ) (hμμ : μ ≤ μ')
    (hΓ : ∀ x ∈ Γ, ∃ x' ∈ Γ', ‖x - x'‖ ≤ μ') (h : PolynomialBoundedOnDiscs Γ' μ' P B) : PolynomialBoundedOnDiscs Γ μ P B := by
  intro γ hγ k
  obtain ⟨γ', hγ', hd⟩ := hΓ γ hγ
  have hB : 0 ≤ B := by
    have h0 := h γ' hγ' 0
    simp only [pow_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have ht : taylor γ P = taylor (γ - γ') (taylor γ' P) := by rw [taylor_taylor, sub_add_cancel]
  have hμk : 0 < μ ^ k := pow_pos hμ k
  rw [ht, taylor_coeff, eval_eq_sum_range, ← le_div_iff₀ hμk]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hB hμk.le)
    fun n _ => ?_
  rw [hasseDeriv_coeff, le_div_iff₀ hμk, norm_mul, norm_mul, norm_pow]
  have h1 : ‖(((n + k).choose k : ℕ) : CC)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
  have hμ' : 0 ≤ μ' := hμ.le.trans hμμ
  calc ‖(((n + k).choose k : ℕ) : CC)‖ * ‖(taylor γ' P).coeff (n + k)‖ * ‖γ - γ'‖ ^ n * μ ^ k
        ≤ 1 * ‖(taylor γ' P).coeff (n + k)‖ * μ' ^ n * μ' ^ k := by gcongr
    _ = ‖(taylor γ' P).coeff (n + k)‖ * μ' ^ (n + k) := by ring
    _ ≤ B := h γ' hγ' (n + k)

end
end AbsoluteGrothendieck.DifferentialModuleFamily
