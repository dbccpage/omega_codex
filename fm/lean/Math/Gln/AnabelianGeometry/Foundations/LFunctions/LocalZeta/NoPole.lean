import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.LocalNorms
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HeckeRootBound.CompleteSymmetricNonzero
noncomputable section
open Classical PowerSeries Filter Topology ComplexOrder
namespace PadicSections.G.FunctionFieldLanglands.Lo
open HeckeRootBoundMain

private theorem psm_bind_mul_conj_nonneg (β : Multiset ℂ) (n : ℕ) : 0 ≤ psm (β.bind fun x => β.map fun y => x * (starRingEnd ℂ) y) n := by
  have : psm (β.bind fun x => β.map fun y => x * (starRingEnd ℂ) y) n = psm β n * (starRingEnd ℂ) (psm β n) := by
    simp only [psm, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp, mul_pow, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right,
      map_multiset_sum, map_pow]
  rw [this, Complex.mul_conj']
  exact_mod_cast sq_nonneg ‖psm β n‖

private theorem inv_pos' (M : Multiset ℂ) (hM : ∀ n, 0 ≤ psm M n) (H : ℂ⟦X⟧) (h : H * eB M = 1) (n : ℕ) : 0 ≤ coeff n H := by
  have ode : X * derivative (R := ℂ) H = H * pB M := by
    have := congrArg (derivative (R := ℂ)) h
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at this
    simp only [smul_eq_mul] at this
    linear_combination (H * X) * this - H ^ 2 * X_mul_derivative_eB M + (H * pB M - X * derivative (R := ℂ) H) * h
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · have := congrArg constantCoeff h
      rw [map_mul, constantCoeff_eB, mul_one, map_one] at this
      simp [this]
    have := congrArg (coeff (n + 1)) ode
    rw [coeff_succ_X_mul, coeff_derivative, coeff_mul] at this
    have h1 : 0 ≤ coeff (n + 1) H * ((n : ℂ) + 1) := by
      rw [this]
      refine Finset.sum_nonneg ?_
      rintro ⟨i, j⟩ hij
      have : i + j = n + 1 := by simpa using hij
      rcases j with _ | j
      · simp only [pB, coeff_mk, if_true, mul_zero, le_refl]
      · exact mul_nonneg (ih i (by omega)) (by simpa [pB] using hM _)
    have h2 : (0 : ℂ) ≤ ((n : ℂ) + 1)⁻¹ := by
      have : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
      simpa only [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using Complex.zero_le_real.2 this
    have := mul_nonneg h1 h2
    rwa [mul_inv_cancel_right₀ (by exact_mod_cast Nat.succ_ne_zero n)] at this

theorem noPole_holds : NoPole := by
  intro a β I q c C d n₀ hd hq hc ha ha' hI hC x hx
  have hd' : d ≠ 0 := by omega
  have q0 : 0 < q := by linarith
  let M := β.bind fun x => β.map fun y => x * (starRingEnd ℂ) y
  let H : ℂ⟦X⟧ := (M.map fun a => (mk fun n => a ^ n : ℂ⟦X⟧)).prod
  have hH : H * eB M = 1 := by
    rw [mul_comm, eB, ← Multiset.prod_map_mul]; simp [geo]
  have hp := inv_pos' M (psm_bind_mul_conj_nonneg β) H hH
  have e1 : (β.bind fun x => β.map fun y => 1 - PowerSeries.C (x * (starRingEnd ℂ) y) * X ^ d).prod = expand d hd' (eB M) := by
    simp only [eB, M, map_multiset_prod, Multiset.map_bind, Multiset.map_map, Function.comp, map_sub, map_one, map_mul (expand d hd'), expand_C, expand_X]
  have e2 : I = expand d hd' H * mk fun n => (a n : ℂ) := by
    rw [← hI, e1, mul_left_comm, ← map_mul, hH, map_one, mul_one]
  have t : Tendsto (fun m => ‖coeff m H‖ / (q ^ d) ^ m) atTop (𝓝 0) := by
    refine Summable.tendsto_atTop_zero (summable_of_sum_range_le (c := C / c) (fun _ => by positivity) fun N => ?_)
    have b : ∑ m ∈ Finset.range N, coeff m H * (a (n₀ + d * N - d * m) : ℂ) ≤ coeff (n₀ + d * N) I := by
      rw [e2, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg (s := (Finset.range N).image (d * ·)) ?_ ?_)
      · rw [Finset.sum_image fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left (by omega) e]
        simp only [coeff_expand_mul, coeff_mk]
      · intro i hi
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hi
        have := Nat.mul_le_mul_left d (Finset.mem_range.1 hm).le
        exact Finset.mem_range.2 (by omega)
      · intro i _ _
        refine mul_nonneg ?_ (by rw [coeff_mk]; exact_mod_cast ha _)
        rw [coeff_expand]; split_ifs
        · exact hp _
        · exact le_rfl
    have b' := ((Complex.le_def.1 b).1.trans (Complex.re_le_norm _)).trans (hC _)
    rw [le_div_iff₀ hc, ← mul_le_mul_iff_left₀ (pow_pos q0 (n₀ + d * N))]
    refine le_trans ?_ b'
    rw [Complex.re_sum, mul_assoc, Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm => ?_
    have := Nat.mul_le_mul_left d (Finset.mem_range.1 hm).le
    rw [Complex.re_mul_ofReal, Complex.re_eq_norm.2 (hp m)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (ha' _ (by omega)) (norm_nonneg _))
    rw [pow_sub₀ _ q0.ne' (by omega), ← pow_mul]; ring
  by_contra hn
  have hn : q ^ d ≤ ‖x * (starRingEnd ℂ) x‖ := by rw [norm_mul, Complex.norm_conj, ← pow_two]; exact not_lt.1 hn
  obtain ⟨Q, r, n₁, c', c0, hL⟩ := pole H 0 M (x * (starRingEnd ℂ) x) (norm_pos_iff.1 ((pow_pos q0 d).trans_le hn))
    (Multiset.mem_bind.2 ⟨x, hx, Multiset.mem_map.2 ⟨x, hx, rfl⟩⟩) (by simp) (by rw [hH]; simp [eB])
  have t' : Tendsto (fun m => coeff m H / (x * (starRingEnd ℂ) x) ^ m) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) t
    rw [norm_div, norm_pow]; gcongr
  have t2 := tendsto_finsetSum (Finset.range (r + 1)) fun i _ => (t'.comp (tendsto_sub_atTop_nat i)).const_mul (Q i)
  simp only [mul_zero, Finset.sum_const_zero] at t2
  exact c0 (tendsto_const_nhds_iff.1 (t2.congr' (eventually_atTop.2 ⟨n₁, hL⟩)))
end PadicSections.G.FunctionFieldLanglands.Lo
