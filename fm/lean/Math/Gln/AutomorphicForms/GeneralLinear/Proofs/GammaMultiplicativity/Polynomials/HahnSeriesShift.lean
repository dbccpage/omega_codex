import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RationalSeries.Coefficients
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.FirstRow.TateSeries

open Complex Polynomial Filter
open scoped Classical
open GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.HahnSeriesShift

theorem shiftL (a' : ℤ → ℂ) (N : ℕ) (h : ∀ e < -(N : ℤ), a' e = 0) :
    ls a' = HahnSeries.single (-(N : ℤ)) (1 : ℂ) * ((PowerSeries.mk fun ν : ℕ => a' ((ν : ℤ) - N) : PowerSeries ℂ) : LaurentSeries ℂ) := by
  ext e
  rw [GeneralLinearForms.Proofs₂.FirstRowTateSeries.laurentSeries_coeff_of_bddBelow (GeneralLinearForms.Proofs₂.FirstRowTateSeries.bdd_of h)]
  have := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (x := ((PowerSeries.mk fun ν : ℕ => a' ((ν : ℤ) - N) : PowerSeries ℂ) : LaurentSeries ℂ)) (a := e + N) (b := -(N : ℤ))
  rw [show e + (N : ℤ) + -(N : ℤ) = e by ring, one_mul] at this
  rw [this, PowerSeries.coeff_coe]
  split_ifs with hlt
  · exact h e (by omega)
  · rw [PowerSeries.coeff_mk]
    congr 1
    have : ((e + N).natAbs : ℤ) = e + N := Int.natAbs_of_nonneg (by omega)
    omega

theorem main : LaurentIdentityOfConvergentSums := by
  intro q₀ σ n c P Q hq hbd hsum
  have hq0 : (0 : ℝ) < q₀ := by linarith
  have hqc : (q₀ : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hl : 0 < Real.log q₀ := Real.log_pos hq
  have hlc : ((Real.log q₀ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  set a' : ℤ → ℂ := fun e => ((q₀ ^ ((e : ℝ) * (n + 1) / 2) : ℝ) : ℂ) * c e with ha'
  obtain ⟨e₀, he₀⟩ := hbd
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ e < -(N : ℤ), a' e = 0 := ⟨(-e₀).toNat, fun e he => by
    have : e < e₀ := by have := Int.self_le_toNat (-e₀); omega
    simp [ha', he₀ e this]⟩
  have hx : ∀ x : ℂ, x ≠ 0 → ‖x‖ < q₀ ^ (-σ) → HasSum (fun ν : ℕ => Q.eval x * (x ^ N)⁻¹ * (a' ((ν : ℤ) - N) * x ^ ν)) (P.eval x) := by
    intro x hx0 hxn
    set s : ℂ := -(Complex.log x) / (Real.log q₀ : ℂ) with hs
    have hqs : (q₀ : ℂ) ^ (-s) = x := by
      rw [Complex.cpow_def_of_ne_zero hqc, ← Complex.ofReal_log hq0.le, hs]
      have : ((Real.log q₀ : ℝ) : ℂ) * -(-(Complex.log x) / (Real.log q₀ : ℂ)) = Complex.log x := by field_simp
      rw [this, Complex.exp_log hx0]
    have hre : σ < s.re := by
      have h1 : ‖(q₀ : ℂ) ^ (-s)‖ = q₀ ^ (-s).re := Complex.norm_cpow_eq_rpow_re_of_pos hq0 _
      rw [hqs] at h1
      rw [h1, Real.rpow_lt_rpow_left_iff hq, neg_re] at hxn
      linarith
    have h := hsum s hre
    rw [hqs] at h
    have hE : ∀ e : ℤ, exp (-(s - (n + 1) / 2) * e * Real.log q₀) * c e = a' e * x ^ e := by
      intro e
      have h1 : x ^ e = exp (e * (Real.log q₀ * -s)) := by
        rw [Complex.exp_int_mul, ← hqs, Complex.cpow_def_of_ne_zero hqc, ← Complex.ofReal_log hq0.le]
      have h2 : ((q₀ ^ ((e : ℝ) * (n + 1) / 2) : ℝ) : ℂ) = exp (Real.log q₀ * ((e : ℂ) * (n + 1) / 2)) := by
        rw [Real.rpow_def_of_pos hq0, Complex.ofReal_exp]; push_cast; rfl
      rw [ha']
      simp only
      rw [h1, h2, mul_right_comm _ (c e), ← exp_add]
      congr 2; ring
    simp only [hE] at h
    have hinj : Function.Injective fun ν : ℕ => (ν : ℤ) - N := fun a b hab => by simpa using hab
    have h2 := (hinj.hasSum_iff (f := fun e : ℤ => Q.eval x * (a' e * x ^ e)) (fun e he => by
      have : e < -(N : ℤ) := by
        by_contra hge
        exact he ⟨(e + N).toNat, by simp only; have := Int.toNat_of_nonneg (show 0 ≤ e + N by omega); omega⟩
      simp [hN e this])).mpr h
    convert h2 using 2 with ν
    have : x ^ ((ν : ℤ) - N) = x ^ ν * (x ^ N)⁻¹ := by
      rw [zpow_sub₀ hx0, zpow_natCast, zpow_natCast, div_eq_mul_inv]
    simp only [Function.comp, this]
    ring
  by_cases hQ : Q = 0
  · have hP : P = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have hr : (0 : ℝ) < q₀ ^ (-σ) := Real.rpow_pos_of_pos hq0 _
      refine Set.Infinite.mono (s := Metric.ball (0 : ℂ) (q₀ ^ (-σ)) \ {0}) ?_ ?_
      · rintro x ⟨h1, h2⟩
        have := hx x h2 (by simpa using h1)
        rw [hQ] at this
        simp only [eval_zero, zero_mul] at this
        exact (this.unique hasSum_zero)
      · exact Set.Infinite.diff (infinite_of_mem_nhds (0 : ℂ) (Metric.ball_mem_nhds _ hr)) (Set.finite_singleton _)
    rw [hQ, hP]; simp
  · obtain ⟨R₀, hR₀⟩ := (Q.roots.toFinset.image fun z => ‖z‖⁻¹).exists_le
    have hR1 : 0 < |R₀| + 1 := by positivity
    have hne : ∀ x : ℂ, x ≠ 0 → ‖x‖ < (|R₀| + 1)⁻¹ → Q.eval x ≠ 0 := by
      intro x hx0 hxn h0
      have h1 : ‖x‖⁻¹ ≤ R₀ := hR₀ _ (Finset.mem_image_of_mem _ (Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr h0)))
      have h2 : |R₀| + 1 < ‖x‖⁻¹ := by
        rw [lt_inv_comm₀ hR1 (norm_pos_iff.mpr hx0)]; exact hxn
      linarith [le_abs_self R₀]
    have hρ : 0 < min (q₀ ^ (-σ)) (|R₀| + 1)⁻¹ := lt_min (Real.rpow_pos_of_pos hq0 _) (inv_pos.mpr hR1)
    have hS : ∀ x : ℂ, x ≠ 0 → ‖x‖ < min (q₀ ^ (-σ)) (|R₀| + 1)⁻¹ → HasSum (fun ν : ℕ => a' ((ν : ℤ) - N) * x ^ ν) ((Q.eval x * (x ^ N)⁻¹)⁻¹ * P.eval x) := by
      intro x hx0 hxn
      have h1 := hx x hx0 (lt_of_lt_of_le hxn (min_le_left _ _))
      have h2 : Q.eval x * (x ^ N)⁻¹ ≠ 0 := mul_ne_zero (hne x hx0 (lt_of_lt_of_le hxn (min_le_right _ _))) (inv_ne_zero (pow_ne_zero _ hx0))
      have := h1.mul_left (Q.eval x * (x ^ N)⁻¹)⁻¹
      have e : (fun ν : ℕ => (Q.eval x * (x ^ N)⁻¹)⁻¹ * (Q.eval x * (x ^ N)⁻¹ * (a' ((ν : ℤ) - N) * x ^ ν))) = fun ν : ℕ => a' ((ν : ℤ) - N) * x ^ ν := by
        funext ν
        rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
      rwa [e] at this
    have key := GeneralLinearForms.Proofs₂.RationalSeriesExtension.coef_of_eq Q (X ^ N * P) (fun ν : ℕ => a' ((ν : ℤ) - N)) _ hρ
      (fun x hxn => by
        by_cases hx0 : x = 0
        · subst hx0
          exact summable_of_ne_finset_zero (s := {0}) fun ν hν => by
            have : ν ≠ 0 := by simpa using hν
            simp [this]
        · exact (hS x hx0 hxn).summable)
      (fun x hx0 hxn => by
        rw [(hS x hx0 hxn).tsum_eq, eval_mul, eval_pow, eval_X]
        have h2 := hne x hx0 (lt_of_lt_of_le hxn (min_le_right _ _))
        have h3 : x ^ N ≠ 0 := pow_ne_zero _ hx0
        field_simp)
    rw [shiftL a' N hN, mul_left_comm, ← PowerSeries.coe_mul, key]
    rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_X, ← mul_assoc, HahnSeries.single_pow,
      HahnSeries.single_mul_single]
    simp

end GeneralLinearForms.Proofs₂.HahnSeriesShift
