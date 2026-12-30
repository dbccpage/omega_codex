import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GodementJacquet.EulerProductConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem Pne (v : Pl k) (hq : 1 < q v) (n : ℕ) (c : ℤ → ℂ) (P Q : ℂ[X]) (hR : Rep v n c P Q) (e₀ : ℤ) (h0 : ∀ e < e₀, c e = 0) (hc : c ≠ 0) : P ≠ 0 := by
  rintro rfl
  obtain ⟨hQ, σ, hs⟩ := hR
  obtain ⟨δ, hδ, hsm⟩ := LocalIntegralShift.small Q hQ
  have hL : 0 < Real.log (q v) := Real.log_pos hq
  have hq0 : 0 < q v := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ((n : ℝ) + 1) / 2 := ⟨_, rfl⟩
  have hmc : (m : ℂ) = ((n : ℂ) + 1) / 2 := by rw [hm]; push_cast; ring
  have hLc : (Real.log (q v) : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have key : ∀ x : ℂ, x ≠ 0 → ‖x‖ < min (Real.exp ((m - σ) * Real.log (q v))) (δ * Real.exp (m * Real.log (q v))) →
      HasSum (fun ν : ℕ => c (e₀ + ν) * x ^ ν) 0 := by
    intro x hx hxl
    obtain ⟨s, hsd⟩ : ∃ s : ℂ, s = m - Complex.log x / Real.log (q v) := ⟨_, rfl⟩
    have hre : s.re = m - Real.log ‖x‖ / Real.log (q v) := by
      rw [hsd, Complex.sub_re, Complex.ofReal_re, Complex.div_ofReal_re, Complex.log_re]
    have h1 : σ < s.re := by
      rw [hre]
      have t1 : Real.log ‖x‖ < (m - σ) * Real.log (q v) := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hx)).2 (lt_of_lt_of_le hxl (min_le_left _ _))
      have t2 : Real.log ‖x‖ / Real.log (q v) < m - σ := by rw [div_lt_iff₀ hL]; exact t1
      linarith
    have hqe : ∀ e : ℤ, qe v n s e = x ^ e := by
      intro e
      unfold qe
      have t : -(s - ((n : ℂ) + 1) / 2) * e * Real.log (q v) = e * Complex.log x := by
        rw [hsd, ← hmc]; field_simp; ring
      rw [t, Complex.exp_int_mul, Complex.exp_log hx]
    have hqs : qs v s = x * Complex.exp ((-(m * Real.log (q v)) : ℝ) : ℂ) := by
      rw [LocalIntegralShift.qsE v hq0]
      have t : -s * Real.log (q v) = Complex.log x + ((-(m * Real.log (q v)) : ℝ) : ℂ) := by
        rw [hsd]; push_cast; field_simp; ring
      rw [t, Complex.exp_add, Complex.exp_log hx]
    have hQ0 : Q.eval (qs v s) ≠ 0 := by
      apply hsm
      · rw [hqs]; exact mul_ne_zero hx (Complex.exp_ne_zero _)
      · rw [hqs, norm_mul, Complex.norm_exp_ofReal, Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]
        exact lt_of_lt_of_le hxl (min_le_right _ _)
    have h2 := (hs s h1).mul_left (Q.eval (qs v s))⁻¹
    have h3 : HasSum (fun e : ℤ => x ^ e * c e) 0 := by
      have e1 : (fun e : ℤ => (Q.eval (qs v s))⁻¹ * (Q.eval (qs v s) * (qe v n s e * c e))) = fun e : ℤ => x ^ e * c e := by
        funext e; rw [hqe, ← mul_assoc, inv_mul_cancel₀ hQ0, one_mul]
      rw [e1] at h2
      simpa using h2
    have hinj : Function.Injective (fun ν : ℕ => e₀ + (ν : ℤ)) := fun a b h => by simpa using h
    have h4 : HasSum ((fun e : ℤ => x ^ e * c e) ∘ fun ν : ℕ => e₀ + (ν : ℤ)) 0 := by
      refine (hinj.hasSum_iff fun e he => ?_).2 h3
      by_cases hlt : e < e₀
      · rw [h0 e hlt, mul_zero]
      · exact absurd ⟨(e - e₀).toNat, by show e₀ + ((e - e₀).toNat : ℤ) = e; omega⟩ he
    have h5 := h4.mul_left (x ^ (-e₀))
    rw [mul_zero] at h5
    have e2 : (fun i : ℕ => x ^ (-e₀) * ((fun e : ℤ => x ^ e * c e) ∘ fun ν : ℕ => e₀ + (ν : ℤ)) i) = fun ν : ℕ => c (e₀ + ν) * x ^ ν := by
      funext ν
      simp only [Function.comp]
      rw [zpow_add₀ hx, zpow_natCast, _root_.zpow_neg, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hx), one_mul, mul_comm]
    rw [e2] at h5; exact h5
  have hρ : 0 < min (Real.exp ((m - σ) * Real.log (q v))) (δ * Real.exp (m * Real.log (q v))) :=
    lt_min (Real.exp_pos _) (mul_pos hδ (Real.exp_pos _))
  have hall := RationalSeriesExtension.uniq (fun ν : ℕ => c (e₀ + ν)) _ hρ (fun x hx => by
    by_cases hx0 : x = 0
    · refine summable_of_ne_finset_zero (s := {0}) fun ν hν => ?_
      rw [hx0, zero_pow (by simpa using hν), mul_zero]
    · exact (key x hx0 hx).summable) (fun x hx0 hx => (key x hx0 hx).tsum_eq)
  apply hc
  funext e
  by_cases hlt : e < e₀
  · exact h0 e hlt
  · have := hall (e - e₀).toNat
    have e3 : e₀ + ((e - e₀).toNat : ℤ) = e := by omega
    simpa only [e3, Pi.zero_apply] using this
