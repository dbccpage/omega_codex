import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntegralShift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction

theorem small (Q : ℂ[X]) (hQ : Q ≠ 0) : ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ, w ≠ 0 → ‖w‖ < δ → Q.eval w ≠ 0 := by
  obtain ⟨Q₁, h1, h2⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ 0
  have h0 : Q₁.eval 0 ≠ 0 := fun h => h2 (Polynomial.dvd_iff_isRoot.2 h)
  have hc := Q₁.continuous.continuousAt.eventually_ne (x := 0) h0
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 hc
  refine ⟨δ, hδ, fun w hw hwd => ?_⟩
  rw [h1, Polynomial.eval_mul, Polynomial.eval_pow]
  refine mul_ne_zero (pow_ne_zero _ (by simpa using hw)) (hb (by simpa using hwd))

variable {k : Type} [Field k] [NumberField k]

theorem qsE (v : Pl k) (hq : 0 < q v) (s : ℂ) : qs v s = exp (-s * Real.log (q v)) := by
  unfold qs
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hq.ne'), ← Complex.ofReal_log hq.le]; ring_nf

theorem main : AdelicAnalysis.St_bas → NumberFieldPlaces.St_q1 → St_shift := by
  intro _ hq1 k _ _ v n t P Q ζ ⟨hQ, σR, hR⟩ hζ
  have hq2 : 2 ≤ q v := (hq1 k).1 v
  have hq : 0 < q v := by linarith
  have hL : 0 < Real.log (q v) := Real.log_pos (by linarith)
  have hLc : (Real.log (q v) : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  obtain ⟨δ, hδ, hsm⟩ := small Q hQ
  set θ : ℝ := -(Complex.arg ζ) / Real.log (q v) with hθ
  have hζe : exp (-(θ * I) * Real.log (q v)) = ζ := by
    have : -((θ : ℂ) * I) * Real.log (q v) = Complex.arg ζ * I := by
      rw [hθ]; push_cast; field_simp
    rw [this]
    have := Complex.norm_mul_exp_arg_mul_I ζ
    rw [hζ] at this; simpa using this
  have hζ0 : ζ ≠ 0 := by intro h; simp [h] at hζ
  have core : ∀ s₁ : ℂ, σR < s₁.re → Q.eval (ζ * qs v s₁) ≠ 0 → ∑' e : ℤ, ζ ^ e * qe v n s₁ e * t e = P.eval (ζ * qs v s₁) / Q.eval (ζ * qs v s₁) := by
    intro s₁ hs hne
    have h := hR (s₁ + θ * I) (by simpa using hs)
    have e1 : qs v (s₁ + θ * I) = ζ * qs v s₁ := by
      rw [qsE v hq, qsE v hq, ← hζe, ← Complex.exp_add]; congr 1; ring
    have e2 : ∀ e : ℤ, qe v n (s₁ + θ * I) e = ζ ^ e * qe v n s₁ e := by
      intro e
      unfold qe
      rw [← hζe, ← Complex.exp_int_mul, ← Complex.exp_add]; congr 1; ring
    rw [e1] at h
    simp only [e2] at h
    have h' := h.mul_left (Q.eval (ζ * qs v s₁))⁻¹
    have : (fun e : ℤ => (Q.eval (ζ * qs v s₁))⁻¹ * (Q.eval (ζ * qs v s₁) * (ζ ^ e * qe v n s₁ e * t e))) = fun e => ζ ^ e * qe v n s₁ e * t e := by
      funext e; field_simp
    rw [this] at h'
    rw [h'.tsum_eq]; field_simp
  have hcj : ∀ s : ℂ, qs v (conj s) = conj (qs v s) := by
    intro s
    rw [qsE v hq, qsE v hq, ← Complex.exp_conj]; congr 1; simp
  have hnorm : ∀ s : ℂ, -(Real.log δ) / Real.log (q v) < s.re → ‖qs v s‖ < δ := by
    intro s hs
    rw [qsE v hq, Complex.norm_exp]
    have : (-s * (Real.log (q v) : ℂ)).re = -s.re * Real.log (q v) := by simp
    rw [this, ← Real.exp_log hδ, Real.exp_lt_exp]
    rw [div_lt_iff₀ hL] at hs; linarith
  have hq0 : ∀ s : ℂ, qs v s ≠ 0 := fun s => by rw [qsE v hq]; exact Complex.exp_ne_zero _
  refine ⟨max σR (-(Real.log δ) / Real.log (q v)), fun s hs => ?_⟩
  have hs1 : σR < s.re := lt_of_le_of_lt (le_max_left _ _) hs
  have hs2 := hnorm s (lt_of_le_of_lt (le_max_right _ _) hs)
  have n1 : Q.eval (ζ * qs v s) ≠ 0 := hsm _ (mul_ne_zero hζ0 (hq0 s)) (by rw [norm_mul, hζ, one_mul]; exact hs2)
  have n2 : Q.eval (ζ * conj (qs v s)) ≠ 0 := hsm _ (mul_ne_zero hζ0 (by simpa using hq0 s)) (by rw [norm_mul, hζ, one_mul, Complex.norm_conj]; exact hs2)
  refine ⟨n1, n2, core s hs1 n1, ?_⟩
  have := core (conj s) (by simpa using hs1) (by rw [hcj]; exact n2)
  rwa [hcj] at this

end GeneralLinearForms.Proofs₂.LocalIntegralShift
