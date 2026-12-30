import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalFunctionalEquation.TruncatedCharacter
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalIntegrals.Shift
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RationalSeries.Coefficients
import Gln.AutomorphicForms.GeneralLinear.LocalLevelBound.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelPolarisation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k]

theorem repAdd {v : Pl k} {n : ℕ} {t₁ t₂ : ℤ → ℂ} {P₁ Q₁ P₂ Q₂ : ℂ[X]} (h₁ : Rep v n t₁ P₁ Q₁) (h₂ : Rep v n t₂ P₂ Q₂) (a b : ℂ) :
    Rep v n (fun e => a * t₁ e + b * t₂ e) (Polynomial.C a * P₁ * Q₂ + Polynomial.C b * P₂ * Q₁) (Q₁ * Q₂) := by
  obtain ⟨hQ₁, σ₁, hs₁⟩ := h₁
  obtain ⟨hQ₂, σ₂, hs₂⟩ := h₂
  refine ⟨mul_ne_zero hQ₁ hQ₂, max σ₁ σ₂, fun s hσ => ?_⟩
  have k₁ := (hs₁ s (lt_of_le_of_lt (le_max_left _ _) hσ)).mul_left (a * Q₂.eval (qs v s))
  have k₂ := (hs₂ s (lt_of_le_of_lt (le_max_right _ _) hσ)).mul_left (b * Q₁.eval (qs v s))
  have := k₁.add k₂
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  have e1 : (fun e : ℤ => Q₁.eval (qs v s) * Q₂.eval (qs v s) * (qe v n s e * (a * t₁ e + b * t₂ e))) = fun e => a * Q₂.eval (qs v s) * (Q₁.eval (qs v s) * (qe v n s e * t₁ e)) + b * Q₁.eval (qs v s) * (Q₂.eval (qs v s) * (qe v n s e * t₂ e)) := by
    funext e; ring
  have e2 : a * P₁.eval (qs v s) * Q₂.eval (qs v s) + b * P₂.eval (qs v s) * Q₁.eval (qs v s) = a * Q₂.eval (qs v s) * P₁.eval (qs v s) + b * Q₁.eval (qs v s) * P₂.eval (qs v s) := by ring
  rw [e1, e2]; exact this

theorem repInj {v : Pl k} (hq : 1 < q v) {n : ℕ} {d : ℤ → ℂ} {Q : ℂ[X]} (e₀ : ℤ) (h0 : ∀ e < e₀, d e = 0) (h : Rep v n d 0 Q) : ∀ e, d e = 0 := by
  obtain ⟨hQ, σ, hs⟩ := h
  obtain ⟨δ, hδ, hsm⟩ := LocalIntegralShift.small Q hQ
  have hq0 : 0 < q v := by linarith
  have hL : 0 < Real.log (q v) := Real.log_pos hq
  have hLc : (Real.log (q v) : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  set L : ℝ := Real.log (q v) with hLd
  set c₀ : ℝ := ((n : ℝ) + 1) / 2 with hc₀
  set ρ : ℝ := min (Real.exp ((c₀ - σ) * L)) (δ * Real.exp (c₀ * L)) with hρ
  have hρ0 : 0 < ρ := lt_min (Real.exp_pos _) (mul_pos hδ (Real.exp_pos _))
  have key : ∀ w : ℂ, w ≠ 0 → ‖w‖ < ρ → HasSum (fun ν : ℕ => d (e₀ + ν) * w ^ ν) 0 := by
    intro w hw hwρ
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
    set s : ℂ := (c₀ : ℂ) - Complex.log w / L with hsd
    have hcc : (c₀ : ℂ) = ((n : ℂ) + 1) / 2 := by rw [hc₀]; push_cast; ring
    have hw' : exp (-(s - ((n : ℂ) + 1) / 2) * L) = w := by
      have : -(s - ((n : ℂ) + 1) / 2) * (L : ℂ) = Complex.log w := by rw [hsd, hcc]; field_simp; ring
      rw [this, Complex.exp_log hw]
    have hre : s.re = c₀ - Real.log ‖w‖ / L := by
      rw [hsd, Complex.sub_re, Complex.ofReal_re, Complex.div_ofReal_re, Complex.log_re]
    have l1 : Real.log ‖w‖ < (c₀ - σ) * L := (Real.log_lt_iff_lt_exp hw0).2 (lt_of_lt_of_le hwρ (min_le_left _ _))
    have h1 : σ < s.re := by
      rw [hre]
      have : Real.log ‖w‖ / L < c₀ - σ := by rw [div_lt_iff₀ hL]; exact l1
      linarith
    have hqs : qs v s = exp (-(c₀ : ℂ) * L) * w := by
      rw [LocalIntegralShift.qsE v hq0, ← hLd]
      conv_rhs => rw [← hw']
      rw [← Complex.exp_add, hcc]; congr 1; ring
    have hne : Q.eval (qs v s) ≠ 0 := by
      apply hsm
      · rw [hqs]; exact mul_ne_zero (Complex.exp_ne_zero _) hw
      · rw [hqs, norm_mul, Complex.norm_exp]
        have e1 : (-(c₀ : ℂ) * L).re = -(c₀ * L) := by simp
        rw [e1, Real.exp_neg]
        have := lt_of_lt_of_le hwρ (min_le_right _ _)
        rw [inv_mul_lt_iff₀ (Real.exp_pos _)]; linarith
    have h2 := (hs s h1).mul_left (Q.eval (qs v s))⁻¹
    simp only [Polynomial.eval_zero, mul_zero] at h2
    have h3 : HasSum (fun e : ℤ => w ^ e * d e) 0 := by
      have e3 : (fun e : ℤ => w ^ e * d e) = fun i => (Q.eval (qs v s))⁻¹ * (Q.eval (qs v s) * (qe v n s i * d i)) := by
        funext e
        rw [inv_mul_cancel_left₀ hne]
        unfold qe
        rw [← hLd, ← hw', ← Complex.exp_int_mul]; congr 2; ring
      rw [e3]; exact h2
    have hinj : Function.Injective fun ν : ℕ => e₀ + (ν : ℤ) := fun a b hab => by simpa using hab
    have h4 := (hinj.hasSum_iff (f := fun e : ℤ => w ^ e * d e) (a := 0) (by
      intro e he
      have : e < e₀ := by
        by_contra hc
        push Not at hc
        exact he ⟨(e - e₀).toNat, by simp only []; rw [Int.toNat_of_nonneg (by linarith)]; ring⟩
      simp [h0 e this])).2 h3
    have h5 := h4.mul_left (w ^ e₀)⁻¹
    rw [mul_zero] at h5
    have e5 : (fun ν : ℕ => d (e₀ + ν) * w ^ ν) = fun i => (w ^ e₀)⁻¹ * ((fun e : ℤ => w ^ e * d e) ∘ fun ν : ℕ => e₀ + (ν : ℤ)) i := by
      funext ν
      simp only [Function.comp]
      rw [zpow_add₀ hw, zpow_natCast]
      have : w ^ e₀ ≠ 0 := zpow_ne_zero _ hw
      field_simp
    rw [e5]; exact h5
  have hz := RationalSeriesExtension.uniq (fun ν => d (e₀ + ν)) ρ hρ0 (fun x hx => by
    by_cases hx0 : x = 0
    · subst hx0
      exact summable_of_ne_finset_zero (s := {0}) fun b hb => by
        have : b ≠ 0 := by simpa using hb
        simp [this]
    · exact (key x hx0 hx).summable) (fun x hx0 hx => (key x hx0 hx).tsum_eq)
  intro e
  by_cases he : e < e₀
  · exact h0 e he
  · push Not at he
    have := hz (e - e₀).toNat
    rwa [Int.toNat_of_nonneg (by linarith), add_sub_cancel] at this

end GeneralLinearForms.Proofs₂.LocalLevelPolarisation
