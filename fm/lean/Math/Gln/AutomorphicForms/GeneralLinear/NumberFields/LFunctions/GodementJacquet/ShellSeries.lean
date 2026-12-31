import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.Steps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.GodementJacquet GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Main.Top
open GeneralLinearForms.EpsilonFactors₂ (eul')
open GeneralLinearForms.EpsilonFactors₂.Loc (q1 q0 residueCpow_eq_exp residueCpow_ne_zero residueCpow_conj eul'_eq eq_of_eq_on_residueCpow)
open GeneralLinearForms.Proofs₂.PoleOrdersEulerFactor (eul_eval residueCardExp_add residueCardCpow_pow_eq)
open GeneralLinearForms.Proofs₂.PoleOrderIdentity (eulerPolynomial_cons₂ eulerPolynomial_ne_zero₃ natDegree_eulerPolynomial_le)

namespace Series
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {n : ℕ} (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure]
  {Φ : Mx n (v.adicCompletion K) → ℂ} {c : GLv v n → ℂ}

theorem int (hΦ : Φ ∈ TsF (v.adicCompletion K) n) (hc : BoundedLevel c) {s : ℂ} (hs : ((n : ℝ) + 1) / 2 ≤ s.re) : Integrable (integrand Φ c s) (muM μ n n) := by
  obtain ⟨⟨t, ht, hL⟩, C, hC⟩ := hc
  have : ProperSpace (v.adicCompletion K) := (s_GodementJacquet_St_lcF K v).1
  have := EpsilonFactors₂.Loc.haar (n := n) μ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  have hE := Proofs₂.LocalIntegralSeriesExpansion.measurable_extendByZero_of_level adelic_analysis_basis_statement adelicAnalysis_aux_three_holds v n t c ht hL
  have hw : 0 ≤ (s - (n + 1) / 2).re := by
    have : (s - (n + 1) / 2).re = s.re - ((n : ℝ) + 1) / 2 := by simp
    rw [this]; linarith
  have hd : Continuous fun x : Mx n (v.adicCompletion K) => ‖(of x).det‖ := (Continuous.matrix_det continuous_id).norm
  have hm : Measurable (integrand Φ c s) :=
    (hE.mul hΦ.1.continuous.measurable).mul (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp (Real.measurable_log.comp hd.measurable))))
  have hi : Integrable (fun x => ‖Φ x‖ * (C * ‖(of x).det‖ ^ (s - (n + 1) / 2).re)) (muM μ n n) :=
    (hΦ.1.continuous.norm.mul (continuous_const.mul (hd.rpow_const fun _ => .inr hw))).integrable_of_hasCompactSupport hΦ.2.norm.mul_right
  refine hi.mono' hm.aestronglyMeasurable (.of_forall fun x => ?_)
  by_cases hu : IsUnit (of x)
  · have hd0 : 0 < ‖(of x).det‖ := norm_pos_iff.2 (isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 hu))
    rw [integrand, norm_mul, norm_mul, Complex.norm_exp, re_mul_ofReal, Real.rpow_def_of_pos hd0, mul_comm (Real.log _), ex0, dite_eq_left hu, mul_comm _ ‖Φ x‖, mul_assoc]
    gcongr
    exact hC _
  · rw [integrand, ex0, dite_eq_right hu, zero_mul, zero_mul, norm_zero]; positivity

theorem ser (hΦ : Φ ∈ TsF (v.adicCompletion K) n) (hc : BoundedLevel c) : (∃ e₀ : ℤ, ∀ e < e₀, shell μ Φ c e = 0) ∧
    ∀ s : ℂ, ((n : ℝ) + 1) / 2 ≤ s.re → HasSum (fun e => qe v n s e * shell μ Φ c e) (∫ x, integrand Φ c s x ∂muM μ n n) := by
  obtain ⟨⟨t, ht, hL⟩, C, hC⟩ := hc
  obtain ⟨⟨e₀, h₀⟩, h⟩ := s_LocalZetaFunction_St_ser K v n μ _ (MonoidHom.id _) c t C ht hL hC Φ hΦ
  refine ⟨⟨e₀, fun e he => by simp [shell, h₀ e he, LocalMatrixIntegral]⟩, fun s hs => ?_⟩
  have := h s 1 hs
  simp only [LocalGodementJacquetZeta, one_mul, MonoidHom.id_apply] at this
  exact this

theorem shellWeight_eq_mul_residueCpow_zpow (s : ℂ) (e : ℤ) : qe v n s e = qe v n 0 e * qs v s ^ e := by
  rw [qe, qe, residueCpow_eq_exp, ← exp_int_mul, ← exp_add]; congr 1; ring

theorem times {T : ℤ → ℂ} {s Z : ℂ} (β : Multiset ℂ) (h : HasSum (fun e => qe v n s e * T e) Z) :
    HasSum (fun e => qe v n s e * ∑ i ∈ Finset.range (β.card + 1), (eulerPolynomial₃ β).coeff i * qe v n 0 (-(i : ℤ)) * T (e - i)) (eulerFactorPolynomial β (qs v s) * Z) := by
  rw [eul_eval, eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_eulerPolynomial_le β)), Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine hasSum_sum fun i _ => ?_
  convert ((Equiv.subRight (i : ℤ)).hasSum_iff.2 h).mul_left ((eulerPolynomial₃ β).coeff i * qs v s ^ i) using 2 with e
  have : qe v n s e = qe v n s i * qe v n s (e - i) := by rw [← residueCardExp_add]; congr 1; ring
  rw [Function.comp, Equiv.subRight_apply, this, residueCardCpow_pow_eq v (one_pos.trans (q1 v)) n s i]; ring

end Series
open Series

theorem s_series (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] (h1 : St_laurent K) : St_series K := fun v μ _ n Φ hΦ c hc => by
  obtain ⟨⟨e₀, h₀⟩, hS⟩ := ser μ hΦ hc
  have L := h1 v
  have pm : ∀ P : ℂ[X], (fun s => P.eval (qs v s)) ∈ laurent v := fun P => (L.mem _).2 ⟨0, P, by simp⟩
  refine ⟨fun β h => ?_, fun β F N P hF h => ⟨mul_ne_zero (pow_ne_zero _ X_ne_zero) (eulerPolynomial_ne_zero₃ β), ((n : ℝ) + 1) / 2, fun s hs => ?_⟩, fun β F P Q hF ⟨_, σ, h⟩ => ?_⟩
  · obtain ⟨e₁, h₁⟩ := eventually_atTop.1 h
    set A : ℤ → ℂ := fun e => ∑ i ∈ Finset.range (β.card + 1), (eulerPolynomial₃ β).coeff i * qe v n 0 (-(i : ℤ)) * shell μ Φ c (e - i) with hA
    refine ⟨∑ e ∈ Finset.Icc e₀ e₁, (qe v n 0 e * A e) • fun s => qs v s ^ e, sum_mem fun e _ => (laurent v).smul_mem _ (Submodule.subset_span ⟨e, rfl⟩),
      fun s hs => ⟨int μ hΦ hc hs, ?_⟩⟩
    rw [(times β (hS s hs)).unique (hasSum_sum_of_ne_finset_zero (s := Finset.Icc e₀ e₁) fun e he => ?_), Finset.sum_apply]
    · exact Finset.sum_congr rfl fun e _ => by rw [Pi.smul_apply, smul_eq_mul, shellWeight_eq_mul_residueCpow_zpow s, mul_right_comm]
    · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at he
      refine mul_eq_zero_of_right _ (he.elim (fun he => Finset.sum_eq_zero fun i _ => ?_) fun he => h₁ e he.le)
      rw [h₀ _ (by omega), mul_zero]
  · rw [← h, (hF.2 s hs.le).2, eval_mul, eval_pow, eval_X, ← eul_eval, ← mul_assoc]
    exact (hS s hs.le).mul_left _
  · refine congrFun (L.same (max σ (((n : ℝ) + 1) / 2)) _ (L.mul _ (pm Q) _ hF.1) _ (L.mul _ (pm P) _ (L.euler β).1) fun s hs => ?_)
    obtain ⟨a, b⟩ := max_lt_iff.1 hs
    rw [Pi.mul_apply, (hF.2 s b.le).2, (h s a).unique ((hS s b.le).mul_left _)]; ring

end GeneralLinearForms.GodementJacquetLocalFactors
