import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GammaFactor.LaurentVanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalIntegrals.Shift

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalGammaRationality
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore GeneralLinearForms.Proofs₂.LocalIntegralShift

theorem main : AdelicAnalysis.St_bas → NumberFieldPlaces.St_q1 → St_chr → St_ball → St_rat → ZetaIntegralSeriesExpansion → AdelicAnalysis.St_cmp → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → CoefficientSeriesRational := by
  intro _ hq1 hchr hball hrat hgs3 _ _ _ _ _ _ _ _ k _ _ _ _ v μ _ f c φ hG hCl
  obtain ⟨hcf, -, -⟩ := id hCl
  obtain ⟨g₀, hg₀⟩ : ∃ g, φ g ≠ 0 := by
    by_contra h; push Not at h; exact hcf.ne (funext h)
  obtain ⟨ρ, hρ⟩ := hchr k v
  obtain ⟨R, hR, hR0⟩ := ((hgs3 k v μ f c φ hG hCl).and (eventually_gt_atTop (0 : ℝ))).exists
  have hT : TruncatedTraceCharacter₂ v f.n R ∈ TsF (v.adicCompletion k) f.n := by
    rw [ballChar_eq_indicatorChar]; exact (hball k v f.n _ ρ 1 R hρ (by simp) hR0).1
  obtain ⟨l, N, a, e, σ, hl, hray, -, hZ⟩ := hrat k v μ f φ hCl _ hT
  have hq2 : 2 ≤ q v := (hq1 k).1 v
  have hq : 0 < q v := by linarith
  have hLq : 0 < Real.log (q v) := Real.log_pos (by linarith)
  have hX0 : ∀ s : ℂ, qs v s ≠ 0 := fun s => by rw [qsE v hq]; exact Complex.exp_ne_zero _
  set K : ℕ := ∑ r, (a r).natAbs with hK
  have hKa : ∀ r, 0 ≤ a r + K := by
    intro r
    have : (a r).natAbs ≤ K := Finset.single_le_sum (f := fun r => (a r).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    omega
  set P : ℂ[X] := ∑ r, Polynomial.C (e r g₀ / φ g₀) * Polynomial.X ^ (a r + K).toNat with hP
  have hPe : ∀ s : ℂ, P.eval (qs v s) = qs v s ^ K * (∑ r, qs v s ^ a r * e r g₀) / φ g₀ := by
    intro s
    rw [hP, Polynomial.eval_finset_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have : qs v s ^ (a r + K).toNat = qs v s ^ K * qs v s ^ a r := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (hKa r), zpow_add₀ (hX0 s), zpow_natCast]; ring
    rw [this]; ring
  have hS : ∀ s : ℂ, max σ (((f.n : ℝ) + 1) / 2) < s.re → HasSum (fun e' => (Polynomial.X ^ K * l).eval (qs v s) * (qe v f.n s e' * c e')) (P.eval (qs v s)) := by
    intro s hs
    have a1 := ((hR s g₀ (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hs))).mul_left ((Polynomial.X ^ K * l).eval (qs v s))).mul_right (φ g₀)⁻¹
    have e1 : (fun e' : ℤ => (Polynomial.X ^ K * l).eval (qs v s) * (qe v f.n s e' * c e' * φ g₀) * (φ g₀)⁻¹) = fun e' => (Polynomial.X ^ K * l).eval (qs v s) * (qe v f.n s e' * c e') := by
      funext e'; field_simp
    rw [e1] at a1
    have e2 : (Polynomial.X ^ K * l).eval (qs v s) * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (TruncatedTraceCharacter₂ v f.n R) φ s g₀ * (φ g₀)⁻¹ = P.eval (qs v s) := by
      rw [hPe, ← hZ s (lt_of_le_of_lt (le_max_left _ _) hs) g₀, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]; field_simp
    rwa [e2] at a1
  refine ⟨P, Polynomial.X ^ K * l, max σ (((f.n : ℝ) + 1) / 2), mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hl, ?_, ?_, hS⟩
  · intro hP0
    obtain ⟨e₀, he₀⟩ := hG.1
    obtain ⟨δ, hδ, hsm⟩ := small l hl
    refine laurent_coeff_eq_zero_of_hasSum_zero₂ v (by linarith) f.n c e₀ he₀ (max (max σ (((f.n : ℝ) + 1) / 2)) (-(Real.log δ) / Real.log (q v))) fun s hs => ?_
    have b1 := hS s (lt_of_le_of_lt (le_max_left _ _) hs)
    have hn : ‖qs v s‖ < δ := by
      rw [qsE v hq, Complex.norm_exp]
      have : (-s * (Real.log (q v) : ℂ)).re = -s.re * Real.log (q v) := by simp
      rw [this, ← Real.exp_log hδ, Real.exp_lt_exp]
      have h2 := lt_of_le_of_lt (le_max_right _ _) hs
      rw [div_lt_iff₀ hLq] at h2; linarith
    have hQ0 : (Polynomial.X ^ K * l).eval (qs v s) ≠ 0 := by
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      exact mul_ne_zero (pow_ne_zero _ (hX0 s)) (hsm _ (hX0 s) hn)
    rw [hP0, Polynomial.eval_zero] at b1
    have b2 := b1.mul_left ((Polynomial.X ^ K * l).eval (qs v s))⁻¹
    have e3 : (fun e' : ℤ => ((Polynomial.X ^ K * l).eval (qs v s))⁻¹ * ((Polynomial.X ^ K * l).eval (qs v s) * (qe v f.n s e' * c e'))) = fun e' => qe v f.n s e' * c e' := by
      funext e'; field_simp
    rw [e3, mul_zero] at b2
    exact b2
  · intro α hα hn
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hα)) (hray α hα hn)

end GeneralLinearForms.Proofs₂.LocalGammaRationality
