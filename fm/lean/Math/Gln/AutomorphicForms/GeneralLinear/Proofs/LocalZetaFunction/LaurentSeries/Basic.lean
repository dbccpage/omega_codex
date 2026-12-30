import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GammaFactor.LaurentVanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalIntegrals.Shift
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.PoleOrders.EulerFactor

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaLaurentSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.LocalGammaRationality GeneralLinearForms.Proofs₂.LocalIntegralShift GeneralLinearForms.Proofs₂.PoleOrdersEulerFactor

variable {k : Type} [Field k] [NumberField k]

theorem dvd_mul_X_pow_of_rootMultiplicity_le (P Q D : ℂ[X]) (hQ : Q ≠ 0) (h : ∀ x : ℂ, x ≠ 0 → Q.rootMultiplicity x ≤ D.rootMultiplicity x + P.rootMultiplicity x) : Q ∣ D * P * Polynomial.X ^ Q.rootMultiplicity 0 := by
  by_cases h0 : D * P = 0
  · rw [h0, zero_mul]; exact dvd_zero _
  have hne : D * P * Polynomial.X ^ Q.rootMultiplicity 0 ≠ 0 := mul_ne_zero h0 (pow_ne_zero _ Polynomial.X_ne_zero)
  refine (IsAlgClosed.splits Q).dvd_of_roots_le_roots hQ ?_
  rw [Multiset.le_iff_count]
  intro x
  rw [Polynomial.count_roots, Polynomial.count_roots, Polynomial.rootMultiplicity_mul hne, Polynomial.rootMultiplicity_mul h0]
  by_cases hx : x = 0
  · subst hx
    have : (Polynomial.X ^ Q.rootMultiplicity 0 : ℂ[X]).rootMultiplicity 0 = Q.rootMultiplicity 0 := by
      have := Polynomial.rootMultiplicity_X_sub_C_pow (0 : ℂ) (Q.rootMultiplicity 0)
      simpa using this
    omega
  · have := h x hx; omega

theorem qsZ (v : Pl k) (hq : 0 < q v) (n : ℕ) (s : ℂ) (m : ℤ) : qs v s ^ m = qe v n 0 (-m) * qe v n s m := by
  rw [qsE v hq, ← Complex.exp_int_mul]
  unfold qe
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem main : LaurentSeriesPoleClearing := by
  intro k _ _ v n t P Q D e₀ hq1 ht0 ⟨hQ, σ, hS⟩ hcond
  have hq : 0 < q v := by linarith
  have hLq : 0 < Real.log (q v) := Real.log_pos hq1
  have hX0 : ∀ s : ℂ, qs v s ≠ 0 := fun s => by rw [qsE v hq]; exact Complex.exp_ne_zero _
  obtain ⟨S, hSd⟩ := dvd_mul_X_pow_of_rootMultiplicity_le P Q D hQ hcond
  set a : ℕ := Q.rootMultiplicity 0 with ha
  obtain ⟨δ, hδ, hsm⟩ := small Q hQ
  set u : ℤ → ℂ := fun e => ∑ i ∈ Finset.range (D.natDegree + 1), D.coeff i * qe v n 0 (-(i : ℤ)) * t (e - i) with hu
  set w : ℤ → ℂ := fun e => if 0 ≤ e + a then S.coeff (e + a).toNat * qe v n 0 (-e) else 0 with hw
  have hfin : ∀ s : ℂ, HasSum (fun e : ℤ => qe v n s e * w e) (S.eval (qs v s) * (qs v s ^ a)⁻¹) := by
    intro s
    let ι : ℕ ↪ ℤ := ⟨fun j => (j : ℤ) - a, fun x y h => by simpa using h⟩
    have h3 : HasSum (fun e : ℤ => qe v n s e * w e) (∑ e ∈ (Finset.range (S.natDegree + 1)).map ι, qe v n s e * w e) := by
      refine hasSum_sum_of_ne_finset_zero fun e he => ?_
      by_cases h : 0 ≤ e + a
      · have hc : S.coeff (e + a).toNat = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          by_contra hlt
          apply he
          rw [Finset.mem_map]
          refine ⟨(e + a).toNat, Finset.mem_range.2 (by omega), ?_⟩
          show (((e + a).toNat : ℕ) : ℤ) - a = e
          omega
        simp [hw, h, hc]
      · simp [hw, h]
    rw [Finset.sum_map] at h3
    convert h3 using 1
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    show _ = qe v n s ((j : ℤ) - a) * w ((j : ℤ) - a)
    have h1 : (0 : ℤ) ≤ (j : ℤ) - a + a := by omega
    have h2 : ((j : ℤ) - a + a).toNat = j := by omega
    simp only [hw, h1, if_true, h2]
    have h4 : qs v s ^ j * (qs v s ^ a)⁻¹ = qs v s ^ ((j : ℤ) - a) := by
      rw [zpow_sub₀ (hX0 s), zpow_natCast, zpow_natCast]; rfl
    rw [mul_assoc, h4, qsZ v hq n]; ring
  have hmain : ∀ s : ℂ, max σ (-(Real.log δ) / Real.log (q v)) < s.re → HasSum (fun e : ℤ => qe v n s e * (u e - w e)) 0 := by
    intro s hs
    have hn : ‖qs v s‖ < δ := by
      rw [qsE v hq, Complex.norm_exp]
      have : (-s * (Real.log (q v) : ℂ)).re = -s.re * Real.log (q v) := by simp
      rw [this, ← Real.exp_log hδ, Real.exp_lt_exp]
      have h2 := lt_of_le_of_lt (le_max_right _ _) hs
      rw [div_lt_iff₀ hLq] at h2; linarith
    have hQ0 : Q.eval (qs v s) ≠ 0 := hsm _ (hX0 s) hn
    have b1 := (hS s (lt_of_le_of_lt (le_max_left _ _) hs)).mul_left (Q.eval (qs v s))⁻¹
    have e3 : (fun e' : ℤ => (Q.eval (qs v s))⁻¹ * (Q.eval (qs v s) * (qe v n s e' * t e'))) = fun e' => qe v n s e' * t e' := by
      funext e'; field_simp
    rw [e3] at b1
    have h1 : ∀ i : ℕ, HasSum (fun e : ℤ => qe v n s e * (D.coeff i * qe v n 0 (-(i : ℤ)) * t (e - i))) (D.coeff i * qs v s ^ i * ((Q.eval (qs v s))⁻¹ * P.eval (qs v s))) := by
      intro i
      have a1 := ((Equiv.subRight (i : ℤ)).hasSum_iff.2 b1).mul_left (D.coeff i * qe v n 0 (-(i : ℤ)) * qe v n s i)
      rw [residueCardCpow_pow_eq v hq n s i]
      have f1 : (fun e : ℤ => qe v n s e * (D.coeff i * qe v n 0 (-(i : ℤ)) * t (e - i))) =
          fun e => D.coeff i * qe v n 0 (-(i : ℤ)) * qe v n s i * ((fun e => qe v n s e * t e) ∘ ⇑(Equiv.subRight (i : ℤ))) e := by
        funext e
        simp only [Function.comp, Equiv.subRight_apply]
        have : qe v n s e = qe v n s i * qe v n s (e - i) := by rw [← residueCardExp_add]; congr 1; ring
        rw [this]; ring
      have f2 : D.coeff i * (qe v n 0 (-(i : ℤ)) * qe v n s i) * ((Q.eval (qs v s))⁻¹ * P.eval (qs v s)) = D.coeff i * qe v n 0 (-(i : ℤ)) * qe v n s i * ((Q.eval (qs v s))⁻¹ * P.eval (qs v s)) := by ring
      rw [f1, f2]; exact a1
    have h2 := hasSum_sum (s := Finset.range (D.natDegree + 1)) fun i _ => h1 i
    have e4 : (fun e : ℤ => ∑ i ∈ Finset.range (D.natDegree + 1), qe v n s e * (D.coeff i * qe v n 0 (-(i : ℤ)) * t (e - i))) = fun e => qe v n s e * u e := by
      funext e; rw [hu, Finset.mul_sum]
    have e5 : ∑ i ∈ Finset.range (D.natDegree + 1), D.coeff i * qs v s ^ i * ((Q.eval (qs v s))⁻¹ * P.eval (qs v s)) = S.eval (qs v s) * (qs v s ^ a)⁻¹ := by
      rw [← Finset.sum_mul, ← Polynomial.eval_eq_sum_range]
      have := congrArg (Polynomial.eval (qs v s)) hSd
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at this
      have hXa : qs v s ^ a ≠ 0 := pow_ne_zero _ (hX0 s)
      field_simp
      linear_combination this
    rw [e4, e5] at h2
    have h6 := h2.sub (hfin s)
    rw [sub_self] at h6
    have e6 : (fun e : ℤ => qe v n s e * u e - qe v n s e * w e) = fun e => qe v n s e * (u e - w e) := by funext e; ring
    rwa [e6] at h6
  have hz : (fun e => u e - w e) = 0 := by
    refine laurent_coeff_eq_zero_of_hasSum_zero₂ v hq1 n _ (min e₀ (-(a : ℤ))) (fun e he => ?_) _ hmain
    have h1 : e < e₀ := lt_of_lt_of_le he (min_le_left _ _)
    have h2 : e < -(a : ℤ) := lt_of_lt_of_le he (min_le_right _ _)
    have hu0 : u e = 0 := by
      rw [hu]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ht0 (e - i) (by have : (0 : ℤ) ≤ i := Int.natCast_nonneg i; omega), mul_zero]
    have hw0 : w e = 0 := by simp only [hw]; rw [if_neg (by omega)]
    rw [hu0, hw0, sub_zero]
  refine ⟨S.natDegree, fun e he => ?_⟩
  have h1 := congrFun hz e
  have h2 : w e = 0 := by
    simp only [hw]
    split_ifs with h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    · rfl
  simp only [Pi.zero_apply, h2, sub_zero] at h1
  exact h1

end GeneralLinearForms.Proofs₂.LocalZetaLaurentSeries
