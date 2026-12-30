import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FiniteSeries.GeneralTerm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinFiniteSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

theorem main : NumberFieldPlaces.St_q1 → SymmetricFunctions.LocalIwasawaDecomposition₃ → AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_psi → AdelicAnalysis.St_sa → ReductionTheory.St_mat → GodementJacquet.St_ht → EisensteinSums.St_min → BigCellFactorsUnique → BigCellSectionWellDefined → BigCellSectionBound → RationalHeightSumConverges → St_cc := by
  intro hq _ hb _ hc hl hps hsa _ hht hmin hU hF hSB hcnt k _ _ _ _ i l c S M b W W' r E mW mW' w1 w1'
  obtain ⟨-, C, B, hB⟩ := hSB k i l S M b W W' r E.toSecD mW mW'
  obtain ⟨C', hC', hrep⟩ := rep (i := i) (l := l) hb hsa S M E.md
  obtain ⟨s, hs⟩ := hcnt k (i + l) l
  choose x hx1 hx2 using hrep
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = hh (wb i l : G k (i + l)) * (1 + 2 * (‖(1 : Matrix (Fin (i + l)) (Fin (i + l)) (EE k))‖ + (i + l : ℕ) * 0)) := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = 1 + 2 * (‖(1 : Matrix (Fin (i + l)) (Fin (i + l)) (EE k))‖ + (i + l : ℕ) * C') := ⟨_, rfl⟩
  have c0p : 0 ≤ c0 := by
    rw [hc0]; exact mul_nonneg (le_trans zero_le_one ((hht k _).one _).1) (by positivity)
  have c1p : 0 ≤ c1 := by rw [hc1]; positivity
  have hh1 : ∀ ξ : Blk (i + l) l → k, 1 ≤ hh (rat (uni ξ) : G k (i + l)) := fun ξ => ((hht k _).one _).1
  have g0 : ∀ ξ : Blk (i + l) l → k, 0 ≤ (hh (rat (uni ξ) : G k (i + l)) ^ s)⁻¹ := fun ξ => inv_nonneg.2 (pow_nonneg (le_trans zero_le_one (hh1 ξ)) s)
  have wp : 0 < ‖W 1 * W' 1‖ := norm_pos_iff.2 (mul_ne_zero w1 w1')
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = |C| * c0 ^ B * c1 ^ s / ‖W 1 * W' 1‖ := ⟨_, rfl⟩
  have Ap : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * (A * ∑' ξ : Blk (i + l) l → k, (hh (rat (uni ξ) : G k (i + l)) ^ s)⁻¹) ≤ 2 ^ m := by
    obtain ⟨m, hm⟩ := exists_nat_ge (2 * (A * ∑' ξ : Blk (i + l) l → k, (hh (rat (uni ξ) : G k (i + l)) ^ s)⁻¹))
    exact ⟨m, hm.trans (by exact_mod_cast (Nat.lt_two_pow_self).le)⟩
  refine ⟨B + s + m, fun z hz => ?_⟩
  have hmk : ∀ y : (Blk (i + l) l → k) ⧸ mV i l S M, (QuotientAddGroup.mk (y.out + x y.out) : (Blk (i + l) l → k) ⧸ mV i l S M) = y := by
    intro y
    have hz0 : (QuotientAddGroup.mk (x y.out) : (Blk (i + l) l → k) ⧸ mV i l S M) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (show x y.out ∈ {ξ : Blk (i + l) l → k | (fun p => algebraMap k (Ad k) (ξ p)) ∈ AdelicBlockBox S M} from hx1 _))
    rw [QuotientAddGroup.mk_add, hz0, add_zero]
    exact QuotientAddGroup.out_eq' y
  have hinj : Function.Injective fun y : (Blk (i + l) l → k) ⧸ mV i l S M => y.out + x y.out := by
    intro y y' h
    rw [← hmk y, ← hmk y']
    exact congrArg _ h
  have h0 : UnfoldedWhittakerIntegrand c S M b W W' z 1 (fin (0 : (Blk (i + l) l → k) ⧸ mV i l S M).out) / (W 1 * W' 1) = 1 := by
    rw [zero_term hb hc hl hF c S M b W W' z E _ (mem_mV hb S M _ ((QuotientAddGroup.eq_zero_iff _).1 (QuotientAddGroup.out_eq' 0)))]
    exact div_self (mul_ne_zero w1 w1')
  have hT : ∀ y : (Blk (i + l) l → k) ⧸ mV i l S M, y ≠ 0 → ‖UnfoldedWhittakerIntegrand c S M b W W' z 1 (fin y.out) / (W 1 * W' 1)‖ ≤ A * (2 ^ m)⁻¹ * (hh (rat (uni (y.out + x y.out)) : G k (i + l)) ^ s)⁻¹ := by
    intro y hy
    have hξ : (fun p => algebraMap k (Ad k) (y.out p)) ∉ AdelicBlockBox S M := by
      intro hV; apply hy
      rw [← QuotientAddGroup.out_eq' y]
      exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (show y.out ∈ {ξ : Blk (i + l) l → k | (fun p => algebraMap k (Ad k) (ξ p)) ∈ AdelicBlockBox S M} from hV))
    rcases term hq hb hc hl hps hht hmin hU hF c S M b W W' E C B hB C' hC' z y.out hξ with h | ⟨t, t2, tb, th⟩
    · rw [h, zero_div, norm_zero]
      exact mul_nonneg (mul_nonneg Ap (by positivity)) (g0 _)
    · rw [← hc0] at tb
      have th' := th (x y.out) (hx1 _) (hx2 _)
      rw [← hc1] at th'
      have t0 : 0 ≤ t := by
        by_contra hn
        have := Real.exp_lt_one_iff.2 (not_le.1 hn)
        linarith
      have e1 : Real.exp (-z.re * t) ≤ (Real.exp t ^ (B + s + m))⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_right hz t0
        linarith
      have e2 := mul_pow_mul_inv_pow_le_of_two_le c0 c1 (Real.exp t) _ B s m c0p c1p t2 (hh1 (y.out + x y.out)) th'
      rw [norm_div, hA]
      calc ‖UnfoldedWhittakerIntegrand c S M b W W' z 1 (fin y.out)‖ / ‖W 1 * W' 1‖ ≤ (|C| * ((c0 * Real.exp t) ^ B * (Real.exp t ^ (B + s + m))⁻¹)) / ‖W 1 * W' 1‖ := by
            refine div_le_div_of_nonneg_right (tb.trans ?_) wp.le
            rw [mul_assoc]
            gcongr
        _ ≤ (|C| * (c0 ^ B * c1 ^ s * (2 ^ m)⁻¹ * (hh (rat (uni (y.out + x y.out)) : G k (i + l)) ^ s)⁻¹)) / ‖W 1 * W' 1‖ := by gcongr
        _ = _ := by ring
  have := summable_and_norm_tsum_sub_one_le (fun y : (Blk (i + l) l → k) ⧸ mV i l S M => UnfoldedWhittakerIntegrand c S M b W W' z 1 (fin y.out) / (W 1 * W' 1)) 0 h0 _ hinj _ hs g0 (A * (2 ^ m)⁻¹) (mul_nonneg Ap (by positivity)) hT
  refine ⟨this.1, ?_⟩
  unfold cF
  refine this.2.trans ?_
  have p2 : (0 : ℝ) < 2 ^ m := by positivity
  rw [mul_assoc, mul_comm ((2 : ℝ) ^ m)⁻¹, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ p2]
  linarith

end GeneralLinearForms.Proofs₂.EisensteinFiniteSeries
