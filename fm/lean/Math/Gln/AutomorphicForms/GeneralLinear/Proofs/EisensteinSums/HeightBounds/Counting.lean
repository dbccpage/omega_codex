import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.HeightBounds.ScaledUnipotentCompact

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeightCounting
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] {n i : ℕ}

def ph (z : ℕ × GL (Fin n) k) : Blk n i → k := fun p => (z.1 : k)⁻¹ * z.2.val p.1.1 p.1.2

theorem ex_N (hb : AdeleComponentProperties k) (h2 : ∀ v : Pl k, 2 ≤ q v) (ξ : Blk n i → k) (m : ℕ) (h : hh (rat (uni ξ) : G k n) ≤ m) :
    ∃ N : ℕ, N ≠ 0 ∧ N ≤ m ∧ (∀ p, IsIntegralAdele₂ ((N : Ad k) * algebraMap k (Ad k) (ξ p))) ∧
      ∀ p, ‖pinf (algebraMap k (Ad k) (ξ p))‖ ≤ m := by
  set g : G k n := rat (uni ξ) with hg
  have hP := GeneralLinearForms.GodementJacquet.HeightBoundsDeterminant.P_ge g
  have hA := GeneralLinearForms.GodementJacquet.HeightBoundsDeterminant.A_ge g
  have hh' : (1 + nm (glInfiniteComponent g)) * ∏ᶠ v, localMatrixSize v (gv v g) ≤ m := h
  have b1 : 1 + nm (glInfiniteComponent g) ≤ m := le_trans (le_mul_of_one_le_right (by linarith) hP) hh'
  have b2 : ∏ᶠ v, localMatrixSize v (gv v g) ≤ m := le_trans (le_mul_of_one_le_left (by linarith) hA) hh'
  have ent : ∀ p : Blk n i, g.val p.1.1 p.1.2 = algebraMap k (Ad k) (ξ p) := fun p => by
    rw [hg, rat_uni, uni_ent]
  obtain ⟨N, hN0, hN, hI⟩ := den hb h2 (fun v => localMatrixSize v (gv v g)) (fun v => GeneralLinearForms.GodementJacquet.HeightBoundsDeterminant.localMatrixSize_ge_one v _)
    (GeneralLinearForms.GodementJacquet.HeightBoundsDeterminant.hasFiniteMulSupport_localMatrixSize hb g)
  refine ⟨N, hN0, by exact_mod_cast hN.trans b2, fun p => hI _ fun v => ?_, fun p => ?_⟩
  · rw [← ent p]; exact GeneralLinearForms.GodementJacquet.HeightBoundsDeterminant.norm_entry_le_localMatrixSize₃ v (gv v g) p.1.1 p.1.2
  · rw [← ent p]; exact (GeneralLinearForms.GodementJacquet.HeightBoundsDeterminant.val_le g _ _).trans b1

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → ConverseTheoremPreliminaries.St_cnt → GodementJacquet.St_ht → RationalHeightSumConverges := by
  intro hq hbas hbox _ hln _ hcnt hht k _ _ n i
  have hb := hbas k
  have L := hln k
  obtain ⟨C, r, hC⟩ := hcnt k n (UnitBoxUnipotentSet k n i) (isCompact_unitBoxUnipotentSet hbox)
  set A : ℕ := ⌈2 * Module.finrank ℚ k * |r|⌉₊ with hA
  refine ⟨A + 1 + 2, cnt_sum (fun ξ : Blk n i → k => hh (rat (uni ξ) : G k n)) (max C 0) (A + 1)
    (fun ξ => ((hht k n).one _).1) fun m hm => ?_⟩
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hl : 0 ≤ Real.log m := Real.log_nonneg hmr
  have hB : 0 ≤ 2 * (Module.finrank ℚ k : ℝ) * Real.log m := by positivity
  obtain ⟨s, hs, hs'⟩ := hC (xx i (2 * Module.finrank ℚ k * Real.log m)) _ hB (scalingExponent_sub_le _ hB)
  refine ⟨((Finset.Icc 1 m) ×ˢ s).image ph, ?_, fun ξ hξ => ?_⟩
  · have c1 : ((((Finset.Icc 1 m) ×ˢ s).image (ph (i := i))).card : ℝ) ≤ m * s.card := by
      have := Finset.card_image_le (s := (Finset.Icc 1 m) ×ˢ s) (f := ph (i := i))
      rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] at this
      exact_mod_cast this
    have c2 : Real.exp (r * (2 * Module.finrank ℚ k * Real.log m)) ≤ (m : ℝ) ^ A := by
      rw [← Real.exp_log hm0, ← Real.exp_nat_mul, Real.log_exp]
      refine Real.exp_le_exp.2 ?_
      have : 2 * Module.finrank ℚ k * |r| ≤ A := Nat.le_ceil _
      calc r * (2 * Module.finrank ℚ k * Real.log m) ≤ |r| * (2 * Module.finrank ℚ k * Real.log m) :=
            mul_le_mul_of_nonneg_right (le_abs_self r) hB
        _ = (2 * Module.finrank ℚ k * |r|) * Real.log m := by ring
        _ ≤ A * Real.log m := mul_le_mul_of_nonneg_right this hl
    have c3 : (s.card : ℝ) ≤ max C 0 * (m : ℝ) ^ A :=
      hs.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left c2 (le_max_right _ _)))
    calc _ ≤ (m : ℝ) * s.card := c1
      _ ≤ m * (max C 0 * (m : ℝ) ^ A) := mul_le_mul_of_nonneg_left c3 hm0.le
      _ = max C 0 * (m : ℝ) ^ (A + 1) := by ring
  · obtain ⟨N, hN0, hN, hI, hE⟩ := ex_N hb (hq k).1 ξ m hξ
    refine Finset.mem_image.2 ⟨(N, uni fun p => (N : k) * ξ p), Finset.mem_product.2
      ⟨Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hN0, hN⟩, hs' _ (conj_mem L ξ m N hm hN hI hE)⟩, ?_⟩
    funext p
    have : (N : k) ≠ 0 := Nat.cast_ne_zero.2 hN0
    show (N : k)⁻¹ * (uni fun p => (N : k) * ξ p : GL (Fin n) k).val p.1.1 p.1.2 = ξ p
    rw [uni_ent, inv_mul_cancel_left₀ this]

end GeneralLinearForms.Proofs₂.HeightCounting
