import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FiniteSeries.BottomRows

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinFiniteSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

variable {k : Type} [Field k] [NumberField k] {i l n j : ℕ}

theorem lnF (hb : St_bas) (hl : AllIdeleLogNormProperties) (a : (Ad k)ˣ) (h0 : pinf a.val = 1) (h1 : ∀ v, 1 ≤ ‖pv v a.val‖) :
    0 ≤ ln a ∧ (∀ v, ‖pv v a.val‖ ≤ Real.exp (ln a)) ∧ ∀ f : Pl k → ℝ, (∀ v, 1 ≤ f v) → (∀ v, f v ≤ ‖pv v a.val‖) → ∏ᶠ v, f v ≤ Real.exp (ln a) := by
  have hfin : {v : Pl k | ‖pv v a.val‖ ≠ 1}.Finite := by
    refine ((hb k).ae a.val).subset fun v hv h => hv (le_antisymm h (h1 v))
  have hT : ∀ v ∉ hfin.toFinset, ‖pv v a.val‖ = 1 := fun v hv => by
    by_contra h; exact hv (hfin.mem_toFinset.2 h)
  have e := (hl k).fin a hfin.toFinset h0 hT
  have hlog : ∀ v, 0 ≤ Real.log ‖pv v a.val‖ := fun v => Real.log_nonneg (h1 v)
  have hpos : ∀ v, 0 < ‖pv v a.val‖ := fun v => lt_of_lt_of_le one_pos (h1 v)
  have h00 : 0 ≤ ln a := by rw [e]; exact Finset.sum_nonneg fun v _ => hlog v
  refine ⟨h00, fun v => ?_, fun f f1 f2 => ?_⟩
  · by_cases hv : v ∈ hfin.toFinset
    · rw [← Real.exp_log (hpos v), e]
      exact Real.exp_le_exp.2 (Finset.single_le_sum (f := fun v => Real.log ‖pv v a.val‖) (fun w _ => hlog w) hv)
    · rw [hT v hv]; exact Real.one_le_exp h00
  · rw [finprod_eq_prod_of_mulSupport_subset f (s := hfin.toFinset), e, Real.exp_sum]
    · refine Finset.prod_le_prod₀ (fun v _ => le_trans zero_le_one (f1 v)) fun v _ => ?_
      rw [Real.exp_log (hpos v)]; exact f2 v
    · intro v hv
      by_contra h
      exact hv (le_antisymm ((f2 v).trans (hT v h).le) (f1 v))

theorem szv_uni_le_of_norm_le (v : Pl k) (x : Blk n j → v.adicCompletion k) (c : ℝ) (hc : 1 ≤ c) (h : ∀ p, ‖x p‖ ≤ c) : localMatrixSize v (uni x : GL (Fin n) _) ≤ c := by
  have c0 : 0 ≤ c := le_trans zero_le_one hc
  refine max_le hc (max_le ?_ ?_) <;> rw [pi_norm_le_iff_of_nonneg c0] <;> intro p
  · show ‖(1 + blk x : Matrix _ _ (v.adicCompletion k)) p.1 p.2‖ ≤ c
    simp only [Matrix.add_apply, Matrix.one_apply, blk, of_apply]
    split_ifs with h1 h2 h2
    · rw [h1] at h2; omega
    · simpa using hc
    · simpa using h _
    · simpa using c0
  · show ‖(1 - blk x : Matrix _ _ (v.adicCompletion k)) p.1 p.2‖ ≤ c
    simp only [Matrix.sub_apply, Matrix.one_apply, blk, of_apply]
    split_ifs with h1 h2 h2
    · rw [h1] at h2; omega
    · simpa using hc
    · simpa using h _
    · simpa using c0

theorem val2 (hq : NumberFieldPlaces.St_q1) (hb : St_bas) (v : Pl k) (x : v.adicCompletion k) (h : 1 < ‖x‖) : 2 ≤ ‖x‖ := by
  have hx : x ≠ 0 := by rintro rfl; simp at h; linarith
  have hv : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have e : Valued.v x = WithZero.exp (-(-(WithZero.log (Valued.v x)))) := by rw [neg_neg, WithZero.exp_log hv]
  have e2 := ((((hb k).nrm v x).2.1) _).1 e
  have q2 := (hq k).1 v
  rw [e2] at h ⊢
  set m : ℤ := -(-(WithZero.log (Valued.v x)))
  have hm : 1 ≤ m := by
    by_contra hm
    have : q v ^ m ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by omega)
    linarith
  calc (2 : ℝ) ≤ q v ^ (1 : ℤ) := by simpa using q2
    _ ≤ q v ^ m := zpow_le_zpow_right₀ (by linarith) hm

theorem summable_and_norm_tsum_sub_one_le {Y X : Type} (T : Y → ℂ) (y0 : Y) (h0 : T y0 = 1) (η : Y → X) (hη : Function.Injective η) (g : X → ℝ) (hg : Summable g) (g0 : ∀ x, 0 ≤ g x)
    (c : ℝ) (hc : 0 ≤ c) (hT : ∀ y, y ≠ y0 → ‖T y‖ ≤ c * g (η y)) : Summable T ∧ ‖∑' y, T y - 1‖ ≤ c * ∑' x, g x := by
  have hs : Summable fun y => c * g (η y) := (hg.comp_injective hη).mul_left c
  have hb : ∀ y, ‖(if y = y0 then 0 else T y)‖ ≤ (if y = y0 then 0 else c * g (η y)) := by
    intro y; split_ifs with h
    · simp
    · exact hT y h
  have hs1 : Summable fun y => (if y = y0 then 0 else c * g (η y)) := by
    refine (summable_congr_cofinite ?_).2 hs
    filter_upwards [(Set.finite_singleton y0).compl_mem_cofinite] with y hy
    rw [if_neg (by simpa using hy)]
  have hs2 : Summable fun y => (if y = y0 then 0 else T y) := Summable.of_norm_bounded hs1 hb
  have hsT : Summable T := by
    refine (summable_congr_cofinite ?_).2 hs2
    filter_upwards [(Set.finite_singleton y0).compl_mem_cofinite] with y hy
    rw [if_neg (by simpa using hy)]
  refine ⟨hsT, ?_⟩
  rw [hsT.tsum_eq_add_tsum_ite y0, h0, add_sub_cancel_left]
  refine (tsum_of_norm_bounded hs1.hasSum hb).trans ?_
  rw [← tsum_mul_left]
  refine le_trans ?_ (tsum_comp_le_tsum_of_inj (hg.mul_left c) (fun x => mul_nonneg hc (g0 x)) hη)
  refine Summable.tsum_le_tsum (fun y => ?_) hs1 hs
  split_ifs
  · exact mul_nonneg hc (g0 _)
  · exact le_rfl

end GeneralLinearForms.Proofs₂.EisensteinFiniteSeries
