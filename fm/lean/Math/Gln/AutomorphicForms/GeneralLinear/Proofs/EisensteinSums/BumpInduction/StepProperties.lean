import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BumpInduction.StepFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff Matrix.Norms.Operator FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.BumpFunctionInduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] {l : ℕ}

theorem bump_near (β : ContDiffBump (lastRow₄ 1 : Fin (l + 1) → EE k)) {x} (hx : x ∈ tsupport β) : ‖x - lastRow₄ 1‖ ≤ β.rOut :=
  mem_closedBall_iff_norm.1 (β.tsupport_eq.le hx)

theorem bump_unit {ε : ℝ} (β : ContDiffBump (lastRow₄ 1 : Fin (l + 1) → EE k)) (hd : Rad (k := k) l ε β.rOut) {x} (hx : x ∈ tsupport β) :
    IsUnit (sg x) := (hd 1 x (by simpa using β.rOut_pos.le) (bump_near β hx)).2

theorem lastEntry_zero : lastEntry (0 : Fin l → EE k) = 0 := by simp [lastEntry]

theorem good_step {χ : EE k → ℂ} (hχ : Chi χ) {ε : ℝ} (β : ContDiffBump (lastRow₄ 1 : Fin (l + 1) → EE k)) (hd : Rad (k := k) l ε β.rOut)
    {a : GL (Fin l) (EE k) → ℂ} (ha : Good χ l β.rOut a) : Good χ (l + 1) ε (stp χ β a) := by
  obtain ⟨a1, a2, a3, a4⟩ := ha
  have M := mt (EE k) (l + 1)
  have sp : ∀ x, β x ≠ 0 → x ∈ tsupport β := fun x h => subset_tsupport _ h
  refine ⟨continuous_stepFunction hχ.cont β.continuous (fun x hx => bump_unit β hd hx) a1, ?_, fun u g hu => ?_, fun g hg => ?_⟩
  · have := stepFunction_col_mul_up_mul_Sx χ β a 0 1 (x := lastRow₄ 1) (by rw [sg_lrow_one]; exact isUnit_one)
    rw [GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.col_zero, map_one, Sx_lrow_one, lastEntry_zero, hχ.zero, a2,
      β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)] at this
    simpa using this
  · have lr : lastRow₄ (u * g) = lastRow₄ g := lastRow_mirabolic_mul (mirabolic_of_unipotent l hu) g
    by_cases hb : β (lastRow₄ g) = 0
    · simp [stp, lr, hb]
    have hx := bump_unit β hd (sp _ hb)
    obtain ⟨-, y, h, eg⟩ := nf g hx
    generalize lastRow₄ g = x at eg hx
    subst eg
    obtain ⟨y0, u0, rfl, v0, s0, t0⟩ := uni_nf u hu
    rw [← mul_assoc, column_blockEmbed_mul, stepFunction_col_mul_up_mul_Sx _ _ _ _ _ hx, stepFunction_col_mul_up_mul_Sx _ _ _ _ _ hx, lst_add_eq_add, t0, hχ.add, a3 _ _ v0, s0, hχ.add]
    ring
  · have hb : β (lastRow₄ g) ≠ 0 := fun h => hg (by simp [stp, h])
    have hs := sp _ hb
    have hx := bump_unit β hd hs
    obtain ⟨-, y, h, eg⟩ := nf g hx
    generalize lastRow₄ g = x at eg hx hs
    subst eg
    rw [stepFunction_col_mul_up_mul_Sx _ _ _ _ _ hx] at hg
    obtain ⟨u0, t, r, b1, b2, rfl, b3, b4⟩ := a4 h fun e => hg (by simp [e])
    refine ⟨RankinSelbergDefinitions.col l y * up l.le_succ u0, up l.le_succ t * RowSectionUnit x, β x * r, ((M.zs 0).2.1 _ _ ((M.z0 _).2.1.1 (GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.columnUnipotent_col l y).1)
      ((M.up l _ u0).2.2.1 0 (((mt _ l).z0 u0).2.1.1 b1))).1, ?_, by rw [map_mul]; simp only [mul_assoc], mul_nonneg β.nonneg b3, ?_⟩
    · rw [Units.val_mul, val_Sx_eq_sg_of_isUnit hx]
      exact (hd t.val x b2 (bump_near β hs)).1
    · have := stepFunction_col_mul_up_mul_Sx χ β a 0 t hx
      rw [GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.col_zero, one_mul, lastEntry_zero, hχ.zero, b4] at this
      rw [this]; push_cast; ring

end GeneralLinearForms.Proofs₂.BumpFunctionInduction
