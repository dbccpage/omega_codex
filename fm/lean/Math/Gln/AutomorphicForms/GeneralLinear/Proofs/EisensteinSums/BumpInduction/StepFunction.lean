import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BumpInduction.MatrixNormalForms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff Matrix.Norms.Operator FourierTransform

noncomputable section
namespace GeneralLinearForms.Proofs₂.BumpFunctionInduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] {l : ℕ}

structure Chi (χ : EE k → ℂ) : Prop where
  add : ∀ s t, χ (s + t) = χ s * χ t
  zero : χ 0 = 1
  cont : Continuous χ
  tr : ∃ θ : EE k, ∀ t, χ (θ * t) = (𝐞 (Algebra.trace ℝ (EE k) t) : ℂ)

def Good (χ : EE k → ℂ) (l : ℕ) (ε : ℝ) (a : GL (Fin l) (EE k) → ℂ) : Prop := Continuous a ∧ a 1 = 1 ∧
  (∀ u h, Uni u → a (u * h) = χ (sup 0 u) * a h) ∧
  ∀ h, a h ≠ 0 → ∃ u σ, ∃ t : ℝ, Uni u ∧ ‖σ.val - 1‖ ≤ ε ∧ h = u * σ ∧ 0 ≤ t ∧ a σ = t

def stp (χ : EE k → ℂ) (β : (Fin (l + 1) → EE k) → ℝ) (a : GL (Fin l) (EE k) → ℂ) : GL (Fin (l + 1)) (EE k) → ℂ :=
  fun g => β (lastRow₄ g) * (χ (lastEntry (LastColumnEntries (LastRowNormalForm g))) * a (MirabolicLeviPart (LastRowNormalForm g)))

theorem stepFunction_col_mul_up_mul_Sx (χ : EE k → ℂ) (β : (Fin (l + 1) → EE k) → ℝ) (a : GL (Fin l) (EE k) → ℂ) (y : Fin l → EE k) (h : GL (Fin l) (EE k))
    {x : Fin (l + 1) → EE k} (hu : IsUnit (sg x)) : stp χ β a (RankinSelbergDefinitions.col l y * up l.le_succ h * RowSectionUnit x) = β x * (χ (lastEntry y) * a h) := by
  rw [stp, (lrow_and_Fq_col_mul_up_mul_Sx y h hu).1, (lrow_and_Fq_col_mul_up_mul_Sx y h hu).2, (uniq y h).1, (uniq y h).2]

def Rad (l : ℕ) (ε δ : ℝ) : Prop := ∀ (M : Matrix (Fin l) (Fin l) (EE k)) (x : Fin (l + 1) → EE k), ‖M - 1‖ ≤ δ → ‖x - lastRow₄ 1‖ ≤ δ →
  ‖(1 + inc (EE k) (l + 1) l * (M - 1) * (inc (EE k) (l + 1) l)ᵀ) * sg x - 1‖ ≤ ε ∧ IsUnit (sg x)

theorem continuous_stepMap : Continuous (sg : (Fin (l + 1) → EE k) → _) := by unfold sg; fun_prop

theorem rad (l : ℕ) {ε : ℝ} (e0 : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ Rad (k := k) l ε δ := by
  have c2 : Continuous fun z : Matrix (Fin l) (Fin l) (EE k) × (Fin (l + 1) → EE k) =>
      (1 + inc (EE k) (l + 1) l * (z.1 - 1) * (inc (EE k) (l + 1) l)ᵀ) * sg z.2 - 1 := by unfold sg; fun_prop
  obtain ⟨δ, d0, hd⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (((c2.norm.tendsto (1, lastRow₄ 1)).eventually
    (ge_mem_nhds (show _ < ε by simpa [sg_lrow_one] using e0))).and ((continuous_snd.tendsto _).eventually ((continuous_stepMap.tendsto (lastRow₄ 1)).eventually
      (show ∀ᶠ m in 𝓝 (sg (lastRow₄ 1 : Fin (l + 1) → EE k)), IsUnit m by rw [sg_lrow_one]; exact SmoothVectorOrbitMap.nh 1))))
  exact ⟨δ, d0, fun M x a b => @hd (M, x) (by
    rw [← closedBall_prod_same]; exact ⟨mem_closedBall_iff_norm.2 a, mem_closedBall_iff_norm.2 b⟩)⟩

theorem lastRow_eq_apply_last (g : GL (Fin (l + 1)) (EE k)) : lastRow₄ g = g.val (Fin.last l) := GeneralLinearForms.Proofs₂.NearIdentityTestVectors.lst_eq_apply_last₂ _
theorem continuous_lastRow₄ : Continuous (lastRow₄ : GL (Fin (l + 1)) (EE k) → _) := by
  simp only [funext lastRow_eq_apply_last]
  exact continuous_pi fun j => Units.continuous_val.matrix_elem _ _

theorem continuousAt_lastRowNormalForm (g0 : GL (Fin (l + 1)) (EE k)) (hu : IsUnit (sg (lastRow₄ g0))) :
    ContinuousAt LastRowNormalForm g0 ∧ ∀ᶠ g in 𝓝 g0, IsUnit (sg (lastRow₄ g)) := by
  have := FiniteDimensional.complete ℝ (Matrix (Fin (l + 1)) (Fin (l + 1)) (EE k))
  obtain ⟨s, hs⟩ := hu
  have ev : ∀ᶠ x in 𝓝 (lastRow₄ g0), IsUnit (sg x) := (continuous_stepMap.tendsto (lastRow₄ g0)).eventually (hs ▸ SmoothVectorOrbitMap.nh s)
  have c : ContinuousAt RowSectionUnit (lastRow₄ g0) := Units.isOpenEmbedding_val.isInducing.continuousAt_iff.2
    (continuous_stepMap.continuousAt.congr (ev.mono fun x hx => (val_Sx_eq_sg_of_isUnit hx).symm))
  exact ⟨continuousAt_id.mul (ContinuousAt.comp (g := RowSectionUnit) c continuous_lastRow₄.continuousAt).inv, (continuous_lastRow₄.tendsto g0).eventually ev⟩

theorem continuous_stepFunction {χ : EE k → ℂ} (hχ : Continuous χ) {β : (Fin (l + 1) → EE k) → ℝ} (hβ : Continuous β) (hu : ∀ x ∈ tsupport β, IsUnit (sg x))
    {a : GL (Fin l) (EE k) → ℂ} (ha : Continuous a) : Continuous (stp χ β a) := by
  have := FiniteDimensional.complete ℝ (Matrix (Fin l) (Fin l) (EE k))
  refine continuous_iff_continuousAt.2 fun g0 => ?_
  by_cases h0 : lastRow₄ g0 ∈ tsupport β
  · obtain ⟨c, ev⟩ := continuousAt_lastRowNormalForm g0 (hu _ h0)
    have cv : ContinuousAt (fun g => (LastRowNormalForm g).val) g0 := Units.continuous_val.continuousAt.comp c
    have c1 : ContinuousAt (fun g => lastEntry (LastColumnEntries (LastRowNormalForm g))) g0 := by
      unfold lastEntry LastColumnEntries
      refine tendsto_finsetSum _ fun i _ => ?_
      split_ifs
      · exact (continuous_id.matrix_elem _ _).continuousAt.comp cv
      · exact continuousAt_const
    have c2 : ContinuousAt (fun g => MirabolicLeviPart (LastRowNormalForm g)) g0 := Units.isOpenEmbedding_val.isInducing.continuousAt_iff.2
      (ContinuousAt.congr ((continuous_id.matrix_submatrix Fin.castSucc Fin.castSucc).continuousAt.comp cv)
        (ev.mono fun g hg => Matrix.ext fun i j => ((spec _ (nf g hg).1).2 i j).symm))
    exact ((continuous_ofReal.comp (hβ.comp continuous_lastRow₄)).continuousAt).mul
      ((ContinuousAt.comp (g := χ) hχ.continuousAt c1).mul (ContinuousAt.comp (g := a) ha.continuousAt c2))
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [((isClosed_tsupport β).isOpen_compl.preimage continuous_lastRow₄).mem_nhds h0] with g hg
    rw [stp, image_eq_zero_of_notMem_tsupport hg]; simp

end GeneralLinearForms.Proofs₂.BumpFunctionInduction
