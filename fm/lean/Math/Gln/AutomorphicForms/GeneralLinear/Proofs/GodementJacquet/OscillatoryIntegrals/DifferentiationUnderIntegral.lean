import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.OscillatoryIntegrals.IntegrandDerivative

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OscillatoryIntegralDerivative
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.MatrixBlockEmbedding (up_entry up_up up_col col_entry)
open GeneralLinearForms.Proofs₂.MatrixMapContinuity (cont_col cont_up)

variable {n l : ℕ}

variable {hl : 0 < l} {hn : l ≤ n} {F : (Fin l → ℝ) → ℂ} {Ψ : GL (Fin n) ℝ → ℂ}

theorem bump_F1 (hF : Bump l F) (b : Fin l) : Bump l (F1 F b) :=
  bump_mul hF (contDiff_const.mul (coord_smooth b)).neg

theorem bump_rowEntryMultiple (hF : Bump l F) (c b : Fin l) : Bump l (RowEntryMultiple F c b) := by
  refine bump_mul hF ?_
  simp only [rwM, of_apply]
  split_ifs
  · exact coord_smooth _
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

theorem smo_wd_singleton (hr : St_r1) (hΨ : IsSmoothOnRealGroup Ψ) (p) : IsSmoothOnRealGroup (wd [p] Ψ) := ((hr n Ψ hΨ).2.2.2.1 p).1

def tg' (n : ℕ) (hl : 0 < l) (hn : l ≤ n) (hln : l < n) (F : (Fin l → ℝ) → ℂ) (Ψ : GL (Fin n) ℝ → ℂ) (b : Fin l)
    (x y ξ : Fin l → ℝ) : ℂ :=
  tg n hl hn (F1 F b) Ψ x y ξ + ∑ c : Fin l, tg n hl hn (RowEntryMultiple F c b) (wd [(Fin.castLE hn c, ⟨l, hln⟩)] Ψ) x y ξ

theorem tg'_cont (hr : St_r1) (hΨ : IsSmoothOnRealGroup Ψ) (hln : l < n) (hF : Bump l F) (b : Fin l) :
    Continuous fun p : (Fin l → ℝ) × (Fin l → ℝ) × (Fin l → ℝ) => tg' n hl hn hln F Ψ b p.1 p.2.1 p.2.2 := by
  unfold tg'
  exact (continuous_tg (bump_F1 hF b).1.continuous (hr n Ψ hΨ).1).add (continuous_finsetSum _ fun c _ =>
    continuous_tg (bump_rowEntryMultiple hF c b).1.continuous (hr n _ (smo_wd_singleton hr hΨ _)).1)

theorem tg'_off (hln : l < n) (hF : Bump l F) (b : Fin l) {ξ : Fin l → ℝ} (h : ξ ∉ Metric.closedBall (ce l) (1 / 2)) (x y) :
    tg' n hl hn hln F Ψ b x y ξ = 0 := by
  unfold tg'
  rw [tg_eq_zero_of_notMem_closedBall (bump_F1 hF b) h, Finset.sum_eq_zero fun c _ => tg_eq_zero_of_notMem_closedBall (bump_rowEntryMultiple hF c b) h _ _, add_zero]

theorem tg'_integral (hr : St_r1) (hΨ : IsSmoothOnRealGroup Ψ) (hln : l < n) (hF : Bump l F) (b : Fin l) (x y) :
    ∫ ξ, tg' n hl hn hln F Ψ b x y ξ = inn l (F1 F b) Ψ x y 1 +
      ∑ c : Fin l, inn l (RowEntryMultiple F c b) (wd [(Fin.castLE hn c, ⟨l, hln⟩)] Ψ) x y 1 := by
  unfold tg'
  rw [integral_add (integrable_tg (bump_F1 hF b) (hr n Ψ hΨ).1 x y)
    (integrable_finsetSum _ fun c _ => integrable_tg (bump_rowEntryMultiple hF c b) (hr n _ (smo_wd_singleton hr hΨ _)).1 x y),
    integral_finsetSum _ fun c _ => integrable_tg (bump_rowEntryMultiple hF c b) (hr n _ (smo_wd_singleton hr hΨ _)).1 x y,
    ← inn_one_eq_integral_tg (bump_F1 hF b)]
  congr 1
  exact Finset.sum_congr rfl fun c _ => (inn_one_eq_integral_tg (bump_rowEntryMultiple hF c b) x y).symm

theorem hasDerivAt_integral_of_compact_support (Φ Φ' : ℝ → (Fin l → ℝ) → ℂ) (S : Set (Fin l → ℝ)) (hS : IsCompact S) (hint : ∀ u, Integrable (Φ u))
    (hc : Continuous fun p : ℝ × (Fin l → ℝ) => Φ' p.1 p.2) (hoff : ∀ u ξ, ξ ∉ S → Φ' u ξ = 0)
    (hd : ∀ ξ u, HasDerivAt (fun u => Φ u ξ) (Φ' u ξ) u) :
    HasDerivAt (fun u => ∫ ξ, Φ u ξ) (∫ ξ, Φ' 0 ξ) 0 := by
  obtain ⟨K, hK⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod hS).exists_bound_of_continuousOn hc.continuousOn
  have hb : ∀ᵐ ξ ∂(volume : Measure (Fin l → ℝ)), ∀ u ∈ Metric.closedBall (0 : ℝ) 1, ‖Φ' u ξ‖ ≤ S.indicator (fun _ => K) ξ :=
    Eventually.of_forall fun ξ u hu => by
      by_cases hξ : ξ ∈ S
      · rw [Set.indicator_of_mem hξ]; exact hK (u, ξ) ⟨hu, hξ⟩
      · rw [Set.indicator_of_notMem hξ, hoff u ξ hξ, norm_zero]
  have hbi : Integrable (S.indicator fun _ => K) (volume : Measure (Fin l → ℝ)) :=
    (continuousOn_const.integrableOn_compact hS).integrable_indicator hS.measurableSet
  have hm' : AEStronglyMeasurable (Φ' 0) (volume : Measure (Fin l → ℝ)) :=
    (hc.comp (by fun_prop : Continuous fun ξ : Fin l → ℝ => ((0 : ℝ), ξ))).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)
    (Eventually.of_forall fun u => (hint u).aestronglyMeasurable) (hint 0) hm' hb hbi
    (Eventually.of_forall fun ξ u _ => hd ξ u)).2

theorem innerIntegral_diagonal_eq_integral (hl : 0 < l) (hn : l ≤ n) (hF : Bump l F) (x y : Fin l → ℝ) (b : Fin l) :
    (fun u : ℝ => inn l F Ψ (x + u • Pi.single b 1) (y + u • Pi.single b 1) 1) =
      fun u => ∫ ξ, tg n hl hn F Ψ (x + u • Pi.single b 1) (y + u • Pi.single b 1) ξ := funext fun _ => inn_one_eq_integral_tg hF _ _

theorem continuous_integrand_deriv_diagonal (hl : 0 < l) (hn : l ≤ n) (hr : St_r1) (hΨ : IsSmoothOnRealGroup Ψ) (hln : l < n) (hF : Bump l F) (x y : Fin l → ℝ) (b : Fin l) :
    Continuous fun p : ℝ × (Fin l → ℝ) =>
      tg' n hl hn hln F Ψ b (x + p.1 • Pi.single b 1) (y + p.1 • Pi.single b 1) p.2 := by
  have g : Continuous fun p : ℝ × (Fin l → ℝ) =>
      ((x + p.1 • Pi.single b (1 : ℝ) : Fin l → ℝ), (y + p.1 • Pi.single b (1 : ℝ) : Fin l → ℝ), p.2) := by
    have g1 : ∀ x : Fin l → ℝ, Continuous fun p : ℝ × (Fin l → ℝ) => (x + p.1 • Pi.single b (1 : ℝ) : Fin l → ℝ) := fun x =>
      continuous_pi fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact continuous_const.add (continuous_fst.mul continuous_const)
    exact (g1 x).prodMk ((g1 y).prodMk continuous_snd)
  have h := (tg'_cont (hl := hl) (hn := hn) (Ψ := Ψ) hr hΨ hln hF b).comp g
  simp only [Function.comp_def] at h
  exact h

theorem hasDerivAt_integrand_diagonal (hl : 0 < l) (hn : l ≤ n) (hm : St_mat) (hr : St_r1) (hΨ : IsSmoothOnRealGroup Ψ) (hln : l < n) (hF : Bump l F) (x y : Fin l → ℝ) (b : Fin l)
    (ξ : Fin l → ℝ) (u : ℝ) : HasDerivAt (fun u : ℝ => tg n hl hn F Ψ (x + u • Pi.single b 1) (y + u • Pi.single b 1) ξ)
      (tg' n hl hn hln F Ψ b (x + u • Pi.single b 1) (y + u • Pi.single b 1) ξ) u := hasDerivAt_oscillatoryIntegrand hm hr hΨ hln hF ξ x y b u

end GeneralLinearForms.GodementJacquet.OscillatoryIntegralDerivative
