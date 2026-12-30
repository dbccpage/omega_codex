import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.ArchimedeanFactor.BlockBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.WhittakerFactorisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinArchimedeanFactor
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.SectionWhittakerFactorisation (archComponent_decomposition_element archComponent_wb_mul_uni_mul_jE)
open GeneralLinearForms.GodementJacquet.AdelicHeight (row_le op_le)

variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

theorem supp (hc : St_cmp) (hF : BigCellSectionWellDefined) (S : Finset (Pl k)) M b (W : G k i → ℂ) (W' : G k l → ℂ) (hS : SecD S M b W W') : ∃ ε₀ R₁ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 ≤ R₁ ∧
    ∀ (t : GL (Fin (i + l)) (EE k)) (X : Blk (i + l) l → Ad k) (z : ℂ), ‖t.val - 1‖ ≤ ε₀ → sec S M b W W' z (wb i l * uni X * jE t) ≠ 0 → ∀ p, ‖pinf (X p)‖ ≤ R₁ := by
  obtain ⟨ρ₀, hρ₀⟩ := isBounded_iff_forall_norm_le.1 hS.cpt.isCompact.isBounded
  have r0 : 0 ≤ max ρ₀ 0 := le_max_right _ _
  obtain ⟨ε₀, R₁, e0, e1, r1, H⟩ := bound_x (k := k) (i := i) (l := l) (i * max ρ₀ 0) (by positivity)
  refine ⟨ε₀, R₁, e0, e1, r1, fun t X z ht hne p => ?_⟩
  have hD : ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = wb i l * uni X * jE t := by
    by_contra hcn
    exact hne (by unfold sec; rw [dif_neg hcn])
  obtain ⟨D, oD, eD⟩ := hD
  rw [← eD, hF k i l S M b W W' z hS D oD] at hne
  have hb : b (fun p => pinf (D.x p)) ≠ 0 := by
    intro h0
    apply hne
    unfold BigCellDecomposition₂.vl rho
    split_ifs <;> simp [h0]
  have hx : ‖fun p => pinf (D.x p)‖ ≤ max ρ₀ 0 := (hρ₀ _ (subset_tsupport _ hb)).trans (le_max_left _ _)
  have hxm : ‖xm (pinf ∘ D.x)‖ ≤ i * max ρ₀ 0 := by
    refine op_le _ _ (by positivity) fun r => ?_
    calc ∑ s, ‖xm (pinf ∘ D.x) r s‖ ≤ ∑ _s : Fin i, max ρ₀ 0 := Finset.sum_le_sum fun s _ => (norm_le_pi_norm (fun p => pinf (D.x p)) _).trans hx
      _ = i * max ρ₀ 0 := by simp
  have e := archComponent_decomposition_element D
  rw [oD.2.1, mul_one, eD, archComponent_wb_mul_uni_mul_jE hc] at e
  exact H _ _ _ _ _ t ht hxm e.symm p

theorem sec_mod (S : Finset (Pl k)) M b (W : G k i → ℂ) (W' : G k l → ℂ) (g : G k (i + l)) (R : ℝ) (z : ℂ) (hz : |z.re| ≤ R) :
    ‖sec S M b W W' z g‖ ≤ ‖sec S M b W W' (R : ℂ) g‖ + ‖sec S M b W W' (-R : ℂ) g‖ := by
  unfold sec
  split_ifs with h
  · set D := h.choose
    unfold BigCellDecomposition₂.vl
    simp only [norm_mul, Complex.norm_exp]
    have re1 : ∀ w : ℂ, (((l : ℂ) * lnd D.a - i * lnd D.d) / 2 - w * lnd D.d).re = ((l : ℝ) * lnd D.a - i * lnd D.d) / 2 - w.re * lnd D.d := by
      intro w
      have : ((l : ℂ) * lnd D.a - i * lnd D.d) / 2 = ((((l : ℝ) * lnd D.a - i * lnd D.d) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this]; simp
    rw [re1, re1, re1]
    have hz' := abs_le.1 hz
    have key : Real.exp (((l : ℝ) * lnd D.a - i * lnd D.d) / 2 - z.re * lnd D.d) ≤ Real.exp (((l : ℝ) * lnd D.a - i * lnd D.d) / 2 - (R : ℂ).re * lnd D.d) + Real.exp (((l : ℝ) * lnd D.a - i * lnd D.d) / 2 - (-R : ℂ).re * lnd D.d) := by
      simp only [Complex.ofReal_re, Complex.neg_re]
      rcases le_total 0 (lnd D.d) with h0 | h0
      · refine le_trans (Real.exp_le_exp.2 ?_) (le_add_of_nonneg_left (Real.exp_pos _).le)
        nlinarith
      · refine le_trans (Real.exp_le_exp.2 ?_) (le_add_of_nonneg_right (Real.exp_pos _).le)
        nlinarith
    have c0 : 0 ≤ ‖W D.a‖ * ‖W' D.d‖ * ‖(rho S M b D.x : ℂ)‖ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right key c0]
  · simp
theorem sec_diff (S : Finset (Pl k)) M b (W : G k i → ℂ) (W' : G k l → ℂ) (g : G k (i + l)) : Differentiable ℂ fun z => sec S M b W W' z g := by
  unfold sec
  split_ifs with h
  · unfold BigCellDecomposition₂.vl
    exact ((((differentiable_const _).sub (differentiable_id.mul_const _)).cexp.mul_const _).mul_const _).mul_const _
  · exact differentiable_const _

theorem isClopen_VV_of_modulus (hb : St_bas) (S : Finset (Pl k)) (M : (Ad k)ˣ) (hM : IsModulus₂ S M) : IsClopen (AdelicBlockBox S M : Set (Blk (i + l) l → Ad k)) := by
  have e : (AdelicBlockBox S M : Set (Blk (i + l) l → Ad k)) = ⋂ p, (fun X : Blk (i + l) l → Ad k => (M⁻¹).val * X p) ⁻¹' {x | IsIntegralAdele₂ x} := by
    ext X
    simp only [AdelicBlockBox, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, IsIntegralAdele₂]
    refine forall_congr' fun p => forall_congr' fun v => ?_
    have h1 : pv v (M⁻¹).val * pv v M.val = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    have h2 : ‖pv v (M⁻¹).val‖ * ‖pv v M.val‖ = 1 := by rw [← norm_mul, h1, norm_one]
    have h3 : 0 < ‖pv v M.val‖ := by
      rcases (norm_nonneg (pv v M.val)).eq_or_lt with h | h
      · rw [← h, mul_zero] at h2; exact absurd h2 (by norm_num)
      · exact h
    have h4 : ‖pv v (M⁻¹).val‖ = ‖pv v M.val‖⁻¹ := eq_inv_of_mul_eq_one_left h2
    rw [map_mul, norm_mul, h4, inv_mul_le_iff₀ h3, mul_one]
    by_cases hv : v ∈ S
    · simp [hv]
    · simp [hv, hM.2.2 v (by simpa using hv)]
  rw [e]
  exact isClopen_iInter_of_finite fun p => (hb k).opn.preimage (continuous_const.mul (continuous_apply p))

theorem ball_cpt {n : ℕ} (ε₀ : ℝ) (h : ε₀ ≤ 1 / 2) : IsCompact {t : GL (Fin n) (EE k) | ‖t.val - 1‖ ≤ ε₀} := by
  have h1 : IsCompact (Metric.closedBall (1 : Matrix (Fin n) (Fin n) (EE k)) ε₀) := isCompact_closedBall _ _
  have h2 : Metric.closedBall (1 : Matrix (Fin n) (Fin n) (EE k)) ε₀ ⊆ Set.range (Units.val : GL (Fin n) (EE k) → Matrix (Fin n) (Fin n) (EE k)) := by
    intro m hm
    have : ‖1 - m‖ < 1 := by
      rw [← dist_eq_norm, dist_comm]; exact lt_of_le_of_lt (Metric.mem_closedBall.1 hm) (by linarith)
    obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one this
    exact ⟨u, by rw [hu]; abel⟩
  have h3 := (Units.isOpenEmbedding_val (R := Matrix (Fin n) (Fin n) (EE k))).isInducing.isCompact_preimage_iff h2
  have e : {t : GL (Fin n) (EE k) | ‖t.val - 1‖ ≤ ε₀} = Units.val ⁻¹' Metric.closedBall (1 : Matrix (Fin n) (Fin n) (EE k)) ε₀ := by
    ext t; simp [Metric.mem_closedBall, dist_eq_norm]
  rw [e]; exact h3.2 h1

end GeneralLinearForms.Proofs₂.EisensteinArchimedeanFactor
