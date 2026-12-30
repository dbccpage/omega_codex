import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.HeightBounds.CramerConstant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CramerBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

open GeneralLinearForms.Proofs₂.EisensteinFiniteSeries (blockUnipotent_zero₆ blockDiag_one_one blockUnipotent_mem_maximalCompact₂ map_uni map_blockDiagonal₃ map_blockWeylElement szv_uni_le_of_norm_le nm_uni_le_of_norm_le)

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → GodementJacquet.St_ht → EisensteinSums.St_min → CramerHeightBound := by
  intro _ hb hc _ _ hht hmin k _ _ _ i l S C₀
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = (Finset.univ : Finset (Equiv.Perm (Fin l))).card * (((i + l : ℕ) : ℝ) * ((i + l : ℕ) : ℝ) * max 1 C₀) ^ l := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c3 : ℝ, c3 = 1 + 2 * ‖(1 : Matrix (Fin (i + l)) (Fin (i + l)) (EE k))‖ + 2 * (i + l : ℕ) := ⟨_, rfl⟩
  have ChainPolynomialAlgebra : 0 ≤ K1 := by rw [hK1]; positivity
  have c3p : 0 ≤ c3 := by rw [hc3]; positivity
  obtain ⟨dd, hdd⟩ : ∃ dd : ℕ, dd = ∑ w : InfinitePlace k, w.mult := ⟨_, rfl⟩
  refine ⟨c3 * K1 ^ dd, l * dd + l, fun ξ σ g D hD hx he => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : (Ad k)ˣ, a = GeneralLinearGroup.det D.d := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = mu (fun m => (m : ℝ)) i l (max 1 C₀) (hh g) := ⟨_, rfl⟩
  have hg1 : 1 ≤ hh g := ((hht k _).one g).1
  have hμ2 : μ = K1 * hh g ^ l := by rw [hμ, mu_eq, hK1]
  have μp : 0 ≤ μ := by rw [hμ2]; positivity
  have hr := real_loc hmin S C₀ D ξ σ g hD hx he
  have hf := fin_loc hb hc hmin S C₀ D ξ σ g hD hx he
  rw [← ha] at hr hf
  rw [← hμ] at hr
  have Ap : ∀ w, 0 < ‖fw w a.val‖ := by
    intro w
    rcases (norm_nonneg (fw w a.val)).lt_or_eq with h | h
    · exact h
    · have := (hr w).1; rw [← h, zero_mul] at this; linarith
  have hQ : ∏ w : InfinitePlace k, (‖fw w a.val‖ * μ) ^ w.mult = mixedEmbedding.norm (pinf a.val) * μ ^ dd := by
    simp only [mul_pow]
    rw [Finset.prod_mul_distrib, mixedNorm_eq_prod_infinitePlace, Finset.prod_pow_eq_pow_sum, hdd]; rfl
  have Np : 0 < mixedEmbedding.norm (pinf a.val) := by rw [mixedNorm_eq_prod_infinitePlace]; exact Finset.prod_pos fun w _ => pow_pos (Ap w) _
  obtain ⟨Q, hQd⟩ : ∃ Q : ℝ, Q = ∏ w : InfinitePlace k, (‖fw w a.val‖ * μ) ^ w.mult := ⟨_, rfl⟩
  have hp1 : ∀ w : InfinitePlace k, 1 ≤ (‖fw w a.val‖ * μ) ^ w.mult := fun w => one_le_pow₀ (hr w).1
  have Q1 : 1 ≤ Q := by rw [hQd]; exact one_le_prod _ _ hp1
  have hξ : ∀ p, ‖pinf (algebraMap k (Ad k) (ξ p))‖ ≤ Q := fun p =>
    norm_le_of_forall_infinitePlace_le _ _ (le_trans zero_le_one Q1) fun w => ((hr w).2 p).trans (by
      rw [hQd]
      exact (le_self_pow₀ (hr w).1 (InfinitePlace.mult_pos).ne').trans (le_prod _ hp1 w))
  have e1 : glInfiniteComponent (rat (uni ξ) : G k (i + l)) = uni (fun p => pinf (algebraMap k (Ad k) (ξ p))) := by
    show GeneralLinearGroup.map _ (GeneralLinearGroup.map _ _) = _
    rw [map_uni, map_uni]; rfl
  have e2 : ∀ v, gv v (rat (uni ξ) : G k (i + l)) = uni (fun p => pv v (algebraMap k (Ad k) (ξ p))) := by
    intro v
    show GeneralLinearGroup.map _ (GeneralLinearGroup.map _ _) = _
    rw [map_uni, map_uni]; rfl
  have n1 : 1 + nm (glInfiniteComponent (rat (uni ξ) : G k (i + l))) ≤ c3 * Q := by
    have := nm_uni_le_of_norm_le Q (le_trans zero_le_one Q1) _ hξ
    rw [e1, hc3]
    have h1 := norm_nonneg (1 : Matrix (Fin (i + l)) (Fin (i + l)) (EE k))
    nlinarith
  have n2 : ∏ᶠ v, localMatrixSize v (gv v (rat (uni ξ) : G k (i + l))) ≤ (∏ᶠ v, ‖pv v a.val‖) * (∏ᶠ v, localMatrixSize v (gv v g)) ^ l :=
    finprod_bd _ _ _ l (fun v => le_max_left _ _) (fun v => le_max_left _ _) (fun v => by rw [e2]; exact szv_uni_le_of_norm_le v _ _ (hf v).1 (hf v).2) (fin_a hb a) (fin_s hc g)
  have Pp : 0 < ∏ᶠ v, ‖pv v a.val‖ := by
    refine finprod_induction (p := fun x : ℝ => 0 < x) one_pos (fun _ _ hx hy => mul_pos hx hy) fun v => ?_
    rcases (norm_nonneg (pv v a.val)).lt_or_eq with h | h
    · exact h
    · have := (hf v).1; rw [← h, zero_mul] at this; linarith
  have eln : Real.exp (lnd D.d) = mixedEmbedding.norm (pinf a.val) * ∏ᶠ v, ‖pv v a.val‖ := by
    show Real.exp (ln (GeneralLinearGroup.det D.d)) = _
    rw [← ha]; unfold ln
    rw [Real.exp_log (mul_pos Np Pp)]
  have n3 : (∏ᶠ v, localMatrixSize v (gv v g)) ^ l ≤ hh g ^ l := pow_le_pow_left₀ (le_trans zero_le_one (P_one g)) (finprod_localMatrixSize_le_height g) l
  have n4 : 0 ≤ ∏ᶠ v, localMatrixSize v (gv v (rat (uni ξ) : G k (i + l))) := le_trans zero_le_one (P_one _)
  calc hh (rat (uni ξ) : G k (i + l)) = (1 + nm (glInfiniteComponent (rat (uni ξ) : G k (i + l)))) * ∏ᶠ v, localMatrixSize v (gv v (rat (uni ξ) : G k (i + l))) := rfl
    _ ≤ (c3 * Q) * ((∏ᶠ v, ‖pv v a.val‖) * hh g ^ l) :=
      mul_le_mul n1 (n2.trans (mul_le_mul_of_nonneg_left n3 Pp.le)) n4 (mul_nonneg c3p (le_trans zero_le_one Q1))
    _ = c3 * K1 ^ dd * Real.exp (lnd D.d) * hh g ^ (l * dd + l) := by
      rw [hQd, hQ, eln, hμ2, mul_pow, pow_add, pow_mul]; ring

end GeneralLinearForms.Proofs₂.CramerBound
