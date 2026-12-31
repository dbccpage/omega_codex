import Gln.AutomorphicForms.GeneralLinear.Proofs.HarishChandraFunction.LastRowIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.HarishChandraFunction_xi
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration GeneralLinearForms.GodementJacquet.GindikinKarpelevichIntegral GeneralLinearForms.ReductionTheory Metric

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n d : ℕ}
variable {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)}

theorem point2 (hm : MatApi K (n + 1)) (hL : LF μ d Kp)
    (hb : ∀ (g y : GL (Fin n) K) (t : Fin n → Kˣ), Uni y →
      bt (y * dg t * g) * dh t = ‖(dg t).val.det‖ ^ (((n : ℝ) - 1) / 2) * bt g)
    (κ : GL (Fin (n + 1)) K) (hκ : κ ∈ Kp (n + 1)) (hd : κ.inv (Fin.last n) 0 ≠ 0) :
    ∃ κ' ∈ Kp n, ∃ W : ℝ, 0 < W ∧ (∀ x ∈ Kp n, bt (κ * up n.le_succ x) = W * bt (κ' * x)) ∧
      ∏ j, ‖κ.inv (Fin.last n) j‖ ≤ (n.factorial : ℝ) ^ (n + 1) * W := by
  have hdet : (κ.val.submatrix Fin.succ Fin.castSucc).det ≠ 0 := by
    have h1 := inv_last κ 0
    rw [Fin.succAbove_zero] at h1
    intro h0
    rw [h0, norm_zero] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · exact hd (norm_eq_zero.1 h)
    · rw [((hL.cpt (n + 1)).2 κ hκ).2] at h; exact one_ne_zero h
  obtain ⟨y, hyv⟩ : ∃ y : GL (Fin n) K, y.val = κ.val.submatrix Fin.succ Fin.castSucc :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet, rfl⟩
  have hy0 : ∀ a c, κ.val a.succ c.castSucc = y.val a c := fun a c => by rw [hyv]; rfl
  obtain ⟨C, hC⟩ := exists_entryBound_gl y
  obtain ⟨u, t, κ', hu, hκ', hy, -⟩ := hL.iw n y C hC
  refine ⟨κ', hκ', DiagonalNormWeight t, wt_pos t, ?_, ?_⟩
  · intro x hx
    have e1 := bt_succ_eq_mul_norm_det (κ * up n.le_succ x) (y * x) (blk_mul hm κ y x hy0)
    have e2 : y * x = u * dg t * (κ' * x) := by rw [hy, mul_assoc]
    have e3 : ‖(y * x).val.det‖ = ‖(dg t).val.det‖ := by
      rw [e2, Units.val_mul, det_mul, det_unipotent_mul_diagonalUnit u t hu, det_diagonalUnit₃, Units.val_mul, det_mul, norm_mul, norm_mul,
        ((hL.cpt n).2 κ' hκ').2, ((hL.cpt n).2 x hx).2, mul_one, mul_one]
    have e4 := hb (κ' * x) u t hu
    rw [e1, e3, e2]
    apply mul_right_cancel₀ (zero_lt_torusModulus t).ne'
    calc bt (u * dg t * (κ' * x)) * ‖(dg t).val.det‖ * dh t
        = (bt (u * dg t * (κ' * x)) * dh t) * ‖(dg t).val.det‖ := by ring
      _ = (‖(dg t).val.det‖ ^ (((n : ℝ) - 1) / 2) * ‖(dg t).val.det‖) * bt (κ' * x) := by rw [e4]; ring
      _ = DiagonalNormWeight t * bt (κ' * x) * dh t := by rw [← weight_mul_torusModulus]; ring
  · have hk1 : κ * up n.le_succ κ'⁻¹ ∈ Kp (n + 1) := mul_mem hκ (hL.up n _ (inv_mem hκ'))
    obtain ⟨hB, hD⟩ := (hL.cpt (n + 1)).2 _ hk1
    have hent : ∀ a c, (κ * up n.le_succ κ'⁻¹).val a.succ c.castSucc = (u * dg t).val a c := by
      intro a c
      rw [blk_mul hm κ y κ'⁻¹ hy0, hy, mul_inv_cancel_right]
    have hinv : ∀ j, (κ * up n.le_succ κ'⁻¹).inv (Fin.last n) j = κ.inv (Fin.last n) j := by
      intro j
      have e : (κ * up n.le_succ κ'⁻¹)⁻¹ = up n.le_succ κ' * κ⁻¹ := by
        rw [_root_.mul_inv_rev, ← map_inv, inv_inv]
      show ((κ * up n.le_succ κ'⁻¹)⁻¹).val _ _ = (κ⁻¹).val _ _
      rw [e, up_mul_last hm]
    have hj : ∀ j : Fin (n + 1), ‖κ.inv (Fin.last n) j‖ ≤
        n.factorial * ∏ l : Fin n, (if j.val ≤ l.val then ‖(t l).val‖ else 1) := by
      intro j
      have h1 := inv_last (κ * up n.le_succ κ'⁻¹) j
      rw [hD, mul_one, hinv] at h1
      rw [h1]
      refine (hess n _ (fun a b => (hB a b).1) (fun a c h => by
        rw [hent, unipotent_mul_diagonal_apply u t hu a c h.le, if_neg h.ne']) j).trans (le_of_eq ?_)
      congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [hent, unipotent_mul_diagonal_apply u t hu l l le_rfl, if_pos rfl]
    calc ∏ j, ‖κ.inv (Fin.last n) j‖
        ≤ ∏ j : Fin (n + 1), ((n.factorial : ℝ) * ∏ l : Fin n, (if j.val ≤ l.val then ‖(t l).val‖ else 1)) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hj j)
      _ = _ := by
          rw [Finset.prod_mul_distrib, prod_tri, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl

theorem lintegral_eq_lintegral_lintegral_mul_blockEmbedding (h2 : LF μ d Kp) (hc : Continuous (bt : GL (Fin (n + 1)) K → ℝ)) (ν : Measure (GL (Fin (n + 1)) K))
    (ν' : Measure (GL (Fin n) K)) (hν : IsHaarProbabilityOn (Kp (n + 1)) ν) (hν' : IsHaarProbabilityOn (Kp n) ν') (a : ℝ) :
    ∫⁻ κ, ff a κ ∂ν = ∫⁻ κ, ∫⁻ x, ff a (κ * up n.le_succ x) ∂ν' ∂ν := by
  have := hν.prob
  have := hν'.prob
  have hf := measurable_averagingIntegrand hc a
  have h1 : ∀ᵐ x ∂ν', ∫⁻ κ, ff a (κ * up n.le_succ x) ∂ν = ∫⁻ κ, ff a κ ∂ν := hν'.ae.mono fun x hx => by
    have e := (hν.inv _ (h2.up n x hx)).2
    conv_rhs => rw [← e]
    rw [lintegral_map hf (continuous_mul_const _).measurable]
  have h3 : Measurable (Function.uncurry fun (κ : GL (Fin (n + 1)) K) (x : GL (Fin n) K) => ff a (κ * up n.le_succ x)) :=
    hf.comp (continuous_fst.mul ((cont_up n.le_succ).comp continuous_snd)).measurable
  rw [lintegral_lintegral_swap h3.aemeasurable, lintegral_congr_ae h1, lintegral_const, measure_univ, mul_one]

theorem inner2 (hm : MatApi K (n + 1)) (hL : LF μ d Kp)
    (hb : ∀ (g y : GL (Fin n) K) (t : Fin n → Kˣ), Uni y →
      bt (y * dg t * g) * dh t = ‖(dg t).val.det‖ ^ (((n : ℝ) - 1) / 2) * bt g)
    (hc : Continuous (bt : GL (Fin n) K → ℝ)) (ν' : Measure (GL (Fin n) K)) (hν' : IsHaarProbabilityOn (Kp n) ν') (a : ℝ) (ha : 0 < a)
    (κ : GL (Fin (n + 1)) K) (hκ : κ ∈ Kp (n + 1)) :
    ∫⁻ x, ff a (κ * up n.le_succ x) ∂ν' ≤
      (ENNReal.ofReal ((n.factorial : ℝ) ^ (n + 1)) ^ a * (∫⁻ x, ff a x ∂ν') + 1) *
        ENNReal.ofReal (∏ j, ‖κ.inv (Fin.last n) j‖) ^ (-a) := by
  by_cases hd : κ.inv (Fin.last n) 0 = 0
  · have : ∏ j, ‖κ.inv (Fin.last n) j‖ = 0 := Finset.prod_eq_zero (Finset.mem_univ 0) (by rw [hd, norm_zero])
    rw [this, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top (by simp)]
    exact le_top
  · obtain ⟨κ', hκ', W, hW, h1, h3⟩ := point2 hm hL hb κ hκ hd
    have hf := measurable_averagingIntegrand hc a
    have e1 : ∫⁻ x, ff a (κ * up n.le_succ x) ∂ν' = ∫⁻ x, ENNReal.ofReal W ^ (-a) * ff a (κ' * x) ∂ν' := by
      refine lintegral_congr_ae (hν'.ae.mono fun x hx => ?_)
      show ENNReal.ofReal _ ^ (-a) = _ * ENNReal.ofReal _ ^ (-a)
      rw [h1 x hx, ENNReal.ofReal_mul hW.le, ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    have e2 : ∫⁻ x, ff a (κ' * x) ∂ν' = ∫⁻ x, ff a x ∂ν' := by
      have e := (hν'.inv _ hκ').1
      conv_rhs => rw [← e]
      rw [lintegral_map hf (continuous_const_mul _).measurable]
    have hfm : Measurable fun x : GL (Fin n) K => ff a (κ' * x) := hf.comp (continuous_const_mul κ').measurable
    rw [e1, lintegral_const_mul _ hfm, e2]
    have hF : (0 : ℝ) < (n.factorial : ℝ) ^ (n + 1) := by positivity
    have e3 := ennreal_rpow_neg_le_of_le_mul a (ENNReal.ofReal (∏ j, ‖κ.inv (Fin.last n) j‖)) (ENNReal.ofReal W)
      (ENNReal.ofReal ((n.factorial : ℝ) ^ (n + 1))) ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.2 hF).ne' ENNReal.ofReal_ne_top ha.le
      (by rw [← ENNReal.ofReal_mul hF.le]; exact ENNReal.ofReal_le_ofReal h3)
    calc ENNReal.ofReal W ^ (-a) * ∫⁻ x, ff a x ∂ν'
        ≤ (ENNReal.ofReal ((n.factorial : ℝ) ^ (n + 1)) ^ a * ENNReal.ofReal (∏ j, ‖κ.inv (Fin.last n) j‖) ^ (-a)) *
            ∫⁻ x, ff a x ∂ν' := by gcongr
      _ = (ENNReal.ofReal ((n.factorial : ℝ) ^ (n + 1)) ^ a * ∫⁻ x, ff a x ∂ν') *
            ENNReal.ofReal (∏ j, ‖κ.inv (Fin.last n) j‖) ^ (-a) := by ring
      _ ≤ _ := by gcongr; exact le_self_add

theorem gk (hmat : ReductionTheory.St_mat) (hnu : St_nu) (hL : LF μ d Kp) (n : ℕ) : ∀ ν (a : ℝ), IsHaarProbabilityOn (Kp n) ν → 0 ≤ a → a < d → ∫⁻ κ, ff a κ ∂ν < ⊤ := by
  induction n with
  | zero =>
    intro ν a hν _ _
    have := hν.prob
    have : ∀ κ : GL (Fin 0) K, ff a κ = 1 := fun κ => by simp [ff, bt]
    simp [this]
  | succ n ih =>
    intro ν a hν ha0 ha1
    have := hν.prob
    rcases ha0.eq_or_lt with rfl | ha
    · simp [ff]
    obtain ⟨ν', hν'⟩ := hnu K n (Kp n) (hL.cpt n).1
    have hI := ih ν' a hν' ha0 ha1
    have hS := sph hL ν a hν ha0 ha1
    rw [lintegral_eq_lintegral_lintegral_mul_blockEmbedding hL BruhatCellMinorBound.continuous_bt₂ ν ν' hν hν' a]
    refine lt_of_le_of_lt (lintegral_mono_ae (hν.ae.mono fun κ hκ =>
      inner2 (hmat K (n + 1)) hL (fun g y t hy => BruhatCellMinorBound.bt_uni_dg_mul_left g y t hy) BruhatCellMinorBound.continuous_bt₂ ν' hν' a ha κ hκ)) ?_
    rw [lintegral_const_mul' _ _ (by
      refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha0 ENNReal.ofReal_ne_top) hI.ne, ENNReal.one_ne_top⟩)]
    exact ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg ha0 ENNReal.ofReal_ne_top) hI, ENNReal.one_lt_top⟩) hS

end GeneralLinearForms.Proofs₂.HarishChandraFunction_xi
