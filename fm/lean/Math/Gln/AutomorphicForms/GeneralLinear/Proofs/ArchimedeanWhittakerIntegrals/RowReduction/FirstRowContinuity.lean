import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.RowReduction.ExtensionByZero

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.FirstRowContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.PartialFourierIntegrability GeneralLinearForms.Proofs₂.L_j35 GeneralLinearForms.Proofs₂.LastRowContinuity

theorem c_cons {𝕜 : Type} [RCLike 𝕜] {m : ℕ} : Continuous fun p : Fr 𝕜 m × RowVectorSpace 𝕜 m => (Fin.cons p.2 p.1 : Mx (m + 1) 𝕜) := by
  refine continuous_pi fun a => ?_
  refine Fin.cases ?_ (fun i => ?_) a
  · simp only [Fin.cons_zero]; exact continuous_snd
  · simp only [Fin.cons_succ]; exact (continuous_apply i).comp continuous_fst

theorem n_cons {𝕜 : Type} [RCLike 𝕜] {m : ℕ} (x' : Fr 𝕜 m) (z : RowVectorSpace 𝕜 m) : 1 + ‖(Fin.cons z x' : Mx (m + 1) 𝕜)‖ ≤ (1 + ‖x'‖) * (1 + ‖z‖) := by
  have : ‖(Fin.cons z x' : Mx (m + 1) 𝕜)‖ ≤ ‖x'‖ + ‖z‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    refine Fin.cases ?_ (fun i => ?_) a
    · simp only [Fin.cons_zero]; linarith [norm_nonneg x']
    · simp only [Fin.cons_succ]; linarith [norm_nonneg z, norm_le_pi_norm x' i]
  nlinarith [norm_nonneg x', norm_nonneg z, mul_nonneg (norm_nonneg x') (norm_nonneg z)]

theorem main : ModulusCharacterKernelRules → WhittakerTypeRightTranslate → ModerateGrowthTranslateBound → LeftIntegrandIntegrable := by
  intro _ hwtr hlgb 𝕜 _ _ _ μ hμ m c W k hW hk a Φ
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  set N : ℕ := Module.finrank ℝ (RowVectorSpace 𝕜 m) + 1 with hN
  obtain ⟨M, hM⟩ := hlgb 𝕜 (m + 1) _ (MonoidHom.id _) W (((hwtr 𝕜 μ hμ (m + 1) c W 1).1 hW).2)
  obtain ⟨C0, h0⟩ := hM 1
  obtain ⟨C1, h1⟩ := dec Φ (M + N)
  set ρ : ℝ := (m : ℝ) / 2 - (m + 1) with hρ
  set F : GL (Fin (m + 1)) 𝕜 → ℂ := fun x => W x * k (a * dt x) * (md (dt x).val ^ ρ : ℝ) with hF
  have cF : Continuous F :=
    (hW.1.mul (hk.1.comp (continuous_const.mul GeneralLinearForms.Proofs₂.HaarGroupIntegrability.continuous_detUnit₄))).mul (GeneralLinearForms.Proofs₂.HaarGroupIntegrability.cmr ρ)
  have bd : ∀ j : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x : GL (Fin (m + 1)) 𝕜, ‖F x‖ ≤ K * (1 + ‖(fun a b => x.val a b : Mx (m + 1) 𝕜)‖) ^ M * md (dt x).val ^ j := by
    intro j
    set e : ℝ := ρ - (j : ℝ) with he
    obtain ⟨Ca, ha⟩ := hk.2 (-e - M)
    obtain ⟨Cb, hb⟩ := hk.2 (-e + M)
    have pa : 0 ≤ md a.val := by unfold md; positivity
    refine ⟨|C0| * 2 ^ M * |2 ^ M * (Ca * md a.val ^ (-e - (M : ℝ)) + Cb * md a.val ^ (-e + (M : ℝ)))|, by positivity, fun x => ?_⟩
    set d := md (dt x).val with hd
    set A := 1 + ‖(fun a b => x.val a b : Mx (m + 1) 𝕜)‖ with hA
    have pA : 0 ≤ A := by positivity
    have pd : 0 < d := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.m_pos x
    have mm : md (a * dt x).val = md a.val * d := by rw [hd]; unfold md; rw [Units.val_mul, norm_mul, mul_pow]
    have ha' : ‖k (a * dt x)‖ ≤ Ca * md a.val ^ (-e - (M : ℝ)) * d ^ (-e - (M : ℝ)) := by
      have := ha (a * dt x); rw [mm, Real.mul_rpow pa pd.le] at this; linarith
    have hb' : ‖k (a * dt x)‖ ≤ Cb * md a.val ^ (-e + (M : ℝ)) * d ^ (-e + (M : ℝ)) := by
      have := hb (a * dt x); rw [mm, Real.mul_rpow pa pd.le] at this; linarith
    have g0 : ‖W x‖ ≤ C0 * (A * (1 + d⁻¹)) ^ M := by simpa using h0 x
    have g2 := kb (κ := ‖k (a * dt x)‖) (e := e) (M := M) (norm_nonneg _) pd ha' hb'
    have g2' := le_trans g2 (le_abs_self _)
    have pi' : 0 < d⁻¹ := inv_pos.2 pd
    have s1 : 1 + d⁻¹ ≤ 2 * (d + d⁻¹) := by
      have : 1 ≤ d + d⁻¹ := by
        rcases le_total 1 d with h | h
        · linarith
        · have := (one_le_inv₀ pd).2 h; linarith
      linarith
    have g1 : ‖W x‖ ≤ |C0| * 2 ^ M * A ^ M * (d + d⁻¹) ^ M := by
      refine le_trans g0 ?_
      calc C0 * (A * (1 + d⁻¹)) ^ M ≤ |C0| * (A * (2 * (d + d⁻¹))) ^ M := by
            refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
            exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left s1 pA) _
        _ = _ := by rw [mul_pow, mul_pow]; ring
    have ee : d ^ ρ = d ^ e * d ^ j := by
      rw [← Real.rpow_natCast, ← Real.rpow_add pd, he]; congr 1; ring
    have nF : ‖F x‖ = ‖W x‖ * (‖k (a * dt x)‖ * d ^ e) * d ^ j := by
      simp only [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (Real.rpow_pos_of_pos pd ρ), ee]; ring
    rw [nF]
    have pj : 0 ≤ d ^ j := by positivity
    have pe : 0 ≤ ‖k (a * dt x)‖ * d ^ e := by positivity
    apply mul_le_mul_of_nonneg_right _ pj
    calc ‖W x‖ * (‖k (a * dt x)‖ * d ^ e) ≤ (|C0| * 2 ^ M * A ^ M * (d + d⁻¹) ^ M) * (‖k (a * dt x)‖ * d ^ e) := mul_le_mul_of_nonneg_right g1 pe
      _ = (|C0| * 2 ^ M * A ^ M) * (‖k (a * dt x)‖ * d ^ e * (d + d⁻¹) ^ M) := by ring
      _ ≤ (|C0| * 2 ^ M * A ^ M) * _ := mul_le_mul_of_nonneg_left g2' (by positivity)
      _ = _ := by ring
  obtain ⟨K0, k0, b0⟩ := bd 0
  obtain ⟨K1, k1, b1⟩ := bd 1
  have cE : Continuous (ex0 F) := by
    refine continuous_extendByZero_of_norm_le F cF (fun y => K1 * (1 + ‖y‖) ^ M) ?_ fun x => ?_
    · exact continuous_const.mul ((continuous_const.add continuous_norm).pow _)
    · have h := b1 x
      rw [pow_one] at h
      exact h
  set J : Fr 𝕜 m × RowVectorSpace 𝕜 m → ℂ := fun p => Φ p.2 * ex0 F (Fin.cons p.2 p.1 : Mx (m + 1) 𝕜) with hJ
  have cJ : Continuous J := (Φ.continuous.comp continuous_snd).mul (cE.comp c_cons)
  have c1 : 0 ≤ C1 := le_trans (by positivity) (h1 0)
  have bJ : ∀ x' z, ‖J (x', z)‖ ≤ C1 * K0 * (1 + ‖x'‖) ^ M * (1 + ‖z‖) ^ (-(N : ℝ)) := by
    intro x' z
    have p1 : 0 < 1 + ‖z‖ := by positivity
    by_cases h : IsUnit (of (Fin.cons z x' : Mx (m + 1) 𝕜))
    · have e1 : J (x', z) = Φ z * F h.unit := by simp only [hJ]; unfold ex0; rw [dif_pos h]
      have g := b0 h.unit
      have e2 : (fun a b => h.unit.val a b : Mx (m + 1) 𝕜) = Fin.cons z x' := rfl
      rw [e2, pow_zero, mul_one] at g
      have g' : ‖F h.unit‖ ≤ K0 * ((1 + ‖x'‖) ^ M * (1 + ‖z‖) ^ M) := by
        refine le_trans g (mul_le_mul_of_nonneg_left ?_ k0)
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (n_cons x' z) _
      rw [e1, norm_mul, Real.rpow_neg p1.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc ‖Φ z‖ * ‖F h.unit‖ * (1 + ‖z‖) ^ N ≤ ‖Φ z‖ * (K0 * ((1 + ‖x'‖) ^ M * (1 + ‖z‖) ^ M)) * (1 + ‖z‖) ^ N := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left g' (norm_nonneg _)
        _ = (‖Φ z‖ * (1 + ‖z‖) ^ (M + N)) * (K0 * (1 + ‖x'‖) ^ M) := by rw [pow_add]; ring
        _ ≤ C1 * (K0 * (1 + ‖x'‖) ^ M) := mul_le_mul_of_nonneg_right (h1 z) (by positivity)
        _ = _ := by ring
    · have e1 : J (x', z) = 0 := by simp only [hJ]; unfold ex0; rw [dif_neg h, mul_zero]
      rw [e1, norm_zero]; positivity
  have ig : Integrable (fun z : RowVectorSpace 𝕜 m => (1 + ‖z‖) ^ (-(N : ℝ))) (Measure.pi fun _ => μ) :=
    integrable_one_add_norm (by rw [hN]; push_cast; linarith)
  have eJ : ∀ x' z, iLa W k a Φ x' z = J (x', z) := fun x' z => rfl
  constructor
  · intro x'
    refine (ig.const_mul (C1 * K0 * (1 + ‖x'‖) ^ M)).mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact (cJ.comp (continuous_const.prodMk continuous_id) : Continuous fun z => J (x', z)).aestronglyMeasurable
    · rw [eJ]; exact bJ x' z
  · rw [continuous_iff_continuousAt]
    intro x₀
    refine continuousAt_of_dominated (bound := fun z => C1 * K0 * (2 + ‖x₀‖) ^ M * (1 + ‖z‖) ^ (-(N : ℝ))) ?_ ?_ (ig.const_mul _) ?_
    · exact Eventually.of_forall fun x' => (cJ.comp (continuous_const.prodMk continuous_id) : Continuous fun z => J (x', z)).aestronglyMeasurable
    · have : ∀ᶠ x' in 𝓝 x₀, ‖x'‖ < ‖x₀‖ + 1 := (continuous_norm.tendsto x₀).eventually (gt_mem_nhds (by linarith))
      filter_upwards [this] with x' hx'
      refine Eventually.of_forall fun z => ?_
      rw [eJ]
      refine le_trans (bJ x' z) ?_
      have p1 : 0 ≤ (1 + ‖z‖) ^ (-(N : ℝ)) := by positivity
      apply mul_le_mul_of_nonneg_right _ p1
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    · exact Eventually.of_forall fun z => (cJ.comp (continuous_id.prodMk continuous_const) : Continuous fun x' => J (x', z)).continuousAt

end GeneralLinearForms.Proofs₂.FirstRowContinuity
