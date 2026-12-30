import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.RowReduction.ExtensionByZero

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.LastRowContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.PartialFourierIntegrability GeneralLinearForms.Proofs₂.L_j35

theorem main : ModulusCharacterKernelRules → ArchimedeanRankinSelberg.St_lin → PiSchwartzFourierInversion → St_d0 → RightIntegrandIntegrable := by
  intro _ hlin hfi hd0 𝕜 _ _ _ μ hSD m c W k hW hk a Φ
  have hμ := hSD.1
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨Φ', hΦ', -⟩ := hfi 𝕜 μ hSD (Fin (m + 1)) Φ
  set N : ℕ := Module.finrank ℝ (RowVectorSpace 𝕜 m) + 1 with hN
  obtain ⟨M, C0, h0⟩ := hd0 𝕜 m c W hW N
  obtain ⟨C1, h1⟩ := dec Φ' M
  set ρ : ℝ := (m : ℝ) / 2 - (m + 1) with hρ
  set vv : GL (Fin (m + 1)) 𝕜 → RowVectorSpace 𝕜 m := fun x i => x⁻¹.val i 0 with hvv
  set xx : GL (Fin (m + 1)) 𝕜 → Fr 𝕜 m := fun x i => x.val i.castSucc with hxx
  have SFe : ∀ x, RowFourierIntegral μ Φ x = (((md (dt x).val)⁻¹ : ℝ) : ℂ) * Φ' (vv x) := fun x => by rw [schwartzSection_eq_modulus_inv_mul_integral hlin μ hμ Φ x, hΦ']
  set F : GL (Fin (m + 1)) 𝕜 → ℂ := fun x => W x * k (a * dt x) * (md (dt x).val ^ ρ : ℝ) * RowFourierIntegral μ Φ x with hF
  have cF : Continuous F := by
    have : F = fun x => W x * k (a * dt x) * (md (dt x).val ^ ρ : ℝ) * ((((md (dt x).val)⁻¹ : ℝ) : ℂ) * Φ' (vv x)) := by
      funext x; simp only [hF, SFe]
    rw [this]
    refine ((hW.1.mul (hk.1.comp (continuous_const.mul GeneralLinearForms.Proofs₂.HaarGroupIntegrability.continuous_detUnit₄))).mul (GeneralLinearForms.Proofs₂.HaarGroupIntegrability.cmr ρ)).mul ((continuous_ofReal.comp ?_).mul ?_)
    · exact GeneralLinearForms.Proofs₂.HaarGroupIntegrability.cm.inv₀ fun x => (GeneralLinearForms.Proofs₂.HaarGroupIntegrability.m_pos x).ne'
    · exact Φ'.continuous.comp (continuous_pi fun i => c_inv i 0)
  have bd : ∀ j : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ x : GL (Fin (m + 1)) 𝕜, ‖F x‖ * (1 + ‖x.val (Fin.last m)‖) ^ N ≤ K * (1 + ‖xx x‖) ^ M * md (dt x).val ^ j := by
    intro j
    set e : ℝ := ρ - 1 - (j : ℝ) with he
    obtain ⟨Ca, ha⟩ := hk.2 (-e - M)
    obtain ⟨Cb, hb⟩ := hk.2 (-e + M)
    have pa : 0 ≤ md a.val := by unfold md; positivity
    refine ⟨|C0 * C1 * (2 ^ M * (Ca * md a.val ^ (-e - (M : ℝ)) + Cb * md a.val ^ (-e + (M : ℝ))))|, abs_nonneg _, fun x => ?_⟩
    set d := md (dt x).val with hd
    have pd : 0 < d := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.m_pos x
    have mm : md (a * dt x).val = md a.val * d := by rw [hd]; unfold md; rw [Units.val_mul, norm_mul, mul_pow]
    have ha' : ‖k (a * dt x)‖ ≤ Ca * md a.val ^ (-e - (M : ℝ)) * d ^ (-e - (M : ℝ)) := by
      have := ha (a * dt x); rw [mm, Real.mul_rpow pa pd.le] at this; linarith
    have hb' : ‖k (a * dt x)‖ ≤ Cb * md a.val ^ (-e + (M : ℝ)) * d ^ (-e + (M : ℝ)) := by
      have := hb (a * dt x); rw [mm, Real.mul_rpow pa pd.le] at this; linarith
    have g0 := h0 1 x 1 le_rfl bn1
    rw [mul_one, one_mul] at g0
    have g2 := kb (κ := ‖k (a * dt x)‖) (e := e) (M := M) (norm_nonneg _) pd ha' hb'
    have g3 := mul_mul_mul_pow_le_of_three_bounds (w := ‖W x‖) (p := ‖Φ' (vv x)‖) (T := ‖k (a * dt x)‖ * d ^ e) (L := 1 + ‖x.val (Fin.last m)‖) (A := 1 + ‖xx x‖) (B := 1 + ‖vv x‖)
      (S := d + d⁻¹) (N := N) (M := M) (norm_nonneg _) (norm_nonneg _) (by positivity) (by linarith [norm_nonneg (x.val (Fin.last m))])
      (by linarith [norm_nonneg (xx x)]) (by linarith [norm_nonneg (vv x)]) (by positivity) g0 (h1 (vv x)) g2
    have ee : d ^ e * d ^ j = d ^ ρ * d⁻¹ := by
      rw [he, Real.rpow_sub pd, Real.rpow_sub pd, Real.rpow_one, Real.rpow_natCast]; field_simp
    have nF : ‖F x‖ = ‖W x‖ * (‖k (a * dt x)‖ * d ^ e) * ‖Φ' (vv x)‖ * d ^ j := by
      simp only [hF, SFe, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (Real.rpow_pos_of_pos pd ρ), abs_of_pos (inv_pos.2 pd)]
      calc ‖W x‖ * ‖k (a * dt x)‖ * d ^ ρ * (d⁻¹ * ‖Φ' (vv x)‖) = ‖W x‖ * ‖k (a * dt x)‖ * (d ^ ρ * d⁻¹) * ‖Φ' (vv x)‖ := by ring
        _ = _ := by rw [← ee]; ring
    rw [nF]
    have pj : 0 ≤ d ^ j := by positivity
    have pA : 0 ≤ (1 + ‖xx x‖) ^ M := by positivity
    calc ‖W x‖ * (‖k (a * dt x)‖ * d ^ e) * ‖Φ' (vv x)‖ * d ^ j * (1 + ‖x.val (Fin.last m)‖) ^ N
        = (‖W x‖ * (‖k (a * dt x)‖ * d ^ e) * ‖Φ' (vv x)‖ * (1 + ‖x.val (Fin.last m)‖) ^ N) * d ^ j := by ring
      _ ≤ (C0 * C1 * (2 ^ M * (Ca * md a.val ^ (-e - (M : ℝ)) + Cb * md a.val ^ (-e + (M : ℝ)))) * (1 + ‖xx x‖) ^ M) * d ^ j := mul_le_mul_of_nonneg_right g3 pj
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ pj
        exact mul_le_mul_of_nonneg_right (le_abs_self _) pA
  obtain ⟨K0, k0, b0⟩ := bd 0
  obtain ⟨K1, k1, b1⟩ := bd 1
  have cE : Continuous (ex0 F) := by
    refine continuous_extendByZero_of_norm_le F cF (fun y => K1 * (1 + ‖fun i : Fin m => y i.castSucc‖) ^ M) ?_ fun x => ?_
    · refine continuous_const.mul ((continuous_const.add (continuous_norm.comp ?_)).pow _)
      exact continuous_pi fun i => continuous_apply _
    · have h := b1 x
      rw [pow_one] at h
      refine le_trans ?_ h
      have : 1 ≤ (1 + ‖x.val (Fin.last m)‖) ^ N := one_le_pow₀ (by linarith [norm_nonneg (x.val (Fin.last m))])
      nlinarith [norm_nonneg (F x)]
  set J : Fr 𝕜 m × RowVectorSpace 𝕜 m → ℂ := fun p => ex0 F (Fin.snoc (α := fun _ => Fin (m + 1) → 𝕜) p.1 p.2 : Mx (m + 1) 𝕜) with hJ
  have cJ : Continuous J := cE.comp c_snoc
  have bJ : ∀ x' z, ‖J (x', z)‖ ≤ K0 * (1 + ‖x'‖) ^ M * (1 + ‖z‖) ^ (-(N : ℝ)) := by
    intro x' z
    have p1 : 0 < 1 + ‖z‖ := by positivity
    by_cases h : IsUnit (of (Fin.snoc (α := fun _ => Fin (m + 1) → 𝕜) x' z : Mx (m + 1) 𝕜))
    · have e1 : J (x', z) = F h.unit := by simp only [hJ]; unfold ex0; rw [dif_pos h]
      have g := b0 h.unit
      have e2 : h.unit.val (Fin.last m) = z := by
        show (Fin.snoc (α := fun _ => Fin (m + 1) → 𝕜) x' z : Mx (m + 1) 𝕜) (Fin.last m) = z
        simp
      have e3 : xx h.unit = x' := by
        funext i
        show (Fin.snoc (α := fun _ => Fin (m + 1) → 𝕜) x' z : Mx (m + 1) 𝕜) i.castSucc = x' i
        simp
      rw [e2, e3, pow_zero, mul_one] at g
      rw [e1, Real.rpow_neg p1.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact g
    · have e1 : J (x', z) = 0 := by simp only [hJ]; unfold ex0; rw [dif_neg h]
      rw [e1, norm_zero]; positivity
  have ig : Integrable (fun z : RowVectorSpace 𝕜 m => (1 + ‖z‖) ^ (-(N : ℝ))) (Measure.pi fun _ => μ) :=
    integrable_one_add_norm (by rw [hN]; push_cast; linarith)
  have eJ : ∀ x' z, inductiveIdentityIntegrand μ W k a Φ x' z = J (x', z) := fun x' z => rfl
  constructor
  · intro x'
    refine (ig.const_mul (K0 * (1 + ‖x'‖) ^ M)).mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact (cJ.comp (continuous_const.prodMk continuous_id) : Continuous fun z => J (x', z)).aestronglyMeasurable
    · rw [eJ]; exact bJ x' z
  · rw [continuous_iff_continuousAt]
    intro x₀
    refine continuousAt_of_dominated (bound := fun z => K0 * (2 + ‖x₀‖) ^ M * (1 + ‖z‖) ^ (-(N : ℝ))) ?_ ?_ (ig.const_mul _) ?_
    · exact Eventually.of_forall fun x' => (cJ.comp (continuous_const.prodMk continuous_id) : Continuous fun z => J (x', z)).aestronglyMeasurable
    · have : ∀ᶠ x' in 𝓝 x₀, ‖x'‖ < ‖x₀‖ + 1 := (continuous_norm.tendsto x₀).eventually (gt_mem_nhds (by linarith))
      filter_upwards [this] with x' hx'
      refine Eventually.of_forall fun z => ?_
      rw [eJ]
      refine le_trans (bJ x' z) ?_
      have p1 : 0 ≤ (1 + ‖z‖) ^ (-(N : ℝ)) := by positivity
      apply mul_le_mul_of_nonneg_right _ p1
      apply mul_le_mul_of_nonneg_left _ k0
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    · exact Eventually.of_forall fun z => (cJ.comp (continuous_id.prodMk continuous_const) : Continuous fun x' => J (x', z)).continuousAt

end GeneralLinearForms.Proofs₂.LastRowContinuity
