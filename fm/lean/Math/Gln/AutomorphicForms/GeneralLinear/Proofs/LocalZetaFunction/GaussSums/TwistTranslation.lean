import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GaussSums.DeterminantExpansion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeepTwistGaussSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.EisensteinSums GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral (ball_kl norm_matrix_le_iff_entries)
open GeneralLinearForms.Proofs₂.SupportCuttingStep (add_bd sub_bd)
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (norm_sum_le_adicCompletion₂ ev_add psi_one)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def P (l : Pl k) (t : l.adicCompletion k) (x : Mx n (l.adicCompletion k)) : Prop := ∀ a b, ‖x a b - (1 : Matrix (Fin n) (Fin n) (l.adicCompletion k)) a b‖ ≤ ‖t‖

theorem idele_component_ne_zero_twist (l : Pl k) (N : (Ad k)ˣ) : pv l N.val ≠ 0 := (N.isUnit.map (pv l)).ne_zero

theorem norm_pv_mul_norm_pv_sq_eq_one {T : Finset (Pl k)} {N a : (Ad k)ˣ} {χ} (hD : TwistingDatum T N a χ) (l : Pl k) : ‖pv l a.val‖ * ‖pv l N.val‖ ^ 2 = 1 := by
  have := hD.nm.2 l
  rwa [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, norm_mul, norm_pow] at this

theorem characterTestFunction_val (hb : St_bas) (hp : St_psi) (hc : AdelicGLComponentProperties k 1) {T : Finset (Pl k)} {N a : (Ad k)ˣ} {χ} (hD : TwistingDatum T N a χ) (l : Pl k)
    (hN : ‖pv l N.val‖ < 1) (x : Mx n (l.adicCompletion k)) :
    DetCharacterTestFunction χ l (pv l N.val) x = if P l (pv l N.val) x then conj (psi (ev l (pv l a.val * ∑ i, (x i i - 1)))) else 0 := by
  have t0 := idele_component_ne_zero_twist l N
  by_cases hP : P l (pv l N.val) x
  · have hu := unit_near (hb k) l _ t0 hN x hP
    have mem : hu.unit ∈ PrincipalCongruenceSubgroup₉ l n (pv l N.val) := (ball_kl (hb k) l _ hN hu.unit).1 ((norm_matrix_le_iff_entries _ _ (norm_nonneg _)).2 hP)
    obtain ⟨e, he, h1⟩ := det_exp (hb k) l _ t0 hN.le x hP
    have hdv : (GeneralLinearGroup.det hu.unit).val = (of x).det := by rw [GeneralLinearGroup.val_det_apply, IsUnit.unit_spec]
    have h2 : ‖(GeneralLinearGroup.det hu.unit).val - 1‖ ≤ ‖pv l N.val‖ := by rw [hdv]; exact det_near (hb k) l _ t0 hN.le x hP
    unfold DetCharacterTestFunction
    rw [dif_pos hu, if_pos hP, if_pos mem, determinantExpansion_val_aux (hb k) hc hD l _ hN h2]
    have e2 : pv l a.val * ((GeneralLinearGroup.det hu.unit).val - 1) = pv l a.val * ∑ i, (x i i - 1) + pv l a.val * pv l N.val ^ 2 * e := by
      rw [hdv, h1]; ring
    rw [e2, ev_add, (hp k).1, psi_ev hb hp l (pv l a.val * pv l N.val ^ 2 * e), mul_one, Complex.inv_eq_conj ((hp k).2.1 _)]
    rw [norm_mul, norm_mul, norm_pow, norm_pv_mul_norm_pv_sq_eq_one hD l, one_mul]; exact he
  · unfold DetCharacterTestFunction
    rw [if_neg hP]
    split_ifs with h h2
    · exact absurd h2.2 hP
    · rfl
    · rfl

theorem P_add (l : Pl k) (t : l.adicCompletion k) (x w : Mx n (l.adicCompletion k)) (hw : ∀ a b, ‖w a b‖ ≤ ‖t‖) : P l t (x + w) ↔ P l t x := by
  constructor
  · intro h a b
    have := sub_bd _ _ _ (h a b) (hw a b)
    simp only [Pi.add_apply] at this
    convert this using 2; ring
  · intro h a b
    have := add_bd _ _ _ (h a b) (hw a b)
    simp only [Pi.add_apply]
    convert this using 2; ring

theorem characterTestFunction_add (hb : St_bas) (hp : St_psi) (hc : AdelicGLComponentProperties k 1) {T : Finset (Pl k)} {N a : (Ad k)ˣ} {χ} (hD : TwistingDatum T N a χ) (l : Pl k)
    (hN : ‖pv l N.val‖ < 1) (x w : Mx n (l.adicCompletion k)) (hw : ∀ a b, ‖w a b‖ ≤ ‖pv l N.val‖) :
    DetCharacterTestFunction χ l (pv l N.val) (x + w) = DetCharacterTestFunction χ l (pv l N.val) x * conj (psi (ev l (pv l a.val * ∑ i, w i i))) := by
  rw [characterTestFunction_val hb hp hc hD l hN, characterTestFunction_val hb hp hc hD l hN]
  by_cases hP : P l (pv l N.val) x
  · rw [if_pos hP, if_pos ((P_add l _ x w hw).2 hP), ← map_mul, ← (hp k).1, ← ev_add, ← mul_add, ← Finset.sum_add_distrib]
    congr 5
    funext i
    simp only [Pi.add_apply]; ring
  · rw [if_neg hP, if_neg (fun h => hP ((P_add l _ x w hw).1 h)), zero_mul]

theorem Tch_mem_TsF (hb : St_bas) (hp : St_psi) (hc : AdelicGLComponentProperties k 1) {T : Finset (Pl k)} {N a : (Ad k)ˣ} {χ} (hD : TwistingDatum T N a χ) (l : Pl k)
    [ProperSpace (l.adicCompletion k)] (hN : ‖pv l N.val‖ < 1) : (DetCharacterTestFunction χ l (pv l N.val) : Mx n _ → ℂ) ∈ TsF (l.adicCompletion k) n := by
  have t0 := idele_component_ne_zero_twist l N
  have tp : 0 < ‖pv l N.val‖ := norm_pos_iff.2 t0
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, HasCompactSupport.intro (isCompact_closedBall (of.symm 1) ‖pv l N.val‖) fun x hx => ?_⟩
  · filter_upwards [Metric.closedBall_mem_nhds x (pow_pos tp 2)] with y hy
    have hyx : ∀ a b, ‖(y - x) a b‖ ≤ ‖pv l N.val‖ ^ 2 := (norm_matrix_le_iff_entries _ _ (by positivity)).1 (by rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 hy)
    have e : y = x + (y - x) := by abel
    rw [e, characterTestFunction_add hb hp hc hD l hN x (y - x) fun a b => (hyx a b).trans (by nlinarith), psi_ev hb hp, map_one, mul_one]
    rw [norm_mul, ← norm_pv_mul_norm_pv_sq_eq_one hD l]
    exact mul_le_mul_of_nonneg_left (norm_sum_le_adicCompletion₂ (hb k) l _ _ (by positivity) fun i _ => hyx i i) (norm_nonneg _)
  · rw [characterTestFunction_val hb hp hc hD l hN, if_neg]
    intro h
    exact hx (Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact (norm_matrix_le_iff_entries _ _ (norm_nonneg _)).2 h))

theorem int_tr {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure] {n : ℕ} (m : Mx n K) (H : Mx n K → ℂ) :
    ∫ x, H (x + m) ∂muM μ n n = ∫ x, H x ∂muM μ n n := by
  unfold muM
  have i1 : (Measure.pi fun _ : Fin n => μ).IsAddLeftInvariant := Measure.pi.isAddLeftInvariant _
  have i2 : (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => μ).IsAddLeftInvariant := Measure.pi.isAddLeftInvariant _
  simp only [add_comm _ m]
  exact integral_add_left_eq_self H m

theorem fourier_characterTestFunction_eq_mul_conj (hb : St_bas) (hp : St_psi) (hc : AdelicGLComponentProperties k 1) {T : Finset (Pl k)} {N a : (Ad k)ˣ} {χ} (hD : TwistingDatum T N a χ) (l : Pl k)
    [ProperSpace (l.adicCompletion k)] (μ : Measure (l.adicCompletion k)) [μ.IsAddHaarMeasure] (hN : ‖pv l N.val‖ < 1)
    (w y : Mx n (l.adicCompletion k)) (hw : ∀ a b, ‖w a b‖ ≤ ‖pv l N.val‖) :
    LocalMatrixFourierTransform₂ l μ (DetCharacterTestFunction χ l (pv l N.val)) y = LocalMatrixFourierTransform₂ l μ (DetCharacterTestFunction χ l (pv l N.val)) y * conj (psi (ev l (pv l a.val * ∑ i, w i i + ∑ a, ∑ b, w a b * y a b))) := by
  unfold LocalMatrixFourierTransform₂
  conv_lhs => rw [← int_tr μ w]
  rw [← integral_mul_const]
  congr 1
  funext x
  rw [characterTestFunction_add hb hp hc hD l hN x w hw, ev_add, (hp k).1, map_mul]
  have : ∑ a, ∑ b, (x + w) a b * y a b = ∑ a, ∑ b, x a b * y a b + ∑ a, ∑ b, w a b * y a b := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [this, ev_add, (hp k).1, map_mul]
  ring

end GeneralLinearForms.Proofs₂.DeepTwistGaussSums
