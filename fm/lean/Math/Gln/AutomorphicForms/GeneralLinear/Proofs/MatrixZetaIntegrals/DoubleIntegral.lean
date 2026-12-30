import Gln.AutomorphicForms.GeneralLinear.MatrixZetaIntegrals.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.Round.Help
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Integrability.Measurability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaDoubleIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals

theorem one {c a : ℝ} (c0 : 0 < c) : ∫⁻ x : ℝ, (Set.Icc (0 : ℝ) 1).indicator 1 (a + c * x) = ENNReal.ofReal c⁻¹ := by
  rw [show (fun x => (Set.Icc (0 : ℝ) 1).indicator 1 (a + c * x)) = (Set.Icc (-a / c) ((1 - a) / c)).indicator (1 : ℝ → ℝ≥0∞) from
    funext fun x => by
      simp only [Set.indicator_apply, Set.mem_Icc, div_le_iff₀ c0, le_div_iff₀ c0]
      exact if_congr (by constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith) rfl rfl,
    lintegral_indicator_one measurableSet_Icc, Real.volume_Icc, ← sub_div, sub_neg_eq_add, sub_add_cancel, one_div]

theorem main : AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef4 → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.St_right → ReductionTheory.St_sl → MatrixZetaIntegrals.St_dbl := by
  rintro hl hm hq ho hr hs k _ _ _ n _ n0 rfl
  obtain ⟨c, _, u, -⟩ := hq k n n
  let E : {γ : GL (Fin n) k // IsUnipotentFromRow n γ} ≃ GL (Fin n) k := Equiv.subtypeUnivEquiv fun γ => ((hm k n).z0 γ).2.2.2.2.1
  have : Countable (GL (Fin n) k) := E.symm.injective.countable
  obtain ⟨o1, o2, o3⟩ := (ho k n).lnd
  have ms : MeasurableSet {g : G k n | lnd g ∈ Set.Icc (0 : ℝ) 1} := o1.measurable measurableSet_Icc
  refine ⟨fun A φ φ' mA iA ⟨c1, C, b1⟩ ⟨c2, C', b2⟩ i => ?_, fun K mK iK => ?_⟩
  · obtain ⟨B, hB⟩ := hs k n n0
    have : IsFiniteMeasure ((qm k n n).restrict {g | lnd g ∈ Set.Icc (0 : ℝ) 1}) := (integrable_const_iff_isFiniteMeasure one_ne_zero).1
      (hB 0 1 (fun _ => 1) measurable_const (fun _ _ _ => rfl) (by simp) (by simp)).2.1
    generalize hμ : (qm k n n).restrict {g | lnd g ∈ Set.Icc (0 : ℝ) 1} = μ at this
    let _ : MeasurableSpace (GL (Fin n) k) := ⊤
    have mr : Measurable (rat : GL (Fin n) k → G k n) := measurable_from_top
    let Φ : (G k n × G k n) × GL (Fin n) k → G k n × G k n := fun p => (p.1.1⁻¹ * rat p.2 * p.1.2, p.1.1)
    have mΦ : Measurable Φ := by fun_prop
    have P : MeasurePreserving Φ ((μ.prod (qm k n n)).prod .count) (Measure.haar.prod μ) := ⟨mΦ, Measure.ext_of_lintegral _ fun f mf => by
      have b := mf.fun_comp mΦ
      rw [lintegral_map mf mΦ, lintegral_prod _ b.aemeasurable, lintegral_prod _ b.lintegral_prod_right'.aemeasurable,
        lintegral_prod_symm _ mf.aemeasurable]
      refine lintegral_congr fun h => ?_
      rw [← lintegral_mul_left_eq_self (μ := .haar) _ h⁻¹, u _ (by fun_prop)]
      exact lintegral_congr fun g => (lintegral_count _).trans ((E.tsum_eq _).symm.trans (tsum_congr fun γ => by rw [← mul_assoc]; rfl))⟩
    have I : Integrable (fun p : G k n × G k n => A p.1) (Measure.haar.prod μ) := iA.comp_fst μ
    have m : Measurable fun p : G k n × G k n => A p.1 * (φ (p.2 * p.1) * conj (φ' p.2)) := (mA.comp measurable_fst).mul
      ((c1.measurable.comp (measurable_snd.mul measurable_fst)).mul ((continuous_conj.comp c2).measurable.comp measurable_snd))
    have J : Integrable _ (Measure.haar.prod μ) := (I.norm.mul_const (C * C')).mono' m.aestronglyMeasurable (.of_forall fun p =>
      norm_mul_le_of_le le_rfl (norm_mul_le_of_le (b1 _) ((norm_conj _).trans_le (b2 _))))
    have J' := P.integrable_comp_of_integrable J
    refine ⟨Eq.trans_lt ((lintegral_congr fun p => (lintegral_count _).symm).trans (lintegral_prod _ ((mA.comp measurable_fst).comp
      mΦ).enorm.aemeasurable).symm) (P.integrable_comp_of_integrable I).2, ?_⟩
    rw [show (fun y => A y * TranslatedInnerProduct φ φ' y) = fun y => ∫ h, A y * (φ (h * y) * conj (φ' h)) ∂μ from funext fun y => by
      simp [TranslatedInnerProduct, per, integral_const_mul, hμ, -Set.mem_Icc], ← integral_prod _ J, ← P.map_eq, integral_map mΦ.aemeasurable m.aestronglyMeasurable]
    refine (integral_prod _ J').trans (integral_congr_ae (J'.prod_right_ae.mono fun p a => (integral_countable' a).trans ?_))
    simp [Φ, mul_assoc, i _ _ ((hm k n).z0 _).2.2.2.2.1, ← tsum_mul_right]
  have z0 : (blockScalarDiagonal n (zr k 0) : G k n) = 1 := by
    rw [show zr k 0 = 1 from left_eq_mul.1 (by rw [← (hl k).zr'.2 0, add_zero])]; exact Units.ext (by simp [blockScalarDiagonal])
  have cm : ∀ x (g : G k n), g * blockScalarDiagonal n (zr k x) = blockScalarDiagonal n (zr k x) * g ∧ lnd (g * blockScalarDiagonal n (zr k x)) = lnd g + n * x := fun x g =>
    ⟨Units.ext (by simp [RoundPart1.dia_val]), by rw [o2, (hm _ n).dg.2.2.1, IntegrabilityTorusMajorant.logNormDet_diagonal_eq_sum (hl k) (hm _ n)]; simp [((hl k).zr x).1]⟩
  let χ : ℝ → ℝ≥0∞ := (Set.Icc (0 : ℝ) 1).indicator 1
  have mχ : Measurable χ := measurable_one.indicator measurableSet_Icc
  have ml := o1.measurable
  have N : (0 : ℝ) < n := Nat.cast_pos.2 n0
  have f : ∀ {K : G k n × G k n → ℝ≥0∞}, Measurable K → ENNReal.ofReal (n : ℝ)⁻¹ * ∫⁻ p, K p ∂((qm k n n).restrict
      {g | lnd g ∈ Set.Icc (0 : ℝ) 1}).prod (qm k n n) = ∫⁻ x : ℝ, ∫⁻ h, ∫⁻ g, χ (lnd h) * χ (lnd g + n * x) * K (h, g) ∂qm k n n ∂qm k n n :=
    fun {K} m => by
    rw [lintegral_prod _ m.aemeasurable, ← lintegral_indicator ms, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_lintegral_swap (Measurable.lintegral_prod_right' (f := fun p : (ℝ × G k n) × G k n => χ (lnd p.1.2) *
        χ (lnd p.2 + n * p.1.1) * K (p.1.2, p.2)) (by fun_prop)).aemeasurable]
    refine lintegral_congr fun h => ?_
    rw [lintegral_lintegral_swap (by fun_prop), lintegral_congr fun g => by
      rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop), one N], lintegral_const_mul _ (by fun_prop)]
    by_cases e : lnd h ∈ Set.Icc (0 : ℝ) 1 <;> simp [χ, e, -Set.mem_Icc]
  refine (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 (inv_pos.2 N)).ne' ENNReal.ofReal_ne_top).1 ?_
  rw [f mK, f (mK.fun_comp measurable_swap), ← lintegral_neg_eq_self]
  refine lintegral_congr fun x => ?_
  have i1 := fun γ h g => iK γ 1 0 h g
  have i2 := fun γ h g => iK 1 γ 0 h g
  have i3 := iK 1 1 x
  simp only [z0, map_one, one_mul] at i1 i2 i3
  rw [← (hr k n n _ (Measurable.lintegral_prod_right' (f := fun p : G k n × G k n => χ (lnd p.1) * χ (lnd p.2 + n * -x) * K p)
    (by fun_prop)) fun γ h _ => by simp only [o2, o3, zero_add, i1]).1 (blockScalarDiagonal n (zr k x)), lintegral_lintegral_swap (f := fun h g =>
      χ (lnd h) * χ (lnd g + n * x) * K (h, g).swap) (by fun_prop)]
  refine lintegral_congr fun h => ?_
  rw [← (hr k n n _ (by fun_prop) fun γ g _ => by simp only [o2, o3, zero_add, i2]).1 (blockScalarDiagonal n (zr k x))]
  simp only [(cm x _).2, mul_neg, add_neg_cancel_right, Prod.swap_prod_mk, mul_comm (χ (lnd _))]
  simp only [(cm x _).1, i3]

end GeneralLinearForms.Proofs₂.MatrixZetaDoubleIntegral
