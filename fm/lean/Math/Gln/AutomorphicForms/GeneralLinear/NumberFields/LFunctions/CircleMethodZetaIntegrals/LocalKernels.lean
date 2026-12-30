import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LocalZetaCoefficients

noncomputable section
namespace GeneralLinearForms.Arcs.LocalZetaIntegralTheory
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Matrix Filter Topology GeneralLinearForms.Main.Top
open MeasureTheory hiding integral
open GeneralLinearForms.LocalZetaFunction (eulerPolynomial₃ PrincipalCongruenceSubgroup₉ HasLevelAlong IsCongruenceBiInvariant LocalMatrixIntegral restrictToDetValuation qe ConjTransposeFourierTransform LocalMatrixFourierTransform₂ TA tc Rep LevelPartOfTranslateSpan)
open GeneralLinearForms.GodementJacquet (LocalGodementJacquetZeta TsF ex0 muM)
open RamanujanSelberg (finitePlaceEmbedding)

open scoped Classical ENNReal ComplexConjugate
variable {E : Type} [Field E] [NumberField E] {r : ℕ} {v : Place E}

theorem intAt_eq_linearCombination (H : St_haar E) {y : LocalGeneralLinear₂ r v → ℂ} (h : IsStep y) {t : Loc v} (ht : t ≠ 0) : ∃ m : LocalGeneralLinear₂ r v →₀ ℂ, ∀ F : LocalGeneralLinear₂ r v → ℂ,
    (∀ κ ∈ PrincipalCongruenceSubgroup₉ v r t, ∀ x, F (x * κ) = F x) → (intAt fun x => y x * F x) = Finsupp.linearCombination ℂ F m := by
  have := (H.haar r v).1
  set U := Subgroup.closure (PrincipalCongruenceSubgroup₉ v r t)
  have hU : IsOpen (U : Set (LocalGeneralLinear₂ r v)) := by
    have := GeneralLinearForms.Proofs₂.LocalIntegralSeriesExpansion.ljC adelic_analysis_basis_statement adelicAnalysis_aux_three_holds v r t (fun x => if x ∈ U then 1 else 0) ht (fun κ hκ g => by
      simp only [MonoidHom.id_apply, U.mul_mem_cancel_right (Subgroup.subset_closure hκ)]) {1}
    convert this using 1
    ext x; simp
  have := QuotientGroup.discreteTopology hU
  have hT : ((QuotientGroup.mk : _ → LocalGeneralLinear₂ r v ⧸ U) '' tsupport y).Finite := (h.2.isCompact.image QuotientGroup.continuous_mk).finite_of_discrete
  have hm : ∀ c : LocalGeneralLinear₂ r v ⧸ U, MeasurableSet (QuotientGroup.mk ⁻¹' {c} : Set (LocalGeneralLinear₂ r v)) := fun c =>
    ((isOpen_discrete _).preimage QuotientGroup.continuous_mk).measurableSet
  have iy : Integrable y (muAt r v) := h.1.continuous.integrable_of_hasCompactSupport h.2
  refine ⟨∑ c ∈ hT.toFinset, Finsupp.single c.out (∫ x, (QuotientGroup.mk ⁻¹' {c} : Set (LocalGeneralLinear₂ r v)).indicator y x ∂muAt r v), fun F hF => ?_⟩
  have hF' : ∀ κ ∈ U, ∀ x, F (x * κ) = F x := fun κ hκ => by
    refine Subgroup.closure_induction (p := fun κ _ => ∀ x, F (x * κ) = F x) hF (by simp) (fun a b _ _ ha hb x => by rw [← mul_assoc, hb, ha]) (fun a _ ha x => ?_) hκ
    rw [← ha, inv_mul_cancel_right]
  simp only [map_sum, Finsupp.linearCombination_single, smul_eq_mul, ← integral_mul_const]
  rw [H.int, ← integral_finset_sum _ fun c _ => (iy.indicator (hm c)).mul_const _]
  congr 1; funext x
  rw [Finset.sum_eq_single (x : LocalGeneralLinear₂ r v ⧸ U)]
  · obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul U x
    rw [Set.indicator_of_mem (by rfl), hκ, hF' _ κ.2]
  · intro c _ hc
    rw [Set.indicator_of_notMem (s := QuotientGroup.mk ⁻¹' {c}) (fun e => hc (Eq.symm e)), zero_mul]
  · intro hx
    rw [Set.indicator_of_mem (by rfl), image_eq_zero_of_notMem_tsupport fun h2 => hx (hT.mem_toFinset.2 ⟨x, h2, rfl⟩), zero_mul]

theorem int_inv (H : St_haar E) (y F : LocalGeneralLinear₂ r v → ℂ) : (intAt fun x => y x * F x⁻¹) = intAt fun x => y x⁻¹ * F x := by
  have := (H.haar r v).2.2.1
  rw [H.int, H.int, ← integral_inv_eq_self]
  simp only [inv_inv]

theorem int_left (H : St_haar E) {y : LocalGeneralLinear₂ r v → ℂ} (F : LocalGeneralLinear₂ r v → ℂ) {κ : LocalGeneralLinear₂ r v} (h : ∀ x, y (κ * x) = y x) :
    (intAt fun x => y x * F (κ * x)) = intAt fun x => y x * F x := by
  have := (H.haar r v).1
  rw [H.int, H.int, ← integral_mul_left_eq_self (fun x => y x * F x) κ]
  simp only [h]

theorem int_conj (H : St_haar E) (F : LocalGeneralLinear₂ r v → ℂ) : conj (intAt F) = intAt fun x => conj (F x) := by
  rw [H.int, H.int, integral_conj]

theorem uk_biinvariant {Ψ : Mv r v → ℂ} {t : Loc v} (h : IsCongruenceBiInvariant v t Ψ) (e : ℤ) {κ : LocalGeneralLinear₂ r v} (hκ : κ ∈ PrincipalCongruenceSubgroup₉ v r t) (x : LocalGeneralLinear₂ r v) :
    uk Ψ e (κ * x) = uk Ψ e x ∧ uk Ψ e (x * κ) = uk Ψ e x := by
  have h1 : ‖κ.1.det‖ = 1 := by
    have := (((adelic_analysis_basis_statement E).nrm v κ.1.det).2.1 0).1 (GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm.valued_det_of_mem_maximalCompact hκ.1)
    simpa using this
  have h2 := h κ hκ (of.symm x.1)
  simp only [uk, ord_iff' (det_ne _)]
  simp only [Units.val_mul, det_mul, norm_mul, h1, one_mul, mul_one]
  exact ⟨by rw [← h2.1]; rfl, by rw [← h2.2]; rfl⟩

theorem normalizedZetaCoeff_biinvariant (β : Multiset ℂ) {Ψ : Mv r v → ℂ} {t : Loc v} (h : IsCongruenceBiInvariant v t Ψ) (e : ℤ) {κ : LocalGeneralLinear₂ r v} (hκ : κ ∈ PrincipalCongruenceSubgroup₉ v r t) (x : LocalGeneralLinear₂ r v) :
    yk β Ψ e (κ * x) = yk β Ψ e x ∧ yk β Ψ e (x * κ) = yk β Ψ e x := by
  simp only [yk, uk_biinvariant h _ hκ, and_self]

theorem conj_yk_conj (β : Multiset ℂ) (Ψ : Mv r v → ℂ) (e : ℤ) (x : LocalGeneralLinear₂ r v) : conj (yk β (fun z => conj (Ψ z)) e x) = yk (β.map conj) Ψ e x := by
  simp only [yk, map_sum, Multiset.card_map, coeff_conj, _root_.map_mul, uk]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

def mu (v : Place E) : Measure (v.adicCompletion E) := (volume : @Measure (Loc v) MeasureSpace.toMeasurableSpace)
instance : (mu v).IsAddHaarMeasure := instIsAddHaarMeasureAdicCompletionRingOfIntegersVolume
def vW (r : ℕ) (v : Place E) : ℝ := volume.real {x : Mv r v | ‖x‖ ≤ 1 ∧ ‖(of x).det‖ = 1}

theorem vW_ne_zero (H : St_haar E) : (vW r v : ℂ) ≠ 0 := by
  intro h
  have h0 : vW r v = 0 := by exact_mod_cast h
  have := H.int r v ((toMeasurable (muAt r v) (maximalCompact r v)).indicator fun _ => (1 : ℂ))
  rw [integral_indicator_const _ (measurableSet_toMeasurable _ _), intAt, ← vW, h0, Measure.real, measure_toMeasurable, H.one, _root_.inv_zero, zero_smul] at this
  simp at this

theorem int_mat (H : St_haar E) (F : LocalGeneralLinear₂ r v → ℂ) (A : Mv r v → ℂ) :
    ∫ x, ex0 F x * A x ∂muM (mu v) r r = vW r v * intAt fun x => A (of.symm x.1) * (‖x.1.det‖ ^ r : ℝ) * F x := by
  rw [intAt, ← vW, Complex.real_smul, Complex.ofReal_inv, mul_inv_cancel_left₀ (vW_ne_zero H)]
  refine congrArg (MeasureTheory.integral (volume : Measure (Mv r v))) (funext fun x => ?_)
  unfold ex0
  split_ifs with h
  · have : ((‖(of x).det‖ ^ r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero _ (norm_ne_zero_iff.2 (det_ne h.unit))
    rw [Complex.real_smul, Complex.ofReal_inv, h.unit_spec]
    field_simp
    rfl
  · simp

theorem npow_eq (x : LocalGeneralLinear₂ r v) (a : ℝ) : ((‖x.1.det‖ ^ a : ℝ) : ℂ) = Complex.exp (-ordAt x.1.det * Real.log (pnorm v) * a) := by
  rw [Real.rpow_def_of_pos (norm_pos_iff.2 (det_ne x)), norm_det, Real.log_zpow]; push_cast; rfl

theorem integralOperator_restrictToDetValuation_eq (H : St_haar E) (Ψ : Mv r v → ℂ) (e : ℤ) (Φ : GA r E → ℂ) (g : GA r E) :
    LocalMatrixIntegral (mu v) (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) Φ g = vW r v * qe v r 0 (-e) * intAt fun x => uk Ψ e x * Φ (g * matrixAt v x) := by
  rw [LocalMatrixIntegral, int_mat H, mul_assoc, H.int, H.int, ← integral_const_mul (qe v r 0 (-e))]
  congr 2; funext x
  unfold restrictToDetValuation uk
  simp only [Equiv.apply_symm_apply, ← ord_iff (det_ne x)]
  split_ifs with h
  · rw [← Real.rpow_natCast, npow_eq, npow_eq, h, qe, jFin_eq]
    have : Complex.exp (-e * Real.log (pnorm v) * (r : ℝ)) = Complex.exp (-(0 - ((r : ℂ) + 1) / 2) * (-e : ℤ) * Real.log (RamanujanSelberg.q v)) *
        Complex.exp (-e * Real.log (pnorm v) * (((r : ℝ) - 1) / 2 : ℝ)) := by
      rw [← Complex.exp_add, show RamanujanSelberg.q v = pnorm v from rfl]; congr 1; push_cast; ring
    rw [this]; ring
  · simp

theorem normNegPow_zpow_eq_exp (s : ℂ) (e : ℤ) : GeneralLinearForms.SatakeSystemBackground.qs v s ^ e = Complex.exp (-s * e * Real.log (pnorm v)) := by
  have hq : (0 : ℝ) < pnorm v := by linarith [q_two v]
  rw [GeneralLinearForms.SatakeSystemBackground.qs, show RamanujanSelberg.q v = pnorm v from rfl, Complex.cpow_def_of_ne_zero (by exact_mod_cast hq.ne'), ← Complex.exp_int_mul, Complex.ofReal_log hq.le]
  congr 1; ring

theorem residuePower_mul_residuePower_neg (s : ℂ) (e : ℤ) : qe v r s e * qe v r 0 (-e) = GeneralLinearForms.SatakeSystemBackground.qs v s ^ e := by
  rw [normNegPow_zpow_eq_exp, qe, qe, ← Complex.exp_add, show RamanujanSelberg.q v = pnorm v from rfl]; congr 1; push_cast; ring

theorem zetaIntegral_eq_mul_localZeta (H : St_haar E) (Ψ : Mv r v → ℂ) (s : ℂ) (Φ : GA r E → ℂ) (g : GA r E) :
    LocalGodementJacquetZeta (mu v) (finitePlaceEmbedding v) Ψ Φ s g = vW r v * zl 1 Ψ (GeneralLinearForms.SatakeSystemBackground.qs v s) Φ g := by
  have := int_mat H (fun y => Φ (g * finitePlaceEmbedding v y)) fun x => Ψ x * Complex.exp ((s - (r + 1) / 2) * Real.log ‖(of x).det‖)
  simp only [← mul_assoc] at this
  refine this.trans ?_
  unfold zl
  congr 2; funext x
  rw [zpow_one, jFin_eq, ← Real.rpow_natCast, npow_eq, npow_eq, normNegPow_zpow_eq_exp, Equiv.apply_symm_apply, norm_det, Real.log_zpow]
  simp only [mul_assoc (Ψ _), ← Complex.exp_add]
  congr 3; push_cast; ring

theorem localZetaOperator_eq_kernel_integral (H : St_haar E) (β : Multiset ℂ) {Ψ : Mv r v → ℂ} (h : IsStep Ψ) (e : ℤ) {Φ : GA r E → ℂ} (hΦ : Continuous Φ) (g : GA r E) :
    TA v (mu v) β Ψ e Φ g = vW r v * qe v r 0 (-e) * intAt fun x => yk β Ψ e x * Φ (g * matrixAt v x) := by
  rw [intAt_normalizedZetaCoeff_eq_sum H β h e (F := fun x => Φ (g * matrixAt v x)) (hΦ.comp' (continuous_const.mul continuous_matrixAt)), TA, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, integralOperator_restrictToDetValuation_eq H, smul_eq_mul]
  have : qe v r 0 (-e) = qe v r 0 (-(i : ℤ)) * qe v r 0 (-(e - i)) := by
    rw [qe, qe, qe, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [this]; ring

theorem fb_eq (Ψ : Mv r v → ℂ) : ConjTransposeFourierTransform v (mu v) Ψ = fun y => conj (ft Ψ y) := by
  funext y
  refine congrArg conj (congrArg (MeasureTheory.integral (volume : Measure (Mv r v))) (funext fun x => ?_))
  rw [psi_eq, map_neg, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rfl

theorem normNegPow_ne_zero_and_norm_mul_le_one {s : ℂ} (hs : (r : ℝ) < s.re) : GeneralLinearForms.SatakeSystemBackground.qs v s ≠ 0 ∧ ‖GeneralLinearForms.SatakeSystemBackground.qs v s‖ * (pnorm v : ℝ) ^ r ≤ 1 := by
  have hq : (1 : ℝ) < pnorm v := by linarith [q_two v]
  have hq0 : (0 : ℝ) < pnorm v := by linarith
  have e : ‖GeneralLinearForms.SatakeSystemBackground.qs v s‖ = (pnorm v : ℝ) ^ (-s.re) := Complex.norm_cpow_eq_rpow_re_of_pos hq0 _
  refine ⟨norm_ne_zero_iff.1 (by rw [e]; positivity), ?_⟩
  rw [e, ← Real.rpow_natCast, ← Real.rpow_add hq0]
  exact Real.rpow_le_one_of_one_le_of_nonpos hq.le (by linarith)

theorem infinite_image_normNegPow (σ : ℝ) : (GeneralLinearForms.SatakeSystemBackground.qs v '' {s | σ < s.re}).Infinite := by
  have hq : (1 : ℝ) < pnorm v := by linarith [q_two v]
  have hq0 : (0 : ℝ) < pnorm v := by linarith
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => GeneralLinearForms.SatakeSystemBackground.qs v ((σ + 1 + m : ℝ) : ℂ)) (fun a b hab => ?_) fun m => ⟨_, ?_, rfl⟩
  · have e : ∀ s, ‖GeneralLinearForms.SatakeSystemBackground.qs v s‖ = (pnorm v : ℝ) ^ (-s.re) := fun s => Complex.norm_cpow_eq_rpow_re_of_pos hq0 _
    have h1 := congrArg norm hab
    simp only [e, Complex.ofReal_re] at h1
    have := (Real.rpow_right_inj hq0 hq.ne').1 h1
    exact_mod_cast (by linarith : (a : ℝ) = b)
  · show σ < (σ + 1 + m : ℝ)
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith

end GeneralLinearForms.Arcs.LocalZetaIntegralTheory
