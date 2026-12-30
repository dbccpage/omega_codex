import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.Steps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms.Ops
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.GodementJacquet (Mx TsF ex0 muM)
open GeneralLinearForms.LocalZetaFunction (LocalMatrixIntegral restrictToDetValuation TA ConjTransposeFourierTransform IsSimpleVector HasLevelAlong HasScalarZetaCoefficients Rep aJ Chr eulerPolynomial₃ qe)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR TruncatedCornerCharacter)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)
open GeneralLinearForms.Proofs₂.LocalZetaFiniteSum (small ginv cut_eq unit_of det_le inv_le)
open GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral (norm_matrix_le_iff_entries)
open GeneralLinearForms.GodementJacquet.FinitePlaceTestFunctionBounds (isLocallyConstant_and_hasCompactSupport_of_ul)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m n : ℕ} {H : Type} [Group H]

instance : ProperSpace (kv v) := (s_GodementJacquet_St_lcF k v).1
instance : IsUltrametricDist (kv v) := .isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => (((adelic_analysis_basis_statement k).nrm v x).2.2 y).2
theorem q1 (v : Pl k) : 1 < q v := by linarith [(numberFieldPlaces_residueCard_holds k).1 v]

theorem integ (μ : Measure (kv v)) [μ.IsAddHaarMeasure] {t : kv v} (t0 : t ≠ 0) (e : ℤ) {Ψ : Mx n (kv v) → ℂ} (hΨ : Ψ ∈ TsF (kv v) n)
    {j : GL (Fin n) (kv v) →* H} {Φ : H → ℂ} (hΦ : HasLevelAlong v j t Φ) (g : H) : Integrable (fun x => ex0 (fun y => Φ (g * j y)) x * restrictToDetValuation e Ψ x) (muM μ n n) := by
  have fm : IsFiniteMeasureOnCompacts (muM μ n n) := by unfold muM; infer_instance
  have hb := adelic_analysis_basis_statement
  obtain ⟨t', t0', ht', htt⟩ := small hb numberFieldPlaces_residueCard_holds t t0
  obtain ⟨δ₀, R, hδ₀, hR, u1, u2⟩ := GeneralLinearForms.GodementJacquet.FinitePlaceLocalConstancy.uniform_local_constancy Ψ hΨ.1 hΨ.2
  have q0 := one_pos.trans (q1 v)
  have hρ : 0 < q v ^ (-e) := zpow_pos q0 _
  have tp : 0 < ‖t'‖ := norm_pos_iff.2 t0'
  obtain ⟨δ, hδ, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧ (q v ^ (-e))⁻¹ * max R 1 ^ n * δ ≤ ‖t'‖ := by
    refine ⟨min (δ₀ / 2) (‖t'‖ * q v ^ (-e) / max R 1 ^ n), by positivity, (min_le_left _ _).trans_lt (by linarith), ?_⟩
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
  have h : IsLocallyConstant _ ∧ HasCompactSupport fun x => ex0 (fun y => Φ (g * j y)) x * restrictToDetValuation e Ψ x :=
    isLocallyConstant_and_hasCompactSupport_of_ul ⟨⟨δ, hδ, fun x x' h => by
      simpa using ginv (hb k) t t' t0' ht' htt e q0 Ψ _ δ (le_max_right _ _) hδ.le d2 (fun x w hw => u1 _ _ (by rw [add_sub_cancel_left]; exact hw.trans_lt d1))
        (fun x hx => (u2 x hx).trans (le_max_left _ _)) j Φ hΦ g x' (x - x') (dist_eq_norm x x' ▸ h.le)⟩,
      R, hR, fun x hx => u2 x fun h0 => hx (by simp [restrictToDetValuation, h0])⟩
  exact h.1.continuous.integrable_of_hasCompactSupport h.2

theorem integral_cutD_smul_add (μ : Measure (kv v)) [μ.IsAddHaarMeasure] {t : kv v} (t0 : t ≠ 0) (e : ℤ) {Ψ Ψ' : Mx n (kv v) → ℂ} (hΨ : Ψ ∈ TsF (kv v) n) (hΨ' : Ψ' ∈ TsF (kv v) n)
    {j : GL (Fin n) (kv v) →* H} {Φ : H → ℂ} (hΦ : HasLevelAlong v j t Φ) (b : ℂ) : LocalMatrixIntegral μ j (restrictToDetValuation e (b • Ψ + Ψ')) Φ = b • LocalMatrixIntegral μ j (restrictToDetValuation e Ψ) Φ + LocalMatrixIntegral μ j (restrictToDetValuation e Ψ') Φ := by
  funext g
  simp only [LocalMatrixIntegral, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul, ← integral_add ((integ μ t0 e hΨ hΦ g).const_mul b) (integ μ t0 e hΨ' hΦ g)]
  congr 1; funext x
  simp only [restrictToDetValuation, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

def hL (g : GL (Fin n) (kv v)) : Mx n (kv v) ≃ₜ Mx n (kv v) where
  toFun x := of.symm (g.val * of x)
  invFun x := of.symm (g⁻¹.val * of x)
  left_inv x := by simp only [Equiv.apply_symm_apply, Units.inv_mul_cancel_left, Equiv.symm_apply_apply]
  right_inv x := by simp only [Equiv.apply_symm_apply, Units.mul_inv_cancel_left, Equiv.symm_apply_apply]
  continuous_toFun := continuous_const.matrix_mul (B := fun x : Mx n (kv v) => of x) continuous_id'
  continuous_invFun := continuous_const.matrix_mul (B := fun x : Mx n (kv v) => of x) continuous_id'
def hR (g : GL (Fin n) (kv v)) : Mx n (kv v) ≃ₜ Mx n (kv v) where
  toFun x := of.symm (of x * g.val)
  invFun x := of.symm (of x * g⁻¹.val)
  left_inv x := by simp only [Equiv.apply_symm_apply, Units.mul_inv_cancel_right, Equiv.symm_apply_apply]
  right_inv x := by simp only [Equiv.apply_symm_apply, Units.inv_mul_cancel_right, Equiv.symm_apply_apply]
  continuous_toFun := Continuous.matrix_mul (A := fun x : Mx n (kv v) => of x) continuous_id' continuous_const
  continuous_invFun := Continuous.matrix_mul (A := fun x : Mx n (kv v) => of x) continuous_id' continuous_const

theorem comp_homeomorph_mem_testFunctions {Ψ : Mx n (kv v) → ℂ} (hΨ : Ψ ∈ TsF (kv v) n) (T : Mx n (kv v) ≃ₜ Mx n (kv v)) : Ψ ∘ T ∈ TsF (kv v) n :=
  ⟨hΨ.1.comp_continuous T.continuous, hΨ.2.comp_homeomorph T⟩

theorem det_val_ne_zero (g : GL (Fin n) (kv v)) : g.val.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
theorem valuation_eq_exp_neg_order₂ {x : kv v} (hx : x ≠ 0) : Valued.v x = WithZero.exp (-od x) := by
  rw [od, neg_neg, WithZero.exp_log (by simpa using hx)]
theorem norm_eq_zpow_neg_order₂ {x : kv v} (hx : x ≠ 0) : ‖x‖ = q v ^ (-od x) := (((adelic_analysis_basis_statement k).nrm v x).2.1 _).1 (valuation_eq_exp_neg_order₂ hx)
theorem val_iff {a : kv v} (ha : a ≠ 0) (x : kv v) (r : ℤ) : Valued.v (a * x) = WithZero.exp (-r) ↔ Valued.v x = WithZero.exp (-(r - od a)) := by
  rw [map_mul, valuation_eq_exp_neg_order₂ ha, show -r = -od a + -(r - od a) by ring, WithZero.exp_add, mul_right_inj' WithZero.exp_ne_zero]

theorem chg {ν : Measure (Mx n (kv v))} (T : Mx n (kv v) ≃ₜ Mx n (kv v)) {c : ℝ} (hc : 0 < c) (h : ν.map T = ENNReal.ofReal (c⁻¹ ^ n) • ν) (f : Mx n (kv v) → ℂ) :
    ∫ x, f x ∂ν = (c ^ n : ℝ) • ∫ x, f (T x) ∂ν := by
  rw [← T.measurableEmbedding.integral_map, h, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_smul, ← mul_pow, mul_inv_cancel₀ hc.ne', one_pow, one_smul]

theorem move (μ : Measure (kv v)) [μ.IsAddHaarMeasure] (j : GL (Fin n) (kv v) →* H) (Ψ : Mx n (kv v) → ℂ) (Φ : H → ℂ) (r : ℤ) (g : GL (Fin n) (kv v)) (h : H) :
    LocalMatrixIntegral μ j (restrictToDetValuation r fun x => Ψ (of.symm (g⁻¹.val * of x))) Φ h = (‖g.val.det‖ ^ n : ℝ) • LocalMatrixIntegral μ j (restrictToDetValuation (r - od g.val.det) Ψ) Φ (h * j g) ∧
    LocalMatrixIntegral μ j (restrictToDetValuation r fun x => Ψ (of.symm (of x * g⁻¹.val))) Φ h = (‖g.val.det‖ ^ n : ℝ) • LocalMatrixIntegral μ j (restrictToDetValuation (r - od g.val.det) Ψ) (fun y => Φ (y * j g)) h := by
  have l := ((s_GodementJacquet_St_lin (kv v) μ _ _ (s_GodementJacquet_St_lcF2 k v μ inferInstance)).2 n n).2.2
  have p := norm_pos_iff.2 (det_val_ne_zero g)
  constructor
  · rw [LocalMatrixIntegral, chg (hL g) p (l.1 g), LocalMatrixIntegral]
    congr 2; funext x
    show ex0 _ (of.symm (g.val * of x)) * restrictToDetValuation r _ (of.symm (g.val * of x)) = _
    simp only [IntegralOperatorLevel₂.extendZero_mul_left, restrictToDetValuation, Equiv.apply_symm_apply, det_mul, val_iff (det_val_ne_zero g), Units.inv_mul_cancel_left, Equiv.symm_apply_apply, map_mul j, mul_assoc]
  · rw [LocalMatrixIntegral, chg (hR g) p (l.2 g), LocalMatrixIntegral]
    congr 2; funext x
    show ex0 _ (of.symm (of x * g.val)) * restrictToDetValuation r _ (of.symm (of x * g.val)) = _
    simp only [LocalIwasawaIntegral.extendByZero_mul_right₃, restrictToDetValuation, Equiv.apply_symm_apply, det_mul, mul_comm _ g.val.det, val_iff (det_val_ne_zero g), Units.mul_inv_cancel_right, Equiv.symm_apply_apply, map_mul j, ← mul_assoc]

theorem cut_neg {Ψ : Mx n (kv v) → ℂ} (h : ∀ x, Ψ x ≠ 0 → ‖x‖ ≤ 1) {e : ℤ} (he : e < 0) : restrictToDetValuation e Ψ = 0 := by
  funext x
  rw [cut_eq (adelic_analysis_basis_statement k)]
  split_ifs with d
  · by_contra h'
    have := det_le (A := of x) ((norm_matrix_le_iff_entries _ _ zero_le_one).1 (h x h'))
    rw [d, one_pow] at this
    exact this.not_gt (one_lt_zpow₀ (q1 v) (by omega))
  · rfl

theorem mem_integralGL_of_norm_le_one₂ {y : GL (Fin n) (kv v)} (h : ‖(of.symm y.val : Mx n (kv v))‖ ≤ 1) (d : ‖y.val.det‖ = 1) : y ∈ KO v n :=
  ((adelicAnalysis_aux_three_holds k n).ko v _).2 fun a b => ⟨(norm_matrix_le_iff_entries _ _ zero_le_one).1 h a b, by
    have := inv_le y le_rfl ((norm_matrix_le_iff_entries _ _ zero_le_one).1 h) a b
    rwa [d, inv_one, one_pow, mul_one] at this⟩

open HermiteNormalFormExistence in
theorem integral_lastRow_mul {t : kv v} {x y : Mx (m + 1) (kv v)} (h : ‖x‖ ≤ 1 ∧ Row v t x) (h' : ‖y‖ ≤ 1 ∧ Row v t y) :
    ‖(of.symm (of x * of y) : Mx (m + 1) (kv v))‖ ≤ 1 ∧ Row v t (of.symm (of x * of y)) := by
  have r : ∀ z : Mx (m + 1) (kv v), Row v t z ↔ IsLastRowNearIdentity ‖t‖ (of z) := fun z => by simp only [Row, IsLastRowNearIdentity, Matrix.sub_apply, one_apply, of_apply, eq_comm]
  have hy := (norm_matrix_le_iff_entries _ _ zero_le_one).1 h'.1
  refine ⟨(norm_matrix_le_iff_entries _ _ zero_le_one).2 (HasIntegralEntries₆.mul (A := of x) (B := of y) ((norm_matrix_le_iff_entries _ _ zero_le_one).1 h.1) hy), (r _).2 fun b => ?_⟩
  rw [Equiv.apply_symm_apply, show of x * of y - 1 = (of x - 1) * of y + (of y - 1) by noncomm_ring, Matrix.add_apply, Matrix.mul_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (sum_le (norm_nonneg _) _ _ ((r _).1 h.2) (fun l => hy l b)) ((r _).1 h'.2 b))

open LocalLevelBoundWhittakerSum in
theorem exists_pos_integral_eq_volume (μ : Measure (kv v)) [μ.IsAddHaarMeasure] {t : kv v} (t0 : t ≠ 0) :
    ∃ V : ℝ, 0 < V ∧ ∀ (j : GL (Fin (m + 1)) (kv v) →* H) g, LocalMatrixIntegral μ j (restrictToDetValuation 0 (IR v t)) 1 g = V := by
  have fm : IsFiniteMeasureOnCompacts (muM μ (m + 1) (m + 1)) := by unfold muM; infer_instance
  have op : (muM μ (m + 1) (m + 1)).IsOpenPosMeasure := by
    unfold muM
    have a3 : (Measure.pi fun _ : Fin (m + 1) => μ).IsOpenPosMeasure := inferInstance
    have a4 : SigmaFinite (Measure.pi fun _ : Fin (m + 1) => μ) := inferInstance
    infer_instance
  obtain ⟨t', t0', ht', htt⟩ := small adelic_analysis_basis_statement numberFieldPlaces_residueCard_holds t t0
  refine ⟨(muM μ (m + 1) (m + 1)).real (UnimodularRowCongruenceSet v m t), ENNReal.toReal_pos ?_ ?_, fun j g => ?_⟩
  · exact ((Metric.measure_ball_pos _ _ (norm_pos_iff.2 t0')).trans_le (measure_mono ((ball_one_subset_SS adelic_analysis_basis_statement t0' ht').trans
      (show _ ⊆ UnimodularRowCongruenceSet v m t from fun x h => ⟨⟨h.1.1, fun b => (h.1.2 b).trans htt⟩, h.2⟩)))).ne'
  · exact ((measure_mono fun x hx => mem_closedBall_zero_iff.2 hx.1.1).trans_lt (isCompact_closedBall (0 : Mx (m + 1) (kv v)) 1).measure_lt_top).ne
  · have e : ∀ x, ex0 (fun y => (1 : H → ℂ) (g * j y)) x * restrictToDetValuation 0 (IR v t) x = (UnimodularRowCongruenceSet v m t).indicator (fun _ => (1 : ℂ)) x := fun x => by
      rw [cut_eq (adelic_analysis_basis_statement k), neg_zero, zpow_zero, Set.indicator_apply, IR]
      by_cases d : ‖(of x).det‖ = 1
      · simp [ex0, unit_of x one_pos d, UnimodularRowCongruenceSet, d]
      · simp [UnimodularRowCongruenceSet, d]
    simp only [LocalMatrixIntegral, e]
    rw [integral_indicator (isClosed_SS t).measurableSet]
    simp

open PhaseFourierTransform FourierFinitePlace LocalFourierIndicator in
theorem ft1 (μ : Measure (kv v)) [μ.IsAddHaarMeasure] {t δ : kv v} (h : Chr (fun x : kv v => psi (ev v x)) ‖δ‖) (ht : t ≠ 0) (ht1 : ‖t‖ ≤ 1) :
    IR (m := m) v t ∈ TsF _ (m + 1) ∧ TruncatedCornerCharacter (m := m) v t ‖δ‖ ∈ TsF _ (m + 1) ∧ ∃ r > (0 : ℝ), ConjTransposeFourierTransform v μ (TruncatedCornerCharacter (m := m) v t ‖δ‖) = r • IR v t := by
  have Bs := adelic_analysis_basis_statement k
  have tp' := norm_pos_iff.2 ht
  have hδ : δ ≠ 0 := norm_pos_iff.1 h.pos
  have r1 : ∀ a b : Fin (m + 1), rI t a b ≤ 1 := fun a b => by unfold rI; split_ifs; exacts [ht1, le_rfl]
  have ir : IR (m := m) v t = fun y => if InMatrixBox E1 (rI t) y then 1 else 0 := funext fun y => if_congr ⟨fun ⟨h1, h2⟩ a b => by
      by_cases ha : a = Fin.last m
      · subst ha
        simpa [E1, rI] using h2 b
      · simpa [E1, rI, ha] using (nle y zero_le_one).1 h1 a b,
    fun h => ⟨(nle y zero_le_one).2 fun a b => by simpa using norm_add_le_of_le₈ Bs ((h a b).trans (r1 a b)) (E1_le a b), fun b => by simpa [E1, rI] using h (Fin.last m) b⟩⟩ rfl rfl
  have le : ‖δ‖ ≤ ‖δ‖ / ‖t‖ := (le_div_iff₀ tp').2 (mul_le_of_le_one_right (norm_nonneg _) ht1)
  have lo : ∀ b : Fin (m + 1), ‖δ‖ ≤ ‖cc t δ b‖ ∧ ‖cc t δ b‖ ≤ ‖δ‖ / ‖t‖ := fun b => by unfold cc; split_ifs <;> simp [le]
  refine ⟨?_, ?_, _, measureReal_matrixBox_pos μ _ h.pos (fun a b => (lo b).1) (h.pos.le.trans le) fun a b => (lo b).2, funext fun y => ?_⟩
  · rw [ir]
    refine isLocallyConstant_and_hasCompactSupport_of_ul (ulB Bs E1 (rI t) (ε := ‖t‖) (R := 2) tp' (fun a b => ?_) zero_le_two (fun a b => ?_) (fun _ => 1) fun _ _ _ => rfl)
    · unfold rI; split_ifs; exacts [le_rfl, ht1]
    · linarith [E1_le (v := v) a b, r1 a b]
  · rw [phaseFunction_eq]
    refine isLocallyConstant_and_hasCompactSupport_of_ul (ulB Bs 0 _ (ε := ‖δ‖) (R := ‖δ‖ / ‖t‖) h.pos (fun a b => (lo b).1) (h.pos.le.trans le) (fun a b => by simpa using (lo b).2) _ fun x x' hd => ?_)
    rw [show x (Fin.last m) (Fin.last m) = x' (Fin.last m) (Fin.last m) + (x - x') (Fin.last m) (Fin.last m) by simp]
    refine (h.add _ _).trans ?_
    rw [h.one _ (((nle (x - x') (norm_nonneg _)).1 le_rfl _ _).trans ((dist_eq_norm x x') ▸ hd).le), mul_one]
  rw [fb_eq, ir]
  have e : ∀ x : Mx (m + 1) (kv v), conj (TruncatedCornerCharacter (m := m) v t ‖δ‖ x) * psi (ev v (pr x (tp y))) =
      (if InMatrixBox 0 (fun _ b => ‖cc t δ b‖) x then (1 : ℂ) else 0) * (fun s : kv v => psi (ev v s)) (pr x (tp y - E1)) := by
    intro x
    rw [phaseFunction_eq]
    by_cases hx : InMatrixBox 0 (fun _ b => ‖cc t δ b‖) x
    · simp only [hx, ite_true, one_mul]
      rw [matrixPairing_sub_right, pr_E1_eq_last_last, sub_eq_add_neg, h.add, ← chi_neg h (fun s => UnipotentMeanFiniteSum.norm_psi _), mul_comm]
    · simp [hx]
  simp only [e]
  rw [integral_character_on_matrixBox Bs μ h, crit Bs h]
  have e2 : (∀ a b, ‖cc t δ b * (tp y - E1 : Mx (m + 1) (kv v)) a b‖ ≤ ‖δ‖) ↔ InMatrixBox E1 (rI t) y :=
    ⟨fun H a b => (ent ht hδ y b a).1 (H b a), fun H a b => (ent ht hδ y a b).2 (H b a)⟩
  simp only [e2, Pi.smul_apply]
  split_ifs <;> simp

open Polynomial PoleOrderIdentity in
theorem mult {P Q P₁ Q₁ : ℂ[X]} {β : Multiset ℂ} {c : ℂ} {e : ℤ} {u : ℝ} (hβ : ∀ z ∈ β, z ≠ 0) (hQ : Q ≠ 0) (hP : P₁ ≠ 0) (h₁ : P * Q₁ = P₁ * Q)
    (h : ∀ x ≠ 0, P.eval x * eulerFactorPolynomial β x = c * x ^ e * Q.eval x * conj (eulerFactorPolynomial β (refl u x))) {z : ℂ} (hz : z ≠ 0) :
    (Q₁.rootMultiplicity z⁻¹ : ℤ) - P₁.rootMultiplicity z⁻¹ ≤ β.count z := by
  have a : (eulerPolynomial₃ β).rootMultiplicity z⁻¹ ≤ β.count z := by
    clear h
    induction β using Multiset.induction_on with
    | empty => simp [eulerPolynomial₃, ← C_1, -map_one]
    | cons w s ih =>
      have := PolynomialOrderOfVanishing.rmB w z (hβ w (by simp)) hz
      rw [eulerPolynomial_cons₂, rootMultiplicity_mul (mul_ne_zero this.1 (eulerPolynomial_ne_zero₃ s)), this.2, Multiset.count_cons]
      have := ih fun y hy => hβ y (by simp [hy])
      split_ifs <;> first | omega | simp_all
  have b : ∀ x ≠ 0, conj (eulerFactorPolynomial β (refl u x)) * x ^ β.card = ((β.map fun w : ℂ => X - C (conj w / u)).prod).eval x := fun x hx => by
    clear h a hβ
    induction β using Multiset.induction_on with
    | empty => simp [eulerFactorPolynomial]
    | cons w s ih =>
      simp only [eulerFactorPolynomial, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, eval_mul, ← ih, map_mul, map_sub, map_one, refl, conj_conj, eval_sub, eval_X, eval_C]
      rw [one_div, mul_inv, div_eq_mul_inv]
      linear_combination (exp := 1) -conj w * (u : ℂ)⁻¹ * x ^ s.card * conj (s.map fun z => 1 - z * conj ((u : ℂ)⁻¹ * x⁻¹)).prod * mul_inv_cancel₀ hx
  have p0 : P * Q₁ ≠ 0 := h₁ ▸ mul_ne_zero hP hQ
  have n0 : P * eulerPolynomial₃ β * X ^ (β.card + (-e).toNat) ≠ 0 := mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul p0) (eulerPolynomial_ne_zero₃ β)) (pow_ne_zero _ X_ne_zero)
  have E : P * eulerPolynomial₃ β * X ^ (β.card + (-e).toNat) = Q * (C c * X ^ e.toNat * (β.map fun w : ℂ => X - C (conj w / u)).prod) :=
    eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun x hx => by
      have o : x ^ e * x ^ (-e).toNat = x ^ e.toNat := by rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hx]; congr 1; omega
      simp only [Set.mem_ofPred_eq, eval_mul, eval_pow, eval_X, eval_C, ← PoleOrdersEulerFactor.eul_eval, h x hx, ← b x hx, ← o]
      ring)
  have r1 := congrArg (rootMultiplicity z⁻¹) E
  have r2 := congrArg (rootMultiplicity z⁻¹) h₁
  rw [rootMultiplicity_mul n0, rootMultiplicity_mul (left_ne_zero_of_mul n0), rootMultiplicity_mul (E ▸ n0),
    rootMultiplicity_eq_zero (p := X ^ _) (by simp [hz])] at r1
  rw [rootMultiplicity_mul p0, rootMultiplicity_mul (h₁ ▸ p0)] at r2
  omega

end GeneralLinearForms.Newforms.Ops
