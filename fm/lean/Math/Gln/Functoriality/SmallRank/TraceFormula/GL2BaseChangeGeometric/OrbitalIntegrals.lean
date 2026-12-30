import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Defs
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.WhittakerCoefficients
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.RegularOrbitalIntegrals
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory (G AdelicRowVector wt em)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
theorem rationalCharValue_unit (χ : IdeleGroup₃ K →* ℂˣ) (u : Kˣ) : rv1 χ u.val = χ (principalIdele₂ K u) := by
  rw [rv1, dif_neg u.ne_zero]; congr 3; exact Units.ext rfl
theorem rationalCharValue_zero (χ : IdeleGroup₃ K →* ℂˣ) : rv1 χ 0 = 0 := by simp [rv1]
theorem rationalCharValue_mul₂ (χ : IdeleGroup₃ K →* ℂˣ) (a b : K) : rv1 χ (a * b) = rv1 χ a * rv1 χ b := by
  by_cases ha : a = 0
  · simp [ha, rationalCharValue_zero]
  by_cases hb : b = 0
  · simp [hb, rationalCharValue_zero]
  have := rationalCharValue_unit χ (Units.mk0 a ha * Units.mk0 b hb)
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, ← rationalCharValue_unit, ← rationalCharValue_unit] at this
  simpa using this
theorem rationalCharValue_norm_le_one {χ : IdeleGroup₃ K →* ℂˣ} (h : ∀ a, ‖(χ a : ℂ)‖ = 1) (a : K) : ‖rv1 χ a‖ ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha, rationalCharValue_zero]
  · rw [rv1, dif_neg ha, h]
theorem mu_mul (C : UnitaryIdeleCharacterPair K) (x y : G K j) : C.mu (x * y) = C.mu x * C.mu y := by
  simp only [UnitaryIdeleCharacterPair.mu, adelicDet_mul, map_mul, Units.val_mul, mul_div_mul_comm]
theorem mu_norm (C : UnitaryIdeleCharacterPair K) (x : G K j) : ‖C.mu x‖ = 1 := by
  rw [UnitaryIdeleCharacterPair.mu, norm_div, C.u₁, C.u₂]; simp
theorem mu_ne (C : UnitaryIdeleCharacterPair K) (x : G K j) : C.mu x ≠ 0 := fun h => by
  have := mu_norm C x; rw [h] at this; simp at this
theorem mu_cont (C : UnitaryIdeleCharacterPair K) : Continuous (C.mu : G K j → ℂ) :=
  (Units.continuous_val.comp (C.c₁.comp continuous_adelicDet)).div (Units.continuous_val.comp (C.c₂.comp continuous_adelicDet)) fun x => Units.ne_zero _
theorem mu_em (C : UnitaryIdeleCharacterPair K) (h : G K j) : C.mu (em j.le_succ h) = C.mu h := by
  rw [UnitaryIdeleCharacterPair.mu, UnitaryIdeleCharacterPair.mu, RankinSelbergTheory.C2.det_em]
theorem toA_eq (p : X K j) : toA p = fX (φK K) p := rfl
theorem toA_act (x : GL (Fin j) K) (p : X K j) : toA (act x p) = act (jG (rationalToAdelicGL₄ K _ x)) (toA p) := by
  rw [toA_eq, fX_act_eq_act_map, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]; rfl
theorem toAdelic_descentPoint (a b : Kˣ) (p : X K j) : toA (yd a b p) = yd (uA a) (uA b) (toA p) := by
  rw [toA_eq, fX_yd_eq_yd_map]; rfl
def Fn (C : UnitaryIdeleCharacterPair K) (Φ : X (AdeleRingProduct K) j → ℂ) (P : X (AdeleRingProduct K) j) (x : G K j) : ℂ := Φ (act (jG x) P) * C.mu x
theorem act_cont (P : X (AdeleRingProduct K) j) : Continuous fun x : G K j => act (jG x) P := by
  have c0 : Continuous fun x : G K j => adelicMatrixHom₂ x := LocalHarmonicAnalysis.FlathNumberField.continuous_vG
  have c1 : Continuous fun x : G K j => adelicMatrixHom₂ x⁻¹ := LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp continuous_inv
  have e : (fun x : G K j => act (jG x) P) = fun x => mk (adelicMatrixHom₂ x⁻¹ * mt P * adelicMatrixHom₂ x) (rw P ᵥ* adelicMatrixHom₂ x) (adelicMatrixHom₂ x⁻¹ *ᵥ cl P) := by
    funext x
    have : ((jG x)⁻¹).val = adelicMatrixHom₂ x⁻¹ := by rw [← map_inv]; rfl
    rw [act, this]; rfl
  rw [e]
  refine continuous_pi ?_
  rintro (⟨a, b⟩ | a | a)
  · exact ((c1.matrix_mul continuous_const).matrix_mul c0).matrix_elem a b
  · exact (continuous_apply a).comp (continuous_const.matrix_vecMul c0)
  · exact (continuous_apply a).comp (c1.matrix_mulVec continuous_const)
theorem Fn_cont (C : UnitaryIdeleCharacterPair K) {Φ : X (AdeleRingProduct K) j → ℂ} (h : Continuous Φ) (P) : Continuous (Fn C Φ P) :=
  (h.comp (act_cont P)).mul (mu_cont C)
theorem Fn_shift (C : UnitaryIdeleCharacterPair K) (Φ : X (AdeleRingProduct K) j → ℂ) (P) (r y : G K j) :
    Fn C Φ (act (jG r) P) y = Fn C Φ P (r * y) * (C.mu r)⁻¹ := by
  simp only [Fn, act_act, map_mul, mu_mul]
  field_simp [mu_ne C r]
theorem int_shift (C : UnitaryIdeleCharacterPair K) (Φ : X (AdeleRingProduct K) j → ℂ) (P) (r : G K j) (μ : Measure (G K j)) [μ.IsHaarMeasure] :
    ∫ y, Fn C Φ (act (jG r) P) y ∂μ = (∫ y, Fn C Φ P y ∂μ) * (C.mu r)⁻¹ := by
  simp only [Fn_shift]
  rw [integral_mul_const, integral_mul_left_eq_self (Fn C Φ P) r]
theorem Psi_eq (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K j)) (Φ) (p : X K j) :
    Psi C μ Φ p = rv1 C.χ₁ (D1 p) * rv1 C.χ₂ (D2 p) * ∫ x, Fn C Φ (toA p) x ∂μ := rfl
theorem Psi_act (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K j)) [μ.IsHaarMeasure] (Φ) (x : GL (Fin j) K) (p : X K j) :
    Psi C μ Φ (act x p) = Psi C μ Φ p := by
  let T : Kˣ := GeneralLinearGroup.det x
  have hT : x.val.det = T.val := rfl
  have hT' : (x⁻¹).val.det = (T⁻¹).val := by
    show (GeneralLinearGroup.det x⁻¹).val = _
    rw [map_inv]
  have hm : C.mu (rationalToAdelicGL₄ K _ x) = (C.χ₁ (principalIdele₂ K T) : ℂ) / C.χ₂ (principalIdele₂ K T) := by rw [UnitaryIdeleCharacterPair.mu, adelicDet_rational]
  rw [Psi_eq, Psi_eq, toA_act, int_shift, D1_act, D2_act, rationalCharValue_mul₂, rationalCharValue_mul₂, hT, hT', rationalCharValue_unit, rationalCharValue_unit, hm, map_inv, map_inv, Units.val_inv_eq_inv_val]
  have h1 : (C.χ₁ (principalIdele₂ K T) : ℂ) ≠ 0 := Units.ne_zero _
  have h2 : (C.χ₂ (principalIdele₂ K T) : ℂ) ≠ 0 := Units.ne_zero _
  field_simp
def tm (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K j)) (θ : K → ℂ) (Φ : X (AdeleRingProduct K) j → ℂ) (p : X K j) : ℂ := θ (mt p).det * Psi C μ Φ p
theorem orbitTerm_act (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K j)) [μ.IsHaarMeasure] (θ Φ) (x : GL (Fin j) K) (p : X K j) :
    tm C μ θ Φ (act x p) = tm C μ θ Φ p := by
  rw [tm, tm, Psi_act]
  congr 2
  simp only [act, matrixPart_mk]
  exact det_units_conj' x _
theorem out_rel (p : {p : X K j // Reg p}) : ∃ x, act x (Quotient.out (Quotient.mk (orb K j) p)).1 = p.1 :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (orb K j) p))
theorem Psi_zero (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K j)) {Φ} (hN : HasRegularSupport Φ) {p : X K j} (h : d1 p = 0 ∨ d2 p = 0) : Psi C μ Φ p = 0 := by
  have : ∀ x, Fn C Φ (toA p) x = 0 := fun x => by
    rw [Fn]
    by_cases h0 : Φ (act (jG x) (toA p)) = 0
    · rw [h0, zero_mul]
    · exfalso
      obtain ⟨e1, e2⟩ := hN _ h0
      rw [d1_act, toA_eq, d1_mapPoint] at e1
      rw [d2_act, toA_eq, d2_mapPoint] at e2
      rcases h with h | h
      · rw [h, map_zero] at e1; exact e1 rfl
      · rw [h, map_zero] at e2; exact e2 rfl
  rw [Psi_eq]; simp [this]
theorem map_prod_of {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {μ' : Measure γ} {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {T : α × β → γ} (hT : Measurable T)
    (h : ∀ f : γ → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂μ' = ∫⁻ a, ∫⁻ b, f (T (a, b)) ∂ν ∂μ) : μ' = (μ.prod ν).map T := by
  refine Measure.ext fun s hs => ?_
  have e1 := h (s.indicator 1) (measurable_one.indicator hs)
  rw [lintegral_indicator_one hs] at e1
  rw [e1, Measure.map_apply hT hs, ← lintegral_indicator_one (hT hs), lintegral_prod _ ((measurable_one.indicator (hT hs)).aemeasurable)]
  rfl
theorem fubini_integral_eq_iterated_of_lintegral {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {μ' : Measure γ} {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {T : α × β → γ} (hT : Measurable T)
    (h : ∀ f : γ → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂μ' = ∫⁻ a, ∫⁻ b, f (T (a, b)) ∂ν ∂μ) {F : γ → ℂ} (hF : Integrable F μ') :
    ∫ x, F x ∂μ' = ∫ a, ∫ b, F (T (a, b)) ∂ν ∂μ := by
  have e := map_prod_of hT h
  rw [e] at hF
  have hF2 := (integrable_map_measure hF.aestronglyMeasurable hT.aemeasurable).1 hF
  rw [e, integral_map hT.aemeasurable hF.aestronglyMeasurable]
  exact integral_prod _ hF2
end CyclicBaseChange.E.RegularOrbitalIntegrals
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.RegularOrbitalIntegrals
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory (G AdelicRowVector wt em)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
theorem T_meas : Measurable (fun c : G K j × G K (j + 1) => em j.le_succ c.1 * c.2) :=
  (((RankinSelbergTheory.C2.em_cont j.le_succ).comp continuous_fst).mul continuous_snd).measurable
theorem integral_descentPoint_eq (C : UnitaryIdeleCharacterPair K) {μ' : Measure (G K (j + 1))} {μ : Measure (G K j)} {ν} [μ.IsHaarMeasure] (hs : Sec μ' μ ν) {a b : Kˣ}
    {Φ : X (AdeleRingProduct K) (j + 1) → ℂ} {Φ' : X (AdeleRingProduct K) j → ℂ} (hd : IsDescentWithMajorant C ν a b Φ Φ') (p : X K j)
    (hI : Integrable (Fn C Φ (toA (yd a b p))) μ') :
    ∫ x, Fn C Φ (toA (yd a b p)) x ∂μ' = ∫ h, Fn C Φ' (toA p) h ∂μ := by
  haveI := hs.1
  haveI : SigmaCompactSpace (G K j) := sigmaCompactSpace_of_locallyCompact_secondCountable
  haveI : SigmaFinite μ := Measure.IsHaarMeasure.sigmaFinite μ
  rw [fubini_integral_eq_iterated_of_lintegral T_meas hs.2 hI]
  refine integral_congr_ae (.of_forall fun h => ?_)
  have e : ∀ s, Fn C Φ (toA (yd a b p)) (em j.le_succ h * s) =
      C.mu h * (Φ (act (jG s) (yd (uA a) (uA b) (act (jG h) (toA p)))) * C.mu s) := fun s => by
    rw [Fn, map_mul, ← act_act, toAdelic_descentPoint, RankinSelbergTheory.C2.toAdelicGL_blockEmbedding, act_embed_borderedPoint, mu_mul, mu_em]; ring
  simp only [e]
  rw [integral_const_mul, ← hd.1, Fn]; ring
theorem eps (C : UnitaryIdeleCharacterPair K) : rv1 C.χ₁ ((-1 : K) ^ j) * rv1 C.χ₂ ((-1 : K) ^ j) = 1 := by
  have hu : (((-1) ^ j : Kˣ) : K) = (-1 : K) ^ j := by simp
  rw [← hu, rationalCharValue_unit, rationalCharValue_unit, ← Units.val_mul, C.rat, Units.val_one]
theorem orbitalIntegral_descentPoint (C : UnitaryIdeleCharacterPair K) {μ' : Measure (G K (j + 1))} {μ : Measure (G K j)} {ν} [μ.IsHaarMeasure] (hs : Sec μ' μ ν) {a b : Kˣ}
    {Φ : X (AdeleRingProduct K) (j + 1) → ℂ} {Φ' : X (AdeleRingProduct K) j → ℂ} (hd : IsDescentWithMajorant C ν a b Φ Φ') (p : X K j)
    (hI : Integrable (Fn C Φ (toA (yd a b p))) μ') : Psi C μ' Φ (yd a b p) = rv1 C.χ₂ b.val * Psi C μ Φ' p := by
  rw [Psi_eq, Psi_eq, integral_descentPoint_eq C hs hd p hI, D1_borderedPoint₂, D2_borderedPoint₂, rationalCharValue_mul₂, rationalCharValue_mul₂, rationalCharValue_mul₂]
  linear_combination (rv1 C.χ₁ (D1 p) * rv1 C.χ₂ b.val * rv1 C.χ₂ (D2 p) * ∫ h, Fn C Φ' (toA p) h ∂μ) * eps (j := j) C
theorem tm_yd_eq_mul_Psi (C : UnitaryIdeleCharacterPair K) {μ' : Measure (G K (j + 1))} {μ : Measure (G K j)} {ν} [μ.IsHaarMeasure] (hs : Sec μ' μ ν) {a b : Kˣ}
    {Φ : X (AdeleRingProduct K) (j + 1) → ℂ} {Φ' : X (AdeleRingProduct K) j → ℂ} (hd : IsDescentWithMajorant C ν a b Φ Φ') (θ : K → ℂ) (p : X K j)
    (hI : Integrable (Fn C Φ (toA (yd a b p))) μ') :
    tm C μ' θ Φ (yd a b p) = rv1 C.χ₂ b.val * (θ ((mt p).det * a.val / b.val) * Psi C μ Φ' p) := by
  rw [tm, orbitalIntegral_descentPoint C hs hd p hI, det_matrixPart_borderedPoint]
  have : a.val * (b⁻¹).val * (mt p).det = (mt p).det * a.val / b.val := by
    rw [Units.val_inv_eq_inv_val, div_eq_mul_inv]; ring
  rw [this]; ring
theorem orbitalIntegrand_le_weight (C : UnitaryIdeleCharacterPair K) {Φ : X (AdeleRingProduct K) j → ℂ} {L N : ℕ} {M : ℝ} (hb : ∀ p, ‖Φ p‖ ≤ M * wt L N p) (P) (x : G K j) :
    ENNReal.ofReal ‖Fn C Φ P x‖ ≤ ENNReal.ofReal |M| * ENNReal.ofReal (wt L N (act (jG x) P)) := by
  rw [← ENNReal.ofReal_mul (abs_nonneg M)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Fn, norm_mul, mu_norm, mul_one]
  exact (hb _).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (RankinSelbergTheory.wt_nonneg _ _ _))
theorem Fn_int (C : UnitaryIdeleCharacterPair K) {Φ : X (AdeleRingProduct K) j → ℂ} {L N : ℕ} {M : ℝ} (hc : Continuous Φ) (hb : ∀ p, ‖Φ p‖ ≤ M * wt L N p) (P)
    (μ : Measure (G K j)) (hf : ∫⁻ x, ENNReal.ofReal (wt L N (act (jG x) P)) ∂μ ≠ ⊤) : Integrable (Fn C Φ P) μ := by
  refine ⟨(Fn_cont C hc P).aestronglyMeasurable, hasFiniteIntegral_iff_norm _ |>.2 ?_⟩
  refine lt_of_le_of_lt (lintegral_mono (orbitalIntegrand_le_weight C hb P)) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.lt_top
theorem norm_orbitTerm_le (C : UnitaryIdeleCharacterPair K) {Φ : X (AdeleRingProduct K) j → ℂ} {L N : ℕ} {M : ℝ} {θ : K → ℂ} (hθ : ∀ t, ‖θ t‖ ≤ 1) (hb : ∀ p, ‖Φ p‖ ≤ M * wt L N p) (p : X K j)
    (μ : Measure (G K j)) (hf : ∫⁻ x, ENNReal.ofReal (wt L N (act (jG x) (toA p))) ∂μ ≠ ⊤) :
    ‖tm C μ θ Φ p‖ ≤ (ENNReal.ofReal |M| * ∫⁻ x, ENNReal.ofReal (wt L N (act (jG x) (toA p))) ∂μ).toReal := by
  have h1 : ‖∫ x, Fn C Φ (toA p) x ∂μ‖ ≤ _ := norm_integral_le_lintegral_norm _
  have h2 : (∫⁻ x, ENNReal.ofReal ‖Fn C Φ (toA p) x‖ ∂μ).toReal ≤
      (ENNReal.ofReal |M| * ∫⁻ x, ENNReal.ofReal (wt L N (act (jG x) (toA p))) ∂μ).toReal := by
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono (orbitalIntegrand_le_weight C hb _)
  refine le_trans ?_ (h1.trans h2)
  rw [tm, Psi_eq, norm_mul, norm_mul, norm_mul]
  have a1 := hθ (mt p).det
  have a2 := rationalCharValue_norm_le_one C.u₁ (D1 p)
  have a3 := rationalCharValue_norm_le_one C.u₂ (D2 p)
  have a4 := norm_nonneg (∫ x, Fn C Φ (toA p) x ∂μ)
  calc _ ≤ 1 * (1 * 1 * ‖∫ x, Fn C Φ (toA p) x ∂μ‖) := by gcongr
    _ = _ := by ring
end CyclicBaseChange.E.RegularOrbitalIntegrals
namespace CyclicBaseChange.E
open CyclicBaseChange.E.RegularOrbitalIntegrals
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory (G AdelicRowVector wt em)
theorem orbitSum_recursion (hL : SchwartzBruhatCalculus) (hS : OrbitSumAbsolutelyConvergent) : OrbitSumRecursion := by
  intro K _ _ j C μ' μ ν θ Φ Φd hμ' hμ hsec hθ hΦ hNZ hdes
  obtain ⟨e1, e2, -⟩ := hL.1 K (MatrixRowColumnIndex (j + 1))
  obtain ⟨L, L0, hM⟩ := (e1 Φ).1 hΦ
  obtain ⟨N, hN⟩ := hS K (j + 1) μ' L hμ' L0
  obtain ⟨M, hSB⟩ := hM 0 N
  obtain ⟨cΦ, bΦ⟩ := e2 L 0 N M Φ L0 hSB
  have hIf : ∀ o : Orb K (j + 1), ∫⁻ x, ENNReal.ofReal (wt L N (act (jG x) (toA o.out.1))) ∂μ' ≠ ⊤ := fun o =>
    ne_top_of_le_ne_top hN.ne (by first | exact ((ENNReal.le_tsum o)) | apply ((ENNReal.le_tsum o)) | (unfold MvPolynomial.coeff at *; exact ((ENNReal.le_tsum o))))
  have hint : ∀ o : Orb K (j + 1), Integrable (Fn C Φ (toA o.out.1)) μ' := fun o => Fn_int C cΦ bΦ _ μ' (hIf o)
  have hint' : ∀ p : {p : X K (j + 1) // Reg p}, Integrable (Fn C Φ (toA p.1)) μ' := fun p => by
    obtain ⟨x, hx⟩ := out_rel p
    rw [← hx, toA_act]
    refine (((hint (Quotient.mk (orb K (j + 1)) p)).comp_mul_left (rationalToAdelicGL₄ K _ x)).mul_const (C.mu (rationalToAdelicGL₄ K _ x))⁻¹).congr (.of_forall fun y => ?_)
    exact (Fn_shift C Φ _ _ y).symm
  let f : Orb K (j + 1) → ℂ := fun o => tm C μ' θ Φ o.out.1
  have hsum : Summable f := by
    refine Summable.of_norm_bounded (ENNReal.summable_toReal ?_) fun o => norm_orbitTerm_le C hθ bΦ o.out.1 μ' (hIf o)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN.ne
  have hsupp : Function.support f ⊆ Set.range (OrbitExtension (F := K) (j := j)) := fun o ho => by
    have h0 : ¬ (d1 o.out.1 = 0 ∨ d2 o.out.1 = 0) := fun h => ho (by
      show tm C μ' θ Φ o.out.1 = 0
      rw [tm, Psi_zero C μ' hNZ h, mul_zero])
    push Not at h0
    exact exists_Fm_eq_of_ne_zero o h0.1 h0.2
  have hterm : ∀ c : (Kˣ × Kˣ) × Orb K j, f (OrbitExtension c) = rv1 C.χ₂ c.1.2.val *
      (θ ((mt c.2.out.1).det * c.1.1.val / c.1.2.val) * Psi C μ (Φd c.1) c.2.out.1) := fun c => by
    obtain ⟨x, hx⟩ := out_rel (ydRegular c.1 c.2.out)
    have : f (OrbitExtension c) = tm C μ' θ Φ (yd c.1.1 c.1.2 c.2.out.1) := by
      have h2 : yd c.1.1 c.1.2 c.2.out.1 = (ydRegular c.1 c.2.out).1 := rfl
      rw [h2, ← hx, orbitTerm_act]; rfl
    rw [this]
    exact tm_yd_eq_mul_Psi C hsec (hdes c.1) θ _ (hint' (ydRegular c.1 c.2.out))
  show ∑' o, f o = _
  refine (orbitExtension_injective.tsum_eq hsupp).symm.trans ((hsum.comp_injective orbitExtension_injective).tsum_prod.trans (tsum_congr fun d => ?_))
  rw [OrbitDeterminantSum, ← tsum_mul_left]
  exact tsum_congr fun q => hterm (d, q)
end CyclicBaseChange.E
end
end
