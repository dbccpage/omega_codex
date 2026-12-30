import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Levels.StepKernels

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.Steinberg (AdicGeneralLinear Fix IsLocalWhittakerFunction Eq1At)
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.Arcs (Bump zInf intAt muAt)
variable {n r : ℕ}
namespace Levels

theorem ind_congr {X : Type} {s : Set X} {H : X → ℝ≥0∞} {x y : X} (h : x ∈ s ↔ y ∈ s) (e : H x = H y) : s.indicator H x = s.indicator H y := by
  by_cases c : y ∈ s
  · rw [Set.indicator_of_mem c, Set.indicator_of_mem (h.2 c), e]
  · rw [Set.indicator_of_notMem c, Set.indicator_of_notMem (mt h.1 c)]

theorem lint_one {v : Pl ℚ} {U : Set (AdicGeneralLinear v n)} (ho : IsOpen U) (hU : U ⊆ KO v n) {H : G ℚ n → ℝ≥0∞} (hm : Measurable H)
    (hK : ∀ x, H x ≠ 0 → gv v x ∈ KO v n) (hH : ∀ x, ∀ y ∈ KO v n, H (x * finitePlaceEmbedding v y) = H x) :
    ∫⁻ x, (gv v ⁻¹' U).indicator H x ∂Measure.haar = (∫⁻ x, H x ∂Measure.haar) * muAt n v U := by
  have C := adelicAnalysis_aux_three_holds ℚ n
  have mU : MeasurableSet (gv v ⁻¹' U) := (ho.preimage (C.cont.2.2 v)).measurableSet
  have mK : MeasurableSet (gv v ⁻¹' (KO v n : Set (AdicGeneralLinear v n))) := (maximalCompact_isOpen.preimage (C.cont.2.2 v)).measurableSet
  have sp : MeasurePreserving (fun p : G ℚ n × AdicGeneralLinear v n => p.1 * finitePlaceEmbedding v p.2)
    ((Measure.haar.restrict (gv v ⁻¹' (KO v n : Set (AdicGeneralLinear v n)))).prod (muAt n v)) .haar := Arcs.LocalHaarMeasure.split
  have m : Measurable fun p : G ℚ n × AdicGeneralLinear v n => (gv v ⁻¹' U).indicator H (p.1 * finitePlaceEmbedding v p.2) := (hm.indicator mU).comp sp.measurable
  have s : ∫⁻ x in gv v ⁻¹' (KO v n : Set (AdicGeneralLinear v n)), H x ∂Measure.haar = ∫⁻ x, H x ∂Measure.haar := setLIntegral_eq_of_support_subset fun x hx => hK x hx
  rw [← s, ← lintegral_mul_const _ hm]
  refine ((sp.lintegral_comp (hm.indicator mU)).symm.trans (lintegral_prod _ m.aemeasurable)).trans ?_
  refine setLIntegral_congr_fun mK fun x hx => ?_
  show ∫⁻ y, (gv v ⁻¹' U).indicator H (x * finitePlaceEmbedding v y) ∂muAt n v = H x * muAt n v U
  rw [← measure_preimage_mul (muAt n v) (gv v x) U, ← lintegral_indicator_const (ho.preimage (continuous_const_mul (gv v x))).measurableSet]
  refine lintegral_congr fun y => ?_
  have e : gv v (x * finitePlaceEmbedding v y) = gv v x * y := by rw [map_mul, (C.jF v y).2.1]
  by_cases h : gv v x * y ∈ U
  · rw [Set.indicator_of_mem (show x * finitePlaceEmbedding v y ∈ gv v ⁻¹' U by rw [Set.mem_preimage, e]; exact h), Set.indicator_of_mem (show y ∈ (gv v x * ·) ⁻¹' U from h)]
    exact hH x y ((Subgroup.mul_mem_cancel_left _ hx).1 (hU h))
  · rw [Set.indicator_of_notMem (show x * finitePlaceEmbedding v y ∉ gv v ⁻¹' U from fun c => h (e ▸ c)), Set.indicator_of_notMem (show y ∉ (gv v x * ·) ⁻¹' U from h)]

theorem lint_prod (T : Finset (Pl ℚ)) {U : ∀ v : Pl ℚ, Set (AdicGeneralLinear v n)} (hU : ∀ v ∈ T, IsOpen (U v) ∧ U v ⊆ KO v n) {H : G ℚ n → ℝ≥0∞} (hm : Measurable H)
    (hK : ∀ x, H x ≠ 0 → ∀ v, gv v x ∈ KO v n) (hH : ∀ v x, ∀ y ∈ KO v n, H (x * finitePlaceEmbedding v y) = H x) :
    ∫⁻ x, {x | ∀ v ∈ T, gv v x ∈ U v}.indicator H x ∂Measure.haar = (∫⁻ x, H x ∂Measure.haar) * ∏ v ∈ T, muAt n v (U v) := by
  have C := adelicAnalysis_aux_three_holds ℚ n
  induction T using Finset.induction_on with
  | empty => simp
  | insert u T hu ih =>
    have hT v (h : v ∈ T) := hU v (Finset.mem_insert_of_mem h)
    have h := hU u (Finset.mem_insert_self ..)
    have mT : MeasurableSet {x : G ℚ n | ∀ v ∈ T, gv v x ∈ U v} := by
      simp only [Set.ofPred_forall]
      exact (isOpen_biInter_finset fun v hv => (hT v hv).1.preimage (C.cont.2.2 v)).measurableSet
    rw [Finset.prod_insert hu, mul_comm (muAt _ _ _), ← mul_assoc, ← ih hT,
      ← lint_one h.1 h.2 (hm.indicator mT) (fun x hx => hK x (fun c => hx (by simp [Set.indicator, c])) u) fun x y hy => ?_]
    · rw [Set.indicator_indicator]
      exact congrArg (fun s : Set (G ℚ n) => ∫⁻ x, s.indicator H x ∂Measure.haar) (Set.ext fun x => Finset.forall_mem_insert u T fun v => gv v x ∈ U v)
    · have e v (hv : v ∈ T) : gv v (x * finitePlaceEmbedding u y) = gv v x := by rw [map_mul, (C.jF u y).2.2 v (fun c => hu (c ▸ hv)), mul_one]
      exact ind_congr (forall₂_congr fun v hv => by rw [e v hv]) (hH u x y hy)

theorem cs {X : Type} [MeasurableSpace X] (μ : Measure X) {F : X → ℝ≥0∞} (hF : Measurable F) : (∫⁻ x, F x ∂μ) ^ 2 ≤ μ .univ * ∫⁻ x, F x ^ 2 ∂μ := by
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two (f := fun _ => 1) aemeasurable_const hF.aemeasurable
  simp only [Pi.mul_apply, one_mul, one_pow, lintegral_one, ENNReal.rpow_two] at this
  refine (pow_le_pow_left' this 2).trans_eq ?_
  have k (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
  rw [mul_pow, k, k]

end Levels
open Levels RamanujanBound.Cusp Grand.Cusp Pointwise in
theorem sobolev_bound_of_hilbert (hil : HilbertPeterssonConvolutionStatement) : SobolevTypeConvolutionSupBound := by
  intro n hn β Ω x hβ hΩ
  have C := adelicAnalysis_aux_three_holds ℚ n
  obtain ⟨Θ, hΘ, hs⟩ : ∃ Θ : Set (G ℚ n), IsCompact Θ ∧ ∀ x ∈ unitsOff n ∅, β (rm x) ≠ 0 → x ∈ Θ := Arcs.CuspClassStability.exists_compact hβ
  obtain ⟨C₁, h₁⟩ := (hil n hn).cpt _ (hΩ.mul hΘ)
  have cβ : Continuous fun y : G ℚ n => β (rm y) := hβ.1.continuous.comp Arcs.CuspClassStability.continuous_realMat
  obtain ⟨L, hL⟩ := hΘ.exists_bound_of_continuousOn (cβ.mul (Grand.Edge.continuous_power ((x : ℂ) + (n - 1) / 2))).continuousOn
  let A : Set (G ℚ n) := {y | y ∈ unitsOff n ∅ ∧ β (rm y) ≠ 0}
  have mA : MeasurableSet A := (isOpen_unitsOff.inter (isOpen_ne_fun cβ continuous_const)).measurableSet
  have AΘ : A ⊆ Θ := fun y h => hs y h.1 h.2
  have fA : Measure.haar A ≠ ⊤ := ((measure_mono AΘ).trans_lt hΘ.measure_lt_top).ne
  refine ⟨L ^ 2 * (Measure.haar.real A * C₁), fun β' s T U f _ hle hx hf hT hU g hg => ?_⟩
  let a (y : G ℚ n) : G ℚ n := Spectrum.archGL (compArch y)
  have ca : Continuous a := Spectrum.continuous_archGL.comp continuous_compArch
  have ga y : glInfiniteComponent (a y) = glInfiniteComponent y ∧ ∀ v, gv v (a y) = 1 := ⟨Spectrum.compArch_archGL _, fun v => Spectrum.comp_archGL _⟩
  have mem (y : G ℚ n) : y ∈ unitsOff n ∅ ↔ ∀ v, gv v y ∈ KO v n := mem_unitsOff.trans ⟨fun h v => h v (by simp), fun h v _ => h v⟩
  let F (y : G ℚ n) : ℝ≥0∞ := ‖f (g * a y)‖ₑ
  have mF : Measurable F := (hf.cont.comp (continuous_const.mul ca)).measurable.enorm
  have e1 : ‖zInf β' s f g‖ₑ ≤ ‖L‖ₑ * ∫⁻ y in A, F y ∂Measure.haar := by
    have mU : MeasurableSet ((unitsOff n ∅ : Subgroup (G ℚ n)) : Set (G ℚ n)) := isOpen_unitsOff.measurableSet
    show ‖∫ y in ((unitsOff n ∅ : Subgroup (G ℚ n)) : Set (G ℚ n)), β' (rm y) * Grand.Edge.power (s + (n - 1) / 2) y * f (g * a y) ∂Measure.haar‖ₑ ≤ _
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_const_mul _ mF, ← lintegral_indicator mA, ← lintegral_indicator mU]
    refine lintegral_mono (Set.indicator_le fun y hy => ?_)
    by_cases h : β (rm y) = 0
    · have : β' (rm y) = 0 := norm_le_zero_iff.1 (by simpa [h] using hle (rm y))
      simp [this]
    · rw [Set.indicator_of_mem (show y ∈ A from ⟨hy, h⟩), enorm_mul]
      refine mul_le_mul_left (enorm_le_iff_norm_le.2 (le_trans ?_ ((hL y (hs y hy h)).trans (Real.le_norm_self L)))) _
      simp only [Pi.mul_apply, norm_mul, Grand.Edge.norm_power, add_re, hx, ofReal_re]
      exact mul_le_mul_of_nonneg_right (hle _) (Real.exp_pos _).le
  have e2 : (∫⁻ y in A, F y ^ 2 ∂Measure.haar) * ∏ v ∈ T, muAt n v (U v) ≤ .ofReal (C₁ * nrm f ^ 2) := by
    rw [← lintegral_indicator mA, ← lint_prod T (fun v h => ⟨(hU v h).1, (hU v h).2.1⟩) ((mF.pow_const 2).indicator mA)
      (fun y hy => (mem y).1 (Set.mem_of_indicator_ne_zero hy).1) fun v y z hz => ?_]
    · have i : IntegrableOn (fun y => ‖f y‖ ^ 2) _ Measure.haar := (hf.cont.norm.pow 2).continuousOn.integrableOn_compact (hΩ.mul hΘ)
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal (h₁ f hf))
      rw [ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun y => by positivity), ← lintegral_indicator (hΩ.mul hΘ).measurableSet,
        ← lintegral_mul_left_eq_self (Set.indicator (Ω * Θ) _) g, Set.indicator_indicator]
      refine lintegral_mono fun y => Set.indicator_le (g := fun y => Set.indicator (Ω * Θ) _ (g * y)) (fun y hy => ?_) y
      rw [Set.indicator_of_mem (Set.mul_mem_mul hg (AΘ hy.2)), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      have k v : gv v ((a y)⁻¹ * y) = gv v y := by simp [(ga y).2]
      have := fix_all hf.cont hT (y := (a y)⁻¹ * y) (by simp [(ga y).1]) (fun v _ => k v ▸ (mem y).1 hy.2.1 v)
        (fun v hv => k v ▸ (hU v hv).2.2 _ (hy.1 v hv)) (g * a y)
      rw [mul_assoc, mul_inv_cancel_left] at this
      rw [this]
    · have J := C.jF v z
      have e : glInfiniteComponent (y * finitePlaceEmbedding v z) = glInfiniteComponent y := by rw [map_mul, J.1, mul_one]
      have j : (finitePlaceEmbedding v z : G ℚ n) ∈ unitsOff n ∅ := (mem _).2 fun w => by
        by_cases d : w = v
        · subst d; rwa [J.2.1]
        · rw [J.2.2 w d]; exact one_mem _
      have e' : rm (y * finitePlaceEmbedding v z) = rm y := Grand.Jacquet.realMat_congr (congrArg Units.val e)
      have e'' : a (y * finitePlaceEmbedding v z) = a y := congrArg Spectrum.archGL e
      exact ind_congr (and_congr (Subgroup.mul_mem_cancel_right _ j) (by rw [e'])) (by simp only [F, e''])
  have e3 : ‖zInf β' s f g‖ₑ ^ 2 * ∏ v ∈ T, muAt n v (U v) ≤ ‖L‖ₑ ^ 2 * (Measure.haar A * .ofReal (C₁ * nrm f ^ 2)) := by
    have := cs (Measure.haar.restrict A) mF
    rw [Measure.restrict_apply_univ] at this
    calc _ ≤ ‖L‖ₑ ^ 2 * (Measure.haar A * ∫⁻ y in A, F y ^ 2 ∂Measure.haar) * ∏ v ∈ T, muAt n v (U v) :=
          mul_le_mul_left ((pow_le_pow_left' e1 2).trans (by rw [mul_pow]; exact mul_le_mul_right this _)) _
      _ ≤ _ := by rw [mul_assoc, mul_assoc]; exact mul_le_mul_right (mul_le_mul_right e2 _) _
  have p : 0 ≤ C₁ * nrm f ^ 2 := (integral_nonneg fun y => by positivity).trans (h₁ f hf)
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top fA ENNReal.ofReal_ne_top)) e3
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_prod, toReal_enorm, ENNReal.toReal_ofReal p, Real.norm_eq_abs, sq_abs, vol,
    Measure.real, mul_assoc] using this

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
