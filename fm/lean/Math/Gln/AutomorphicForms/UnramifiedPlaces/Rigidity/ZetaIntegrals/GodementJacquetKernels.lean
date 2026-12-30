import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.Statements
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.EulerProduct

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.Steinberg (AdicGeneralLinear)
open GeneralLinearForms.Arcs (Bump intAt muAt)
open Grand.Jacquet (RealMat realMat)
open GeneralLinearForms.Arcs.LocalHaarMeasure GeneralLinearForms.Arcs.MatrixEulerProduct
namespace Kern
variable {r : ℕ} {v : Pl ℚ}

instance instR1SpaceGvRat : R1Space (AdicGeneralLinear v r) := T2Space.r1Space

theorem shear {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : AdicGeneralLinear v r × AdicGeneralLinear v r → V} (hH : Integrable H ((muAt r v).prod (muAt r v))) :
    Integrable (fun g => ∫ x, H (x, x⁻¹ * g) ∂muAt r v) (muAt r v) ∧
      ∫ g, ∫ x, H (x, x⁻¹ * g) ∂muAt r v ∂muAt r v = ∫ p, H p ∂(muAt r v).prod (muAt r v) := by
  have mp := measurePreserving_prod_inv_mul (muAt r v) (muAt r v)
  have hi := mp.integrable_comp_of_integrable hH
  have h3 := integral_map mp.measurable.aemeasurable (mp.map_eq.symm ▸ hH.aestronglyMeasurable)
  rw [mp.map_eq] at h3
  exact ⟨hi.integral_prod_right, (integral_prod_symm _ hi).symm.trans h3.symm⟩

theorem isIntegralAt_mul₂ {x y : AdicGeneralLinear v r} (hx : IsIntegralAt₂ x) (hy : IsIntegralAt₂ y) : IsIntegralAt₂ (x * y) := fun i j => by
  rw [Units.val_mul, Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun l _ => by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hx _ _)).trans (hy _ _)

theorem one_lt_q (v : Pl ℚ) : 1 < q v := lt_of_lt_of_le one_lt_two (Arcs.FinitePlaceFourierBounds.two_le v)
theorem norm_det (x : AdicGeneralLinear v r) : ‖x.val.det‖ = q v ^ (-ordDet x) := Arcs.FinitePlaceFourierBounds.norm_ord (det_ne x)

theorem ord_mul (x y : AdicGeneralLinear v r) : ordDet (x * y) = ordDet x + ordDet y := by
  have h := norm_det (x * y)
  have h0 := zero_lt_one.trans (one_lt_q v)
  rw [Units.val_mul, det_mul, norm_mul, norm_det, norm_det, ← zpow_add₀ h0.ne'] at h
  have := zpow_right_injective₀ h0 (one_lt_q v).ne' h
  omega

theorem ord_ge {x : AdicGeneralLinear v r} (h : IsIntegralAt₂ x) : 0 ≤ ordDet x := ord_nonneg (det_ne x) (norm_det_le _ h)

theorem mem_maximalCompact_iff_integral₂ {x : AdicGeneralLinear v r} : x ∈ KO v r ↔ IsIntegralAt₂ x ∧ ordDet x = 0 :=
  (mem_K (x := x)).trans (and_congr_right fun _ => ⟨ord_unit, fun h => by rw [norm_det, h, neg_zero, zpow_zero]⟩)

theorem isOpen_maximalCompact₅ : IsOpen (KO v r : Set (AdicGeneralLinear v r)) := RamanujanBound.Cusp.Bounded.isOpen_maximalCompact

theorem isIntegralAt_mul_left_iff {x : AdicGeneralLinear v r} (h : x ∈ KO v r) (g : AdicGeneralLinear v r) : IsIntegralAt₂ (x * g) ↔ IsIntegralAt₂ g :=
  ⟨fun H => by simpa using isIntegralAt_mul₂ (mem_maximalCompact_iff_integral₂.1 (inv_mem h)).1 H, isIntegralAt_mul₂ (mem_maximalCompact_iff_integral₂.1 h).1⟩
theorem isIntegralAt_mul_right_iff {x : AdicGeneralLinear v r} (h : x ∈ KO v r) (g : AdicGeneralLinear v r) : IsIntegralAt₂ (g * x) ↔ IsIntegralAt₂ g :=
  ⟨fun H => by simpa using isIntegralAt_mul₂ H (mem_maximalCompact_iff_integral₂.1 (inv_mem h)).1, fun H => isIntegralAt_mul₂ H (mem_maximalCompact_iff_integral₂.1 h).1⟩
theorem ord_left {x : AdicGeneralLinear v r} (h : x ∈ KO v r) (g : AdicGeneralLinear v r) : ordDet (x * g) = ordDet g := by rw [ord_mul, (mem_maximalCompact_iff_integral₂.1 h).2, zero_add]
theorem ord_right {x : AdicGeneralLinear v r} (h : x ∈ KO v r) (g : AdicGeneralLinear v r) : ordDet (g * x) = ordDet g := by rw [ord_mul, (mem_maximalCompact_iff_integral₂.1 h).2, add_zero]

theorem lc {α : Type} {f : AdicGeneralLinear v r → α} (h : ∀ x ∈ KO v r, ∀ g, f (g * x) = f g) : IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ (KO v r : Set (AdicGeneralLinear v r)) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (isOpen_maximalCompact₅.mem_nhds (by simp))
  filter_upwards [this] with y hy
  rw [← h _ hy x, mul_inv_cancel_left]

theorem cpt (j : ℤ) : IsCompact {x : AdicGeneralLinear v r | IsIntegralAt₂ x ∧ ordDet x = j} := by
  have h1 : IsCompact (tsupport (Arcs.truncatedLocalMatrixCharacter (r := r) v 0) ∩ {x | ‖x‖ ≤ 1 ∧ ‖(of x).det‖ = q v ^ (-j)}) :=
    (Arcs.FinitePlaceFourierBounds.isStep_localMatrixCharacter 0).compact.isCompact.inter_right
      ((isClosed_le continuous_norm continuous_const).inter (isClosed_eq continuous_det_of.norm continuous_const))
  have h0 := zero_lt_one.trans (one_lt_q v)
  have h2 := openEmb.isInducing.isCompact_preimage' h1 (by
    rw [range_val]
    intro x hx e
    have := hx.2.2
    rw [e, norm_zero] at this
    exact (zpow_pos h0 _).ne this)
  convert h2 using 1
  ext x
  constructor
  · rintro ⟨a, b⟩
    have a' : ‖(of.symm x.val : Arcs.Mv r v)‖ ≤ 1 := norm_iff.2 a
    exact ⟨subset_tsupport _ (by rw [Function.mem_support, truncatedLocalMatrixCharacter_zero₂, ite_eq_left a']; exact one_ne_zero), a', b ▸ norm_det x⟩
  · rintro ⟨-, a, b⟩
    exact ⟨norm_iff.1 a, neg_injective (zpow_right_injective₀ h0 (one_lt_q v).ne' ((norm_det x).symm.trans b))⟩

theorem step_of {f : AdicGeneralLinear v r → ℂ} (h : ∀ x ∈ KO v r, ∀ g, f (g * x) = f g) (hs : ∀ g, f g ≠ 0 → IsIntegralAt₂ g) (j : ℤ) :
    Step fun g : AdicGeneralLinear v r => if ordDet g = j then f g else 0 := by
  refine ⟨lc fun x hx g => by rw [ord_right hx, h x hx], HasCompactSupport.intro (cpt j) fun g hg => ?_⟩
  split_ifs with e
  · by_contra c
    exact hg ⟨hs g c, e⟩
  · rfl

def one (c : ℂ) (x : AdicGeneralLinear v r) : ℂ := if IsIntegralAt₂ x then c ^ (ordDet x).toNat else 0

theorem one_supp {c : ℂ} {x : AdicGeneralLinear v r} (h : one c x ≠ 0) : IsIntegralAt₂ x := by
  by_contra e
  exact h (ite_eq_right e)

variable (c : ℕ → ℂ)
theorem godementJacquetKernel_succ (i : ℕ) (g : AdicGeneralLinear v r) : kv v c (i + 1) g = ∫ x, one (c i) x * kv v c i (x⁻¹ * g) ∂muAt r v := by
  rw [kv, Arcs.LocalHaarMeasure.int]
  simp only [one, ite_mul, zero_mul]

theorem isIntegralAt_of_godementJacquetKernel_ne_zero : ∀ (i : ℕ) (g : AdicGeneralLinear v r), kv v c i g ≠ 0 → IsIntegralAt₂ g
  | 0, g, h => by
    rw [kv] at h
    by_contra e
    exact h (ite_eq_right fun d => e (mem_maximalCompact_iff_integral₂.1 d).1)
  | i + 1, g, h => by
    by_contra e
    refine h ((godementJacquetKernel_succ c i g).trans ((integral_congr_ae (.of_forall fun x => ?_)).trans (integral_zero _ _)))
    by_contra d
    exact e (by simpa using isIntegralAt_mul₂ (one_supp (left_ne_zero_of_mul d)) (isIntegralAt_of_godementJacquetKernel_ne_zero i _ (right_ne_zero_of_mul d)))

theorem kv_mul_right_invariant : ∀ (i : ℕ), ∀ x ∈ KO v r, ∀ g : AdicGeneralLinear v r, kv v c i (g * x) = kv v c i g
  | 0, x, h, g => by simp only [kv, (KO v r).mul_mem_cancel_right h]
  | i + 1, x, h, g => by simp only [godementJacquetKernel_succ, ← mul_assoc, kv_mul_right_invariant i x h]

theorem kv_mul_left_invariant : ∀ (i : ℕ), ∀ x ∈ KO v r, ∀ g : AdicGeneralLinear v r, kv v c i (x * g) = kv v c i g
  | 0, x, h, g => by simp only [kv, (KO v r).mul_mem_cancel_left h]
  | i + 1, x, h, g => by
    rw [godementJacquetKernel_succ, godementJacquetKernel_succ, ← integral_mul_left_eq_self _ x]
    simp only [one, isIntegralAt_mul_left_iff h, ord_left h, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem ord_one : ordDet (1 : AdicGeneralLinear v r) = 0 := (mem_maximalCompact_iff_integral₂.1 (one_mem _)).2

theorem integral_indicator_maximalCompact : ∫ x, (if x ∈ KO v r then (1 : ℝ) else 0) ∂muAt r v = 1 := by
  have := integral_indicator_one (μ := muAt r v) (isOpen_maximalCompact₅ (v := v) (r := r)).measurableSet
  rw [Measure.real, show muAt r v (KO v r : Set (AdicGeneralLinear v r)) = 1 from Arcs.LocalHaarMeasure.one, ENNReal.toReal_one] at this
  exact this

theorem kv_eq_one_of_mem_KO : ∀ (i : ℕ), ∀ x ∈ KO v r, kv v c i x = 1
  | 0, x, h => by rw [kv, ite_eq_left h]
  | i + 1, x, h => by
    rw [godementJacquetKernel_succ, ← ofReal_one, ← integral_indicator_maximalCompact (v := v) (r := r), ← integral_complex_ofReal]
    congr 1
    funext y
    rw [kv_mul_right_invariant c i x h]
    split_ifs with e
    · simp [one, mem_maximalCompact_iff_integral₂.1 e, kv_eq_one_of_mem_KO i _ (inv_mem e)]
    · by_contra d
      have d' : one (c i) y * kv v c i y⁻¹ ≠ 0 := by simpa using d
      have a := one_supp (left_ne_zero_of_mul d')
      have b := ord_ge (isIntegralAt_of_godementJacquetKernel_ne_zero c i _ (right_ne_zero_of_mul d'))
      have := ord_mul y y⁻¹
      rw [mul_inv_cancel, ord_one] at this
      exact e (mem_maximalCompact_iff_integral₂.2 ⟨a, by have := ord_ge a; omega⟩)

theorem kv_const_mul_coefficients (X : ℂ) : ∀ (i : ℕ) (g : AdicGeneralLinear v r), kv v (fun l => X * c l) i g = X ^ (ordDet g).toNat * kv v c i g
  | 0, g => by
    rw [kv, kv]
    split_ifs with e
    · simp [(mem_maximalCompact_iff_integral₂.1 e).2]
    · simp
  | i + 1, g => by
    rw [godementJacquetKernel_succ, godementJacquetKernel_succ, ← integral_const_mul]
    congr 1
    funext x
    rw [kv_const_mul_coefficients X i]
    by_cases a : IsIntegralAt₂ x
    · by_cases b : kv v c i (x⁻¹ * g) = 0
      · simp [b]
      · have h1 := ord_ge a
        have h2 := ord_ge (isIntegralAt_of_godementJacquetKernel_ne_zero c i _ b)
        have h3 := ord_mul x (x⁻¹ * g)
        rw [mul_inv_cancel_left] at h3
        rw [h3, Int.toNat_add h1 h2, one, one, ite_eq_left a, ite_eq_left a]
        ring
    · simp [one, a]

theorem continuous_kv (i : ℕ) : Continuous (kv v c i : AdicGeneralLinear v r → ℂ) := (lc (kv_mul_right_invariant c i)).continuous

theorem intAt_kv_succ_eq_sum_ordDet (i e : ℕ) (F : AdicGeneralLinear v r → ℂ) (hF : Continuous F) : (intAt fun g : AdicGeneralLinear v r => if ordDet g = e then kv v c (i + 1) g * F g else 0) =
    ∑ j ∈ Finset.range (e + 1), c i ^ j * intAt fun x : AdicGeneralLinear v r => if IsIntegralAt₂ x ∧ ordDet x = j then
      intAt fun g : AdicGeneralLinear v r => if ordDet g = (e - j : ℕ) then kv v c i g * F (x * g) else 0 else 0 := by
  let A (j : ℕ) (x : AdicGeneralLinear v r) : ℂ := if ordDet x = j then one 1 x else 0
  let B (j : ℕ) (x : AdicGeneralLinear v r) : ℂ := if ordDet x = j then kv v c i x else 0
  have hA (j) : Step (A j) := step_of (fun x h g => by simp only [one, isIntegralAt_mul_right_iff h, one_pow]) (fun _ => one_supp) _
  have hB (j) : Step (B j) := step_of (kv_mul_right_invariant c i) (isIntegralAt_of_godementJacquetKernel_ne_zero c i) _
  let H (j : ℕ) (p : AdicGeneralLinear v r × AdicGeneralLinear v r) : ℂ := c i ^ j * (A j p.1 * (B (e - j) p.2 * F (p.1 * p.2)))
  have hH (j) : Integrable (H j) ((muAt r v).prod (muAt r v)) := by
    refine Integrable.const_mul (Continuous.integrable_of_hasCompactSupport
      (((hA j).1.continuous.comp continuous_fst).mul (((hB _).1.continuous.comp continuous_snd).mul (hF.comp continuous_mul))) ?_) _
    refine HasCompactSupport.intro ((hA j).2.isCompact.prod (hB (e - j)).2.isCompact) fun p hp => ?_
    by_contra d
    exact hp ⟨subset_tsupport _ (left_ne_zero_of_mul d), subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul d))⟩
  have h1 := (shear (integrable_finsetSum (Finset.range (e + 1)) fun j _ => hH j)).2
  rw [integral_finsetSum _ fun j _ => hH j] at h1
  simp only [Arcs.LocalHaarMeasure.int]
  refine Eq.trans ?_ (h1.trans (Finset.sum_congr rfl fun j _ => ?_))
  · congr 1
    funext g
    have key (x : AdicGeneralLinear v r) : ∑ j ∈ Finset.range (e + 1), H j (x, x⁻¹ * g) = if ordDet g = e then one (c i) x * kv v c i (x⁻¹ * g) * F g else 0 := by
      simp only [H, A, B, mul_inv_cancel_left]
      by_cases a : IsIntegralAt₂ x
      swap
      · simp [one, a]
      by_cases b : kv v c i (x⁻¹ * g) = 0
      · simp [b]
      have h1 := ord_ge a
      have h2 := ord_ge (isIntegralAt_of_godementJacquetKernel_ne_zero c i _ b)
      have h3 := ord_mul x (x⁻¹ * g)
      rw [mul_inv_cancel_left] at h3
      split_ifs with d
      · rw [Finset.sum_eq_single (ordDet x).toNat, ite_eq_left (by omega), ite_eq_left (by omega), one, one, ite_eq_left a, ite_eq_left a]
        · ring
        · intro j _ hj
          rw [ite_eq_right (by omega), zero_mul, mul_zero]
        · intro hj
          exact absurd (Finset.mem_range.2 (by omega)) hj
      · refine Finset.sum_eq_zero fun j hj => ?_
        have := Finset.mem_range.1 hj
        by_cases t : ordDet x = j
        · rw [ite_eq_right (show ¬ordDet (x⁻¹ * g) = (e - j : ℕ) by omega), zero_mul, mul_zero, mul_zero]
        · rw [ite_eq_right t, zero_mul, mul_zero]
    simp only [key]
    split_ifs
    · rw [integral_mul_const, godementJacquetKernel_succ]
    · simp
  · rw [integral_prod _ (hH j)]
    simp only [H, integral_const_mul]
    congr 2
    funext x
    by_cases a : IsIntegralAt₂ x <;> by_cases b : ordDet x = j <;> simp [A, B, one, a, b]

theorem apow_mul_eq_mul_apow (s : ℂ) (x y : AdicGeneralLinear v r) : absPow₂ s (x * y) = absPow₂ s x * absPow₂ s y := by
  rw [absPow₂, absPow₂, absPow₂, Units.val_mul, det_mul, norm_mul, ofReal_mul, mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]

theorem absPow_eq_power (s : ℂ) (x : AdicGeneralLinear v r) : absPow₂ s x = Grand.Edge.power s (finitePlaceEmbedding v x : G ℚ r) :=
  ((Grand.Jacquet.power_eq s _).trans (congrArg (fun t : ℝ => (t : ℂ) ^ s) (Grand.Jacquet.detNorm_matrixAt x))).symm

theorem apow_eq_qs_zpow_ordDet (s : ℂ) (x : AdicGeneralLinear v r) : absPow₂ s x = qs v s ^ ordDet x := cpow_ord (det_ne x)

theorem continuous_apow_kernel (s : ℂ) : Continuous (absPow₂ s : AdicGeneralLinear v r → ℂ) :=
  (lc fun x h g => by rw [apow_eq_qs_zpow_ordDet, apow_eq_qs_zpow_ordDet, ord_right h]).continuous

theorem localKernel_localMatrixCharacter_eq₂ (a s : ℂ) : localZetaIntegrand₂ (Arcs.truncatedLocalMatrixCharacter (r := r) v 0) a s = fun x => one a x * absPow₂ s x := by
  funext x
  rw [localZetaIntegrand₂, truncatedLocalMatrixCharacter_zero₂, absPow_eq_power, one, ite_mul, one_mul, zero_mul]
  exact congrArg₂ _ (if_congr norm_iff rfl rfl) rfl

theorem one_int {a s : ℂ} (ha : ‖a‖ ≤ 1) (hs : r ≤ s.re) : Integrable (fun x : AdicGeneralLinear v r => one a x * absPow₂ s x) (muAt r v) :=
  localKernel_localMatrixCharacter_eq₂ (r := r) (v := v) a s ▸ integrable_kloc (Arcs.FinitePlaceFourierBounds.isStep_localMatrixCharacter 0) ha hs

theorem kv_succ_mul_apow_eq_integral (i : ℕ) (s : ℂ) (g : AdicGeneralLinear v r) :
    kv v c (i + 1) g * absPow₂ s g = ∫ x, one (c i) x * absPow₂ s x * (kv v c i (x⁻¹ * g) * absPow₂ s (x⁻¹ * g)) ∂muAt r v := by
  rw [godementJacquetKernel_succ, ← integral_mul_const]
  congr 1
  funext x
  have := apow_mul_eq_mul_apow s x (x⁻¹ * g)
  rw [mul_inv_cancel_left] at this
  rw [this]; ring

variable {c}
theorem kv_mass_le_pow (hc : ∀ l, ‖c l‖ ≤ 1) {s : ℂ} (hs : r ≤ s.re) : ∀ i : ℕ, Integrable (fun g : AdicGeneralLinear v r => kv v c i g * absPow₂ s g) (muAt r v) ∧
    ∫ g, ‖kv v c i g * absPow₂ s g‖ ∂muAt r v ≤ (∫ g : AdicGeneralLinear v r, ‖one 1 g * absPow₂ s g‖ ∂muAt r v) ^ i
  | 0 => by
    constructor
    · refine ((continuous_kv c 0).mul (continuous_apow_kernel s)).integrable_of_hasCompactSupport (HasCompactSupport.intro (cpt 0) fun g hg => ?_)
      show kv v c 0 g * absPow₂ s g = 0
      rw [kv, ite_eq_right (mt mem_maximalCompact_iff_integral₂.1 hg), zero_mul]
    · rw [pow_zero, ← integral_indicator_maximalCompact (v := v) (r := r)]
      refine le_of_eq (congrArg _ (funext fun g => ?_))
      rw [kv]
      split_ifs with e
      · simp [apow_eq_qs_zpow_ordDet, (mem_maximalCompact_iff_integral₂.1 e).2]
      · simp
  | i + 1 => by
    obtain ⟨h1, h2⟩ := kv_mass_le_pow hc hs i
    have h3 := (one_int (v := v) (hc i) hs).mul_prod h1
    simp only [kv_succ_mul_apow_eq_integral]
    refine ⟨(shear h3).1, ?_⟩
    refine (integral_mono (shear h3).1.norm (shear h3.norm).1 fun g => norm_integral_le_integral_norm _).trans ((shear h3.norm).2.trans_le ?_)
    simp only [norm_mul (_ * _) (_ * _)]
    rw [integral_prod_mul (fun x => ‖one (c i) x * absPow₂ s x‖) fun x => ‖kv v c i x * absPow₂ s x‖, pow_succ']
    refine mul_le_mul (integral_mono (one_int (hc i) hs).norm (one_int norm_one.le hs).norm fun x => ?_) h2
      (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
    have := norm_kloc_le (Ψ := Arcs.truncatedLocalMatrixCharacter (r := r) v 0) (z := s) (hc i) x
    rwa [localKernel_localMatrixCharacter_eq₂, localKernel_localMatrixCharacter_eq₂] at this

theorem intAt_kv_succ_mul_apow_convolution (hc : ∀ l, ‖c l‖ ≤ 1) {s : ℂ} (hs : r ≤ s.re) (i : ℕ) (F : AdicGeneralLinear v r → ℂ) (hF : Continuous F) {C : ℝ} (hC : ∀ g, ‖F g‖ ≤ C) :
    (intAt fun g : AdicGeneralLinear v r => kv v c (i + 1) g * absPow₂ s g * F g) = intAt fun x : AdicGeneralLinear v r =>
      if IsIntegralAt₂ x then c i ^ (ordDet x).toNat * absPow₂ s x * intAt fun g : AdicGeneralLinear v r => kv v c i g * absPow₂ s g * F (x * g) else 0 := by
  have hm : Measurable fun p : AdicGeneralLinear v r × AdicGeneralLinear v r => F (p.1 * p.2) := hF.measurable.comp measurable_mul
  have h3 := ((one_int (v := v) (hc i) hs).mul_prod (kv_mass_le_pow (v := v) hc hs i).1).mul_bdd (c := C) hm.aestronglyMeasurable (.of_forall fun _ => hC _)
  have h4 := (shear h3).2
  rw [integral_prod _ h3] at h4
  simp only [mul_inv_cancel_left, integral_mul_const, ← kv_succ_mul_apow_eq_integral] at h4
  simp only [Arcs.LocalHaarMeasure.int]
  refine h4.trans (congrArg _ (funext fun x => ?_))
  simp only [mul_assoc (one (c i) x * absPow₂ s x), integral_const_mul]
  simp only [one, ite_mul, zero_mul]

end Kern
open Kern in
theorem godementJacquetKernelStatement_holds : GodementJacquetKernelStatement := fun r _ v c i =>
  ⟨fun x h => ⟨kv_eq_one_of_mem_KO c i x h, fun g => ⟨kv_mul_left_invariant c i x h g, kv_mul_right_invariant c i x h g⟩⟩, isIntegralAt_of_godementJacquetKernel_ne_zero c i, step_of (kv_mul_right_invariant c i) (isIntegralAt_of_godementJacquetKernel_ne_zero c i),
    fun X => kv_const_mul_coefficients c X i, intAt_kv_succ_eq_sum_ordDet c i, fun hc _ hs => ⟨(kv_mass_le_pow hc (by linarith) i).1, fun F hF ⟨_, hC⟩ => intAt_kv_succ_mul_apow_convolution hc (by linarith) i F hF hC⟩⟩

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
