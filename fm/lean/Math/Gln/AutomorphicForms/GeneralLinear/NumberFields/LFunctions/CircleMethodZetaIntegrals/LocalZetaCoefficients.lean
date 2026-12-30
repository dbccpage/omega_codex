import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.CuspFormComparison
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.LaurentPolynomials

noncomputable section
namespace GeneralLinearForms.Arcs.LocalZetaIntegralTheory
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Matrix Filter Topology GeneralLinearForms.Main.Top
open MeasureTheory hiding integral
open GeneralLinearForms.LocalZetaFunction (eulerPolynomial₃ PrincipalCongruenceSubgroup₉)
open scoped Classical ENNReal ComplexConjugate
variable {E : Type} [Field E] [NumberField E] {r : ℕ} {v : Place E}

abbrev LocalGeneralLinear₂ (r : ℕ) (v : Place E) := GL (Fin r) (Loc v)

instance : R1Space (LocalGeneralLinear₂ r v) := T2Space.r1Space
instance : IsFiniteMeasureOnCompacts (volume : Measure (Mv r v)) :=
  @Measure.instIsFiniteMeasureOnCompactsForallVolumeOfSigmaFinite _ _ _ _ _ (fun _ => inferInstance) fun _ => inferInstance

def uk (Ψ : Mv r v → ℂ) (e : ℤ) (x : LocalGeneralLinear₂ r v) : ℂ :=
  if ordAt x.1.det = e then Ψ (of.symm x.1) * (‖x.1.det‖ ^ (((r : ℝ) - 1) / 2) : ℝ) else 0
def yk (β : Multiset ℂ) (Ψ : Mv r v → ℂ) (e : ℤ) (x : LocalGeneralLinear₂ r v) : ℂ := ∑ i ∈ Finset.range (β.card + 1), (eulerPolynomial₃ β).coeff i * uk Ψ (e - i) x

theorem q_two (v : Place E) : (2 : ℝ) ≤ pnorm v := (numberFieldPlaces_residueCard_holds E).1 v

theorem ord_iff {x : Loc v} (hx : x ≠ 0) (e : ℤ) : ordAt x = e ↔ Valued.v x = WithZero.exp (-e) := by
  have h := WithZero.exp_log ((Valuation.ne_zero_iff Valued.v).2 hx)
  refine ⟨fun h1 => by rw [← h1, ordAt, neg_neg, h], fun h1 => by rw [ordAt, h1, WithZero.log_exp, neg_neg]⟩

theorem ord_iff' {x : Loc v} (hx : x ≠ 0) (e : ℤ) : ordAt x = e ↔ ‖x‖ = (pnorm v : ℝ) ^ (-e) :=
  (ord_iff hx e).trans (((adelic_analysis_basis_statement E).nrm v x).2.1 e)

theorem det_ne (x : LocalGeneralLinear₂ r v) : x.1.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero

theorem norm_det (x : LocalGeneralLinear₂ r v) : ‖x.1.det‖ = (pnorm v : ℝ) ^ (-ordAt x.1.det) := (ord_iff' (det_ne x) _).1 rfl

theorem cont_det : Continuous fun x : LocalGeneralLinear₂ r v => x.1.det := Units.continuous_val.matrix_det

theorem lc_norm : IsLocallyConstant fun x : LocalGeneralLinear₂ r v => ‖x.1.det‖ := by
  have : IsUltrametricDist (Loc v) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => (((adelic_analysis_basis_statement E).nrm v x).2.2 y).2
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have : ∀ᶠ y in 𝓝 x, ‖y.1.det - x.1.det‖ < ‖x.1.det‖ :=
    ((cont_det.sub continuous_const).norm.continuousAt (x := x)).eventually_lt continuousAt_const (by simpa using det_ne x)
  filter_upwards [this] with y hy
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hy.ne
  rwa [sub_add_cancel, max_eq_right hy.le] at this

theorem lc_ord : IsLocallyConstant fun x : LocalGeneralLinear₂ r v => ordAt x.1.det := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [lc_norm.eventually_eq x] with y hy
  rw [ord_iff' (det_ne y), hy, norm_det]

theorem lc_val {Ψ : Mv r v → ℂ} (h : IsStep Ψ) : IsLocallyConstant fun x : LocalGeneralLinear₂ r v => Ψ (of.symm x.1) :=
  h.1.comp_continuous (show Continuous fun x : LocalGeneralLinear₂ r v => x.1 from Units.continuous_val)

theorem emb_val : IsEmbedding (fun x : LocalGeneralLinear₂ r v => x.1) := by
  refine Units.isEmbedding_val_mk' (M := Matrix (Fin r) (Fin r) (Loc v)) (f := (·⁻¹)) (fun x hx => (continuousAt_matrix_inv x ?_).continuousWithinAt) fun u => (Matrix.coe_units_inv u).symm
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).1 hx).ne_zero

theorem isStep_localZetaCoeff {Ψ : Mv r v → ℂ} (h : IsStep Ψ) (e : ℤ) : IsStep (uk Ψ e) := by
  refine ⟨(lc_ord.prodMk ((lc_val h).prodMk lc_norm)).comp fun p => if p.1 = e then p.2.1 * (p.2.2 ^ (((r : ℝ) - 1) / 2) : ℝ) else 0, ?_⟩
  have hq : (0 : ℝ) < pnorm v := by linarith [q_two v]
  have c : IsCompact (tsupport Ψ ∩ {x | ‖(of x).det‖ = (pnorm v : ℝ) ^ (-e)}) :=
    h.2.isCompact.inter_right (isClosed_eq (Continuous.matrix_det continuous_id).norm continuous_const)
  refine HasCompactSupport.intro (emb_val.isInducing.isCompact_preimage' c ?_) fun x hx => ?_
  · rintro x ⟨-, hx⟩
    have : IsUnit (of x) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (norm_ne_zero_iff.1 (hx.trans_ne (zpow_pos hq _).ne')))
    exact ⟨this.unit, rfl⟩
  · unfold uk
    split_ifs with h1
    · rw [image_eq_zero_of_notMem_tsupport (x := of.symm x.1) fun h2 => hx ⟨h2, (ord_iff' (det_ne x) e).1 h1⟩, zero_mul]
    · rfl

theorem step_zero : IsStep (0 : LocalGeneralLinear₂ r v → ℂ) := ⟨IsLocallyConstant.const _, HasCompactSupport.zero⟩
theorem step_add {y y' : LocalGeneralLinear₂ r v → ℂ} (h : IsStep y) (h' : IsStep y') : IsStep fun x => y x + y' x := ⟨h.1.add h'.1, h.2.add h'.2⟩
theorem step_mul {y : LocalGeneralLinear₂ r v → ℂ} (c : ℂ) (h : IsStep y) : IsStep fun x => c * y x := ⟨h.1.comp (c * ·), h.2.mul_left⟩
theorem step_inv {y : LocalGeneralLinear₂ r v → ℂ} (h : IsStep y) : IsStep fun x => y x⁻¹ :=
  ⟨h.1.comp_continuous continuous_inv, h.2.comp_homeomorph (Homeomorph.inv _)⟩

theorem isStep_normalizedZetaCoeff (β : Multiset ℂ) {Ψ : Mv r v → ℂ} (h : IsStep Ψ) (e : ℤ) : IsStep (yk β Ψ e) := by
  unfold yk
  induction Finset.range (β.card + 1) using Finset.induction_on with
  | empty => exact step_zero
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact step_add (step_mul _ (isStep_localZetaCoeff h _)) ih

theorem ord_low {Ψ : Mv r v → ℂ} (h : IsStep Ψ) : ∃ e₀ : ℤ, ∀ x : LocalGeneralLinear₂ r v, Ψ (of.symm x.1) ≠ 0 → e₀ ≤ ordAt x.1.det := by
  obtain ⟨C, hC⟩ := h.2.isCompact.exists_bound_of_continuousOn (f := fun x : Mv r v => (of x).det) (Continuous.matrix_det continuous_id).continuousOn
  have hq : (1 : ℝ) < pnorm v := by linarith [q_two v]
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt C hq
  refine ⟨-N, fun x hx => ?_⟩
  have h1 : ‖x.1.det‖ ≤ C := hC _ (subset_tsupport _ hx)
  rw [norm_det] at h1
  have := (zpow_lt_zpow_iff_right₀ hq).1 (h1.trans_lt (hN.trans_eq (zpow_natCast _ _).symm))
  omega

theorem exists_yk_eq_zero_of_lt {Ψ : Mv r v → ℂ} (h : IsStep Ψ) : ∃ e₀ : ℤ, ∀ β, ∀ e < e₀, yk β Ψ e = 0 := by
  obtain ⟨e₀, h0⟩ := ord_low h
  refine ⟨e₀, fun β e he => funext fun x => Finset.sum_eq_zero fun i _ => ?_⟩
  unfold uk
  split_ifs with h1
  · rw [show Ψ (of.symm x.1) = 0 from by_contra fun h2 => by have := h0 x h2; omega]; simp
  · simp

theorem int_step (H : St_haar E) {y F : LocalGeneralLinear₂ r v → ℂ} (h : IsStep y) (hF : Continuous F) : Integrable (fun x => y x * F x) (muAt r v) := by
  have := (H.haar r v).1
  exact (h.1.continuous.mul hF).integrable_of_hasCompactSupport h.2.mul_right

theorem int_zeta (H : St_haar E) (pos : 0 < r) {Ψ : Mv r v → ℂ} (h : IsStep Ψ) {X : ℂ} (hX0 : X ≠ 0) (hX : ‖X‖ * (pnorm v : ℝ) ^ r ≤ 1) :
    Integrable (fun x : LocalGeneralLinear₂ r v => Ψ (of.symm x.1) * X ^ ordAt x.1.det * (‖x.1.det‖ ^ (((r : ℝ) - 1) / 2) : ℝ)) (muAt r v) := by
  have hq : (1 : ℝ) < pnorm v := by linarith [q_two v]
  have hq0 : (0 : ℝ) < pnorm v := by linarith
  obtain ⟨e₀, h0⟩ := ord_low h
  have i0 : Integrable (fun x : LocalGeneralLinear₂ r v => ‖Ψ (of.symm x.1)‖ * ‖x.1.det‖ ^ r) (muAt r v) := by
    refine ⟨((lc_val h).continuous.norm.mul (cont_det.norm.pow r)).measurable.aestronglyMeasurable, ?_⟩
    have := H.le r v fun x => ‖Ψ x‖ₑ
    have i1 : Integrable Ψ := h.1.continuous.integrable_of_hasCompactSupport h.2
    refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) (this.trans_lt (ENNReal.mul_lt_top (by simp) i1.2))
    simp
  set a : ℝ := ‖X‖ * (pnorm v : ℝ) ^ (((r : ℝ) + 1) / 2) with ha
  have a0 : 0 < a := by have := norm_pos_iff.2 hX0; positivity
  have a1 : a ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hX
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hq.le ?_
    have : (1 : ℝ) ≤ r := by exact_mod_cast pos
    linarith
  refine (i0.const_mul (a ^ e₀)).mono' ?_ (.of_forall fun x => ?_)
  · exact ((lc_ord.prodMk ((lc_val h).prodMk lc_norm)).comp fun p => p.2.1 * X ^ p.1 * (p.2.2 ^ (((r : ℝ) - 1) / 2) : ℝ)).continuous.measurable.aestronglyMeasurable
  by_cases hx : Ψ (of.symm x.1) = 0
  · simp [hx]
  have h1 := zpow_le_zpow_right_of_le_one₀ a0 a1 (h0 x hx)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h1 (by positivity))
  rw [norm_mul, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_det, ha, mul_zpow]
  generalize ordAt x.1.det = n
  rw [← Real.rpow_intCast (pnorm v : ℝ), ← Real.rpow_intCast ((pnorm v : ℝ) ^ _), ← Real.rpow_natCast, ← Real.rpow_mul hq0.le, ← Real.rpow_mul hq0.le, ← Real.rpow_mul hq0.le,
    show ((-n : ℤ) : ℝ) * (((r : ℝ) - 1) / 2) = ((r : ℝ) + 1) / 2 * n + ((-n : ℤ) : ℝ) * r by push_cast; ring, Real.rpow_add hq0]
  ring

theorem hasSum_localZetaCoeff (H : St_haar E) (pos : 0 < r) {Ψ : Mv r v → ℂ} (h : IsStep Ψ) {X : ℂ} (hX0 : X ≠ 0) (hX : ‖X‖ * (pnorm v : ℝ) ^ r ≤ 1)
    {F : LocalGeneralLinear₂ r v → ℂ} (hF : Continuous F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) : HasSum (fun e : ℤ => X ^ e * intAt fun x => uk Ψ e x * F x)
      (intAt fun x => Ψ (of.symm x.1) * X ^ ordAt x.1.det * (‖x.1.det‖ ^ (((r : ℝ) - 1) / 2) : ℝ) * F x) := by
  have i := (int_zeta H pos h hX0 hX).mul_bdd hF.measurable.aestronglyMeasurable (.of_forall hC)
  have hm : ∀ e : ℤ, MeasurableSet {x : LocalGeneralLinear₂ r v | ordAt x.1.det = e} := fun e => (lc_ord {e}).measurableSet
  have := hasSum_integral_iUnion hm (fun e e' hne => Set.disjoint_left.2 fun x h1 h2 => hne (h1.symm.trans h2)) i.integrableOn
  rw [show (⋃ e : ℤ, {x : LocalGeneralLinear₂ r v | ordAt x.1.det = e}) = Set.univ from Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨_, rfl⟩, Measure.restrict_univ] at this
  rw [H.int]
  convert this using 2 with e
  rw [H.int, ← integral_indicator (hm e), ← integral_const_mul]
  congr 1; funext x
  unfold uk
  by_cases hx : ordAt x.1.det = e
  · rw [if_pos hx, Set.indicator_of_mem (show x ∈ {x : LocalGeneralLinear₂ r v | ordAt x.1.det = e} from hx), hx]; ring
  · rw [if_neg hx, Set.indicator_of_notMem (show x ∉ {x : LocalGeneralLinear₂ r v | ordAt x.1.det = e} from hx)]; simp

theorem intAt_normalizedZetaCoeff_eq_sum (H : St_haar E) (β : Multiset ℂ) {Ψ : Mv r v → ℂ} (h : IsStep Ψ) (e : ℤ) {F : LocalGeneralLinear₂ r v → ℂ} (hF : Continuous F) :
    (intAt fun x => yk β Ψ e x * F x) = ∑ i ∈ Finset.range (β.card + 1), (eulerPolynomial₃ β).coeff i * intAt fun x => uk Ψ (e - i) x * F x := by
  simp only [H.int, yk, Finset.sum_mul, ← integral_const_mul, ← mul_assoc]
  exact integral_finset_sum _ fun i _ => int_step H (step_mul _ (isStep_localZetaCoeff h _)) hF

theorem hasSum_normalizedZetaCoeff (H : St_haar E) (pos : 0 < r) (β : Multiset ℂ) {Ψ : Mv r v → ℂ} (h : IsStep Ψ) {X : ℂ} (hX0 : X ≠ 0) (hX : ‖X‖ * (pnorm v : ℝ) ^ r ≤ 1)
    {F : LocalGeneralLinear₂ r v → ℂ} (hF : Continuous F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) : HasSum (fun e : ℤ => X ^ e * intAt fun x => yk β Ψ e x * F x)
      (pol β X * intAt fun x => Ψ (of.symm x.1) * X ^ ordAt x.1.det * (‖x.1.det‖ ^ (((r : ℝ) - 1) / 2) : ℝ) * F x) := by
  simp only [intAt_normalizedZetaCoeff_eq_sum H β h _ hF]
  exact ser_mul (t := fun e => intAt fun x => uk Ψ e x * F x) hX0 β (hasSum_localZetaCoeff H pos h hX0 hX hF hC)

end GeneralLinearForms.Arcs.LocalZetaIntegralTheory
