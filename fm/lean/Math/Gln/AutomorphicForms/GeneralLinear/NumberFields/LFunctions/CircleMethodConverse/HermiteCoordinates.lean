import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Cutoff

noncomputable section
namespace GeneralLinearForms.Arcs.PieriHermiteIntegrals
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r n : ℕ}

open RecursiveChain RamanujanBound.Lat
variable {v : Place E}

def tt (v : Place E) (μ : Fin n → ℤ) : GL (Fin n) (Loc v) := RamanujanBound.Lat.torus fun i => fin v (primeIdele v) ^ μ i

lemma norm_primeIdele_zpow (m : ℤ) : ‖((fin v (primeIdele v) ^ m : (Loc v)ˣ) : Loc v)‖ = (pnorm v : ℝ) ^ (-m) := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, fin_eq_ev, norm_ev_primeIdele, _root_.inv_zpow']

lemma tt_add (μ ν : Fin n → ℤ) : tt v (μ + ν) = tt v μ * tt v ν := by
  rw [tt, tt, tt, ← map_mul]; congr 1; ext i; simp [_root_.zpow_add]

lemma tt_zero : tt v (0 : Fin n → ℤ) = 1 := by
  rw [tt, ← map_one RamanujanBound.Lat.torus]; congr 1

lemma tt_sub (μ ν : Fin n → ℤ) : tt v (μ - ν) = tt v μ * (tt v ν)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, ← tt_add, sub_add_cancel]

lemma norm_det_tt (μ : Fin n → ℤ) : ‖(tt v μ).1.det‖ = (pnorm v : ℝ) ^ (-∑ i, μ i) := by
  rw [tt, torus_val, det_diagonal, ← Units.coe_prod, ← norm_primeIdele_zpow]
  congr 2
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, ih, _root_.zpow_add]

lemma upper_tt (y : Above n → Loc v) (δ : Fin n → ℤ) (i j : Fin n) :
    ‖(upper y * tt v δ).1 i j‖ = ‖(upper y).1 i j‖ * (pnorm v : ℝ) ^ (-δ j) := by
  rw [Units.val_mul, tt, torus_val, mul_diagonal, norm_mul, norm_primeIdele_zpow]

def box (v : Place E) (δ : Fin n → ℤ) : Set (Above n → Loc v) := {y | ∀ p : Above n, ‖y p‖ ≤ (pnorm v : ℝ) ^ δ p.1.2}

lemma int_upper_tt (y : Above n → Loc v) (δ : Fin n → ℤ) : (∀ i j, ‖(upper y * tt v δ).1 i j‖ ≤ 1) ↔ 0 ≤ δ ∧ y ∈ box v δ := by
  have h1 := one_lt_pnorm' v
  have h0 : (0 : ℝ) < pnorm v := by linarith
  simp only [upper_tt, _root_.zpow_neg, mul_inv_le_iff₀ (zpow_pos h0 _), one_mul]
  constructor
  · refine fun h => ⟨fun i => ?_, fun p => ?_⟩
    · have := h i i
      rwa [upper_self, norm_one, one_le_zpow_iff_right₀ h1] at this
    · have := h p.1.1 p.1.2
      rwa [upper_apply, dif_pos p.2] at this
  · rintro ⟨a, b⟩ i j
    rw [upper_apply]
    split_ifs with l e
    · exact b ⟨(i, j), l⟩
    · rw [norm_one]; exact one_le_zpow₀ h1.le (a j)
    · rw [norm_zero]; exact (zpow_pos h0 _).le

lemma det_upper_tt (y : Above n → Loc v) (δ : Fin n → ℤ) : ‖(upper y * tt v δ).1.det‖ = (pnorm v : ℝ) ^ (-∑ i, δ i) := by
  rw [Units.val_mul, det_mul, det_coe_upper, one_mul, norm_det_tt]

lemma upper_mem (y : Above n → Loc v) : upper y ∈ maximalCompact n v ↔ y ∈ box v 0 := by
  have := int_upper_tt y 0
  rw [tt_zero, mul_one] at this
  rw [mem_max, this, det_coe_upper]; simp

lemma uniq {y : Above n → Loc v} {δ : Fin n → ℤ} (h : upper y * tt v δ ∈ maximalCompact n v) : δ = 0 := by
  obtain ⟨a, b⟩ := mem_max.1 h
  have a := ((int_upper_tt y δ).1 a).1
  have := (ord_of_norm (det_upper_tt y δ)).symm.trans (ord_unit b)
  exact funext fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => a i).1 this i (Finset.mem_univ _)

lemma local_iwasawa_decomposition₂ (g : GL (Fin n) (Loc v)) : ∃ μ y, ∃ κ ∈ maximalCompact n v, g = tt v μ * upper y * κ := by
  obtain ⟨c, hc, t⟩ := Bessel.exists_triangular (matrixAt v g)
  have m : comp v c ∈ maximalCompact n v :=
    mem_unitsOff.1 (mem_unitsOff_empty.2 fun i j => ⟨(hc i j).1.2, (hc i j).2.2⟩) v (by simp)
  have t' : (g * comp v c).1.BlockTriangular id := fun i j l => by
    have := congrArg (ev v) (t l)
    rwa [← RamanujanBound.Cusp.comp_apply, map_mul, comp_matrixAt, map_zero] at this
  obtain ⟨a, y, e⟩ := Bessel.exists_diagGL t'
  have e1 : Bessel.diagGL a = RamanujanBound.Lat.torus a := Units.ext (by rw [Bessel.coe_diagGL, torus_val])
  set μ := fun i => ordAt (a i : Loc v)
  set u := fun i => (fin v (primeIdele v) ^ μ i)⁻¹ * a i
  have nu : ∀ i, ‖(u i : Loc v)‖ = 1 := fun i => by
    simp only [u]
    rw [Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv, norm_primeIdele_zpow, norm_ord (a i).ne_zero, inv_mul_cancel₀]
    exact (zpow_pos (pnorm_pos v) _).ne'
  have mu : RamanujanBound.Lat.torus u ∈ maximalCompact n v := by
    rw [mem_max, torus_val, det_diagonal, norm_prod]
    refine ⟨fun i j => ?_, by simp [nu]⟩
    rw [diagonal_apply]; split_ifs <;> simp [nu]
  have e2 : RamanujanBound.Lat.torus a = tt v μ * RamanujanBound.Lat.torus u := by
    rw [tt, ← map_mul]; congr 1; ext i; simp [u]
  rw [e1, e2, mul_assoc, Whittaker.torus_upper] at e
  exact ⟨μ, _, _, mul_mem mu (inv_mem m), by rw [← mul_assoc, eq_mul_inv_iff_mul_eq, ← e, mul_assoc]⟩

lemma volume_box (δ : Fin n → ℤ) : volume (box v δ) = .ofReal (∏ j : Fin n, ((pnorm v : ℝ) ^ j.1) ^ δ j) := by
  have h0 := pnorm_pos v
  have b : ∀ m : ℤ, volume (Metric.closedBall (0 : Loc v) ((pnorm v : ℝ) ^ m)) = .ofReal ((pnorm v : ℝ) ^ m) := fun m => by
    have := volume_mul ((fin v (primeIdele v) ^ (-m) : (Loc v)ˣ) : Loc v) (Metric.closedBall 0 1)
    rwa [smul_closedBall' (Units.ne_zero _), RamanujanBound.Change.volume_ball, ← ofReal_norm_eq_enorm, norm_primeIdele_zpow, neg_neg, smul_zero, mul_one, mul_one] at this
  have : box v δ = Set.univ.pi fun p : Above n => Metric.closedBall (0 : Loc v) ((pnorm v : ℝ) ^ δ p.1.2) := by
    ext y; simp [box]
  rw [this, volume_pi_pi]
  simp only [b]
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (zpow_pos h0 _).le]
  congr 1
  rw [← Finset.prod_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) (by simp) (fun p => (pnorm v : ℝ) ^ δ p.2),
    Finset.prod_filter, Fintype.prod_prod_type_right]
  refine Finset.prod_congr rfl fun j _ => ?_
  dsimp only
  rw [← Finset.prod_filter, Finset.prod_const, Finset.filter_gt_eq_Iio, Fin.card_Iio, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]

lemma closed_box (δ : Fin n → ℤ) : IsClosed (box v δ) := by
  rw [box, Set.setOf_forall]
  exact isClosed_iInter fun p => isClosed_le (continuous_apply p).norm continuous_const

lemma cont_of_left {F : GL (Fin n) (Loc v) → ℂ} (h : ∀ κ ∈ maximalCompact n v, ∀ x, F (κ * x) = F x) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x => (continuousAt_const (y := F x)).congr ?_
  have : {z | z * x⁻¹ ∈ maximalCompact n v} ∈ 𝓝 x :=
    (Bounded.isOpen_maximalCompact.preimage (continuous_mul_const x⁻¹)).mem_nhds (by simp)
  filter_upwards [this] with z hz
  rw [← h _ hz, inv_mul_cancel_right]

def cell₃ (t : GL (Fin n) (Loc v)) : Set (GL (Fin n) (Loc v)) := {x | ∃ y, x * (upper y * t)⁻¹ ∈ maximalCompact n v}

lemma isOpen_cel (t : GL (Fin n) (Loc v)) : IsOpen (cell₃ t) := by
  rw [cell₃, Set.setOf_exists]
  exact isOpen_iUnion fun y => Bounded.isOpen_maximalCompact.preimage (continuous_mul_const _)

lemma fibre (t x : GL (Fin n) (Loc v)) : volume {y | x * (upper y * t)⁻¹ ∈ maximalCompact n v} = (cell₃ t).indicator 1 x := by
  by_cases m : x ∈ cell₃ t
  · rw [Set.indicator_of_mem m]
    obtain ⟨z, hz⟩ := m
    have : {y | x * (upper y * t)⁻¹ ∈ maximalCompact n v} = (fun y => umul y (uinv z)) ⁻¹' box v 0 := by
      ext y
      rw [Set.mem_preimage, ← upper_mem, upper_unipotentMul, upper_unipotentInv, Set.mem_setOf_eq,
        show x * (upper y * t)⁻¹ = x * (upper z * t)⁻¹ * (upper y * (upper z)⁻¹)⁻¹ by group, Subgroup.mul_mem_cancel_left _ hz, inv_mem_iff]
    rw [this, (measurePreserving_unipotentMul_right _).measure_preimage (closed_box 0).measurableSet.nullMeasurableSet, volume_box]
    simp
  · rw [Set.indicator_of_notMem m]
    convert measure_empty (μ := (volume : Measure (Above n → Loc v)))
    exact Set.eq_empty_of_forall_notMem fun y h => m ⟨y, h⟩

lemma setIntegral_cel_eq_integral_upper (hh : St_haar E) {F : GL (Fin n) (Loc v) → ℂ} (h : ∀ κ ∈ maximalCompact n v, ∀ x, F (κ * x) = F x)
    (i : Integrable F (muAt n v)) (t : GL (Fin n) (Loc v)) : ∫ x in cell₃ t, F x ∂muAt n v = ∫ y, F (upper y * t) := by
  obtain ⟨h1, h2, h3, h4⟩ := hh.haar n v
  set S : Set (GL (Fin n) (Loc v) × (Above n → Loc v)) := {p | p.1 * (upper p.2 * t)⁻¹ ∈ maximalCompact n v}
  have o : IsOpen S := Bounded.isOpen_maximalCompact.preimage (continuous_fst.mul ((continuous_upper.comp continuous_snd).mul continuous_const).inv)
  have ox : ∀ x, MeasurableSet {y | x * (upper y * t)⁻¹ ∈ maximalCompact n v} := fun x => (o.preimage (Continuous.prodMk_right x)).measurableSet
  have sl : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (G : GL (Fin n) (Loc v) → V) x,
      ∫ y, S.indicator (fun p => G p.1) (x, y) = (cell₃ t).indicator G x := fun G x => by
    have : (fun y => S.indicator (fun p => G p.1) (x, y)) = {y | x * (upper y * t)⁻¹ ∈ maximalCompact n v}.indicator fun _ => G x := rfl
    rw [this, integral_indicator_const _ (ox x), Measure.real, fibre]
    by_cases m : x ∈ cell₃ t <;> simp [m]
  have I : Integrable (S.indicator fun p => F p.1) ((muAt n v).prod volume) := by
    refine (integrable_prod_iff (((cont_of_left h).comp' continuous_fst).aestronglyMeasurable.indicator o.measurableSet)).2 ⟨.of_forall fun x => ?_, ?_⟩
    · have : (fun y => S.indicator (fun p => F p.1) (x, y)) = {y | x * (upper y * t)⁻¹ ∈ maximalCompact n v}.indicator fun _ => F x := rfl
      refine this ▸ (integrable_indicator_iff (ox x)).2 (integrableOn_const ?_)
      rw [fibre]; by_cases m : x ∈ cell₃ t <;> simp [m]
    · simp only [norm_indicator_eq_indicator_norm, Function.comp]
      simp only [sl fun x => ‖F x‖]
      exact i.norm.indicator (isOpen_cel t).measurableSet
  have := integral_integral_swap (f := fun x y => S.indicator (fun p => F p.1) (x, y)) I
  simp only [sl] at this
  rw [← integral_indicator (isOpen_cel t).measurableSet, this]
  congr 1 with y
  rw [← integral_mul_right_eq_self _ (upper y * t)]
  have : (fun x => S.indicator (fun p => F p.1) (x * (upper y * t), y)) = (maximalCompact n v : Set _).indicator fun _ => F (upper y * t) := by
    ext x
    have : (x * (upper y * t), y) ∈ S ↔ x ∈ maximalCompact n v := by simp only [S, Set.mem_setOf_eq, mul_inv_cancel_right]
    by_cases m : x ∈ maximalCompact n v
    · rw [Set.indicator_of_mem (this.2 m), Set.indicator_of_mem m, h _ m]
    · rw [Set.indicator_of_notMem (this.not.2 m), Set.indicator_of_notMem m]
  rw [this, integral_indicator_const _ Bounded.isOpen_maximalCompact.measurableSet, Measure.real, hh.one]
  simp

lemma hasSum_hermite (hh : St_haar E) {F : GL (Fin n) (Loc v) → ℂ} (h : ∀ κ ∈ maximalCompact n v, ∀ x, F (κ * x) = F x)
    (i : Integrable F (muAt n v)) : HasSum (fun δ => ∫ y, F (upper y * tt v δ)) (intAt F) := by
  have u : ⋃ δ, cell₃ (tt v δ) = (Set.univ : Set (GL (Fin n) (Loc v))) := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨μ, y, κ, m, e⟩ := local_iwasawa_decomposition₂ x⁻¹
    refine Set.mem_iUnion.2 ⟨0 - μ, uinv y, ?_⟩
    rw [inv_eq_iff_eq_inv] at e
    rw [e, tt_sub, tt_zero, upper_unipotentInv]
    simpa [mul_assoc] using m
  have := hasSum_integral_iUnion (μ := muAt n v) (f := F) (fun δ => (isOpen_cel (tt v δ)).measurableSet) ?_ i.integrableOn
  · simpa only [u, Measure.restrict_univ, setIntegral_cel_eq_integral_upper hh h i, hh.int] using this
  · intro δ δ' ne
    refine Set.disjoint_left.2 fun x ⟨y, a⟩ ⟨y', b⟩ => ne ?_
    have := mul_mem (inv_mem a) b
    have e : (x * (upper y * tt v δ)⁻¹)⁻¹ * (x * (upper y' * tt v δ')⁻¹) = upper y * (tt v (δ - δ') * upper (uinv y')) := by
      rw [tt_sub, upper_unipotentInv]; group
    rw [e, tt, Whittaker.torus_upper, ← mul_assoc, ← upper_unipotentMul] at this
    exact sub_eq_zero.1 (uniq this)

end GeneralLinearForms.Arcs.PieriHermiteIntegrals
