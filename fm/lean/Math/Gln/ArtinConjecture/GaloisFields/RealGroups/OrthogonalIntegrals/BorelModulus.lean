import Gln.ArtinConjecture.GaloisFields.RealGroups.OrthogonalIntegrals.IwasawaDecomposition
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.a5_l2a
variable {N : ℕ}

def dl (b : M N) : ℝ := ∏ j, |b j j| ^ ((N : ℤ) - 1 - 2 * (j.val : ℤ))
def wt (b : M N) : ℝ := ∏ j, |b j j| ^ j.val

theorem borelModulus_nonneg (b : M N) : 0 ≤ dl b := Finset.prod_nonneg fun _ _ => zpow_nonneg (abs_nonneg _) _
theorem wt_nonneg (b : M N) : 0 ≤ wt b := Finset.prod_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _

theorem borelModulus_mul {a b : M N} (ha : a.BlockTriangular id) (hb : b.BlockTriangular id) : dl (a * b) = dl a * dl b := by
  simp only [dl, ← Finset.prod_mul_distrib, diag_mul ha hb, abs_mul, mul_zpow]

theorem wt_mul {a b : M N} (ha : a.BlockTriangular id) (hb : b.BlockTriangular id) : wt (a * b) = wt a * wt b := by
  simp only [wt, ← Finset.prod_mul_distrib, diag_mul ha hb, abs_mul, mul_pow]

theorem abs_diag {b : M N} (hb : b.BlockTriangular id) : |b.det| = ∏ j, |b j j| := by
  rw [Matrix.det_of_isUpperTriangular hb, Finset.abs_prod]

theorem diag_ne {b : M N} (hb : b.BlockTriangular id) (hd : b.det ≠ 0) (j : Fin N) : b j j ≠ 0 := fun h =>
  hd (by rw [Matrix.det_of_isUpperTriangular hb, Finset.prod_eq_zero (f := fun i => b i i) (Finset.mem_univ j) h])

def K0 : Set (M N) := {X | (∀ i, (X * Xᵀ) i i ≤ 2) ∧ 1 / 2 ≤ |X.det|}
def U0 : Set (M N) := {X | (∀ i, (X * Xᵀ) i i < 2) ∧ 1 / 2 < |X.det|}

theorem K0_det {X : M N} (h : X ∈ K0) : X.det ≠ 0 := fun h0 => by
  have := h.2; rw [h0, abs_zero] at this; norm_num at this

theorem orth_det {k : M N} (hk : k ∈ Matrix.orthogonalGroup (Fin N) ℝ) : |k.det| = 1 := by
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).1 hk)
  simp at h
  rcases mul_self_eq_one_iff.1 h with h | h <;> simp [h]

theorem orth_U0 {k : M N} (hk : k ∈ Matrix.orthogonalGroup (Fin N) ℝ) : k ∈ U0 := by
  have h := (Matrix.mem_orthogonalGroup_iff _ _).1 hk
  refine ⟨fun i => ?_, by rw [orth_det hk]; norm_num⟩
  rw [show kᵀ = star k by simp [Matrix.star_eq_conjTranspose]] at *
  simp [h]

theorem U0_sub : (U0 : Set (M N)) ⊆ K0 := fun _ h => ⟨fun i => (h.1 i).le, h.2.le⟩

theorem K0_mul (X : M N) {k : M N} (hk : k ∈ Matrix.orthogonalGroup (Fin N) ℝ) : X * k ∈ K0 ↔ X ∈ K0 := by
  have h : k * kᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_orthogonalGroup_iff _ _).1 hk
  have e : X * k * (X * k)ᵀ = X * Xᵀ := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc k, h, Matrix.one_mul]
  simp only [K0, Set.mem_setOf_eq, e, Matrix.det_mul, abs_mul, orth_det hk, mul_one]

theorem isOpen_U0 : IsOpen (U0 : Set (M N)) := by
  have : U0 = (⋂ i, {X : M N | (X * Xᵀ) i i < 2}) ∩ {X : M N | 1 / 2 < |X.det|} := by ext; simp [U0]
  rw [this]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt continuous_const (by fun_prop))

theorem closed_K0 : IsClosed (K0 : Set (M N)) := by
  have : K0 = (⋂ i, {X : M N | (X * Xᵀ) i i ≤ 2}) ∩ {X : M N | 1 / 2 ≤ |X.det|} := by ext; simp [K0]
  rw [this]
  exact (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_le continuous_const (by fun_prop))

theorem compact_K0 : IsCompact (K0 : Set (M N)) := by
  have h : IsCompact (Set.pi Set.univ fun _ : Fin N => Set.pi Set.univ fun _ : Fin N => Set.Icc (-2 : ℝ) 2) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine IsCompact.of_isClosed_subset h closed_K0 fun X hX i _ j _ => abs_le.1 ?_
  have h1 : X i j * X i j ≤ 2 := le_trans (Finset.single_le_sum (f := fun k => X i k * X i k)
    (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)) (by simpa [Matrix.mul_apply] using hX.1 i)
  rw [abs_le]; constructor <;> nlinarith

def ph (X : M N) : ℝ≥0∞ := K0.indicator 1 X

theorem measurable_borelModulus_comp {α : Type} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] {F : α → M N}
    (hF : Continuous F) : Measurable fun x => ph (F x) :=
  (measurable_const.indicator (closed_K0.preimage hF).measurableSet : Measurable ((F ⁻¹' K0).indicator (1 : α → ℝ≥0∞)))

theorem borelModulus_mul_orthogonal (X : M N) {k : M N} (hk : k ∈ Matrix.orthogonalGroup (Fin N) ℝ) : ph (X * k) = ph X := by
  classical simp [ph, Set.indicator_apply, K0_mul X hk]

theorem borelModulus_eq_zero_of_det {X : M N} (h : X.det = 0) : ph X = 0 := Set.indicator_of_notMem (fun h' => K0_det h' h) _

def U (Y : M N) : ℝ≥0∞ := ∫⁻ p : P N → ℝ, ph (toT p * Y) * ENNReal.ofReal (dl (toT p) * wt (toT p))
def H (Z : M N) : ℝ≥0∞ :=
  ∫⁻ p : P N → ℝ, ph ((toT p)⁻¹ * Z) * ENNReal.ofReal (wt (toT p) * (|(toT p).det| ^ N)⁻¹)

theorem measurable_borelModulus_mul_weight : Measurable fun p : P N → ℝ => dl (toT p) * wt (toT p) := by
  have hc : ∀ j, Measurable fun p : P N → ℝ => |toT p j j| := fun j =>
    ((continuous_abs.comp ((continuous_toTriangular (N := N)).matrix_elem j j))).measurable
  exact (Finset.measurable_prod _ fun j _ => (hc j).pow_const _).mul
    (Finset.measurable_prod _ fun j _ => (hc j).pow_const _)

theorem measurable_weight_mul_inv_det_pow : Measurable fun p : P N → ℝ => wt (toT p) * (|(toT p).det| ^ N)⁻¹ := by
  have h1 : Continuous fun p : P N → ℝ => wt (toT p) := by unfold wt; fun_prop
  exact h1.measurable.mul (Continuous.measurable (f := fun p : P N → ℝ => |(toT p).det| ^ N) (by fun_prop)).inv

theorem meas_inv {α : Type} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] {F G : α → M N}
    (hF : Continuous F) (hG : Continuous G) : Measurable fun x => ph ((F x)⁻¹ * G x) := by
  have he : (fun x => ph ((F x)⁻¹ * G x)) = {x | (F x).det ≠ 0}.indicator (fun x => ph ((F x)⁻¹ * G x)) := by
    funext x
    by_cases h : (F x).det = 0
    · rw [Set.indicator_of_notMem (by simpa using h)]
      exact borelModulus_eq_zero_of_det (by simp [h])
    · rw [Set.indicator_of_mem (show x ∈ {x | (F x).det ≠ 0} from h)]
  have ho : IsOpen {x | (F x).det ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  rw [he]
  refine (measurable_of_restrict_of_restrict_compl ho.measurableSet ?_ ?_)
  · have hc : Continuous fun x : {x | (F x).det ≠ 0} => (F x)⁻¹ * G x := by
      refine Continuous.matrix_mul ?_ (hG.comp continuous_subtype_val)
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      have hF' : Continuous fun x : {x | (F x).det ≠ 0} => F x := hF.comp continuous_subtype_val
      exact (Continuous.inv₀ hF'.matrix_det fun x => x.2).smul hF'.matrix_adjugate
    convert measurable_borelModulus_comp hc using 1
    funext x; exact Set.indicator_of_mem x.2 _
  · convert (measurable_const (a := (0 : ℝ≥0∞))) using 1
    funext x; exact Set.indicator_of_notMem x.2 _

theorem U_borel {b : M N} (hb : b.BlockTriangular id) (hd : b.det ≠ 0) (Y : M N) :
    U (b * Y) = ENNReal.ofReal ((|b.det| ^ N)⁻¹) * U Y := by
  have hj := diag_ne hb hd
  have hJ : (mR b).det ≠ 0 := by rw [det_rightMulMatrix b hb]; exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hj j)
  have h := lint_mat (mR b) hJ (fun p => ph (toT p * Y) * ENNReal.ofReal (dl (toT p) * wt (toT p)))
    ((measurable_borelModulus_comp (by fun_prop)).mul measurable_borelModulus_mul_weight.ennreal_ofReal)
  simp only [toTriangular_rightMulMatrix b hb, borelModulus_mul (toTriangular_blockTriangular _) hb, wt_mul (toTriangular_blockTriangular _) hb] at h
  have e : ∀ p : P N → ℝ, ph (toT p * b * Y) * ENNReal.ofReal (dl (toT p) * dl b * (wt (toT p) * wt b)) =
      ENNReal.ofReal (dl b * wt b) * (ph (toT p * (b * Y)) * ENNReal.ofReal (dl (toT p) * wt (toT p))) := by
    intro p
    rw [show dl (toT p) * dl b * (wt (toT p) * wt b) = dl b * wt b * (dl (toT p) * wt (toT p)) by ring,
      ENNReal.ofReal_mul (mul_nonneg (borelModulus_nonneg _) (wt_nonneg _)), Matrix.mul_assoc]; ring
  have hm : Measurable fun p : P N → ℝ => ph (toT p * (b * Y)) * ENNReal.ofReal (dl (toT p) * wt (toT p)) :=
    (measurable_borelModulus_comp (by fun_prop)).mul measurable_borelModulus_mul_weight.ennreal_ofReal
  simp only [e] at h
  rw [lintegral_const_mul _ hm] at h
  have k : dl b * wt b * |(mR b).det| = |b.det| ^ N := by
    rw [det_rightMulMatrix b hb, Finset.abs_prod, abs_diag hb, ← Finset.prod_pow, dl, wt, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have := abs_ne_zero.2 (hj j)
    rw [abs_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ this, ← zpow_add₀ this]
    congr 1; push_cast; ring
  have hp : 0 < dl b * wt b := mul_pos (Finset.prod_pos fun j _ => zpow_pos (abs_pos.2 (hj j)) _)
    (Finset.prod_pos fun j _ => pow_pos (abs_pos.2 (hj j)) _)
  change ENNReal.ofReal (dl b * wt b) * U (b * Y) = ENNReal.ofReal |(mR b).det|⁻¹ * U Y at h
  rw [← k, mul_inv, ENNReal.ofReal_mul (inv_nonneg.2 hp.le), mul_assoc, ← h, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hp.le), inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one, one_mul]

theorem H_borel {b : M N} (hb : b.BlockTriangular id) (hd : b.det ≠ 0) (Z : M N) : H (b * Z) = H Z := by
  have hj := diag_ne hb hd
  have hJ : (mL b).det ≠ 0 := by rw [det_leftMulMatrix b hb]; exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hj j)
  have h := lint_mat (mL b) hJ
    (fun p => ph ((toT p)⁻¹ * (b * Z)) * ENNReal.ofReal (wt (toT p) * (|(toT p).det| ^ N)⁻¹))
    ((meas_inv continuous_toTriangular continuous_const).mul measurable_weight_mul_inv_det_pow.ennreal_ofReal)
  simp only [toTriangular_leftMulMatrix b hb, Matrix.det_mul, wt_mul hb (toTriangular_blockTriangular _), Matrix.mul_inv_rev, abs_mul, mul_pow, mul_inv] at h
  have e : ∀ p : P N → ℝ, ph ((toT p)⁻¹ * b⁻¹ * (b * Z)) *
        ENNReal.ofReal (wt b * wt (toT p) * ((|b.det| ^ N)⁻¹ * (|(toT p).det| ^ N)⁻¹)) =
      ENNReal.ofReal (wt b * (|b.det| ^ N)⁻¹) *
        (ph ((toT p)⁻¹ * Z) * ENNReal.ofReal (wt (toT p) * (|(toT p).det| ^ N)⁻¹)) := by
    intro p
    rw [show wt b * wt (toT p) * ((|b.det| ^ N)⁻¹ * (|(toT p).det| ^ N)⁻¹) =
        (wt b * (|b.det| ^ N)⁻¹) * (wt (toT p) * (|(toT p).det| ^ N)⁻¹) by ring,
      ENNReal.ofReal_mul (mul_nonneg (wt_nonneg _) (by positivity)), Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 hd)]; ring
  simp only [e] at h
  have hm : Measurable fun p : P N → ℝ =>
      ph ((toT p)⁻¹ * Z) * ENNReal.ofReal (wt (toT p) * (|(toT p).det| ^ N)⁻¹) :=
    (meas_inv continuous_toTriangular continuous_const).mul measurable_weight_mul_inv_det_pow.ennreal_ofReal
  rw [lintegral_const_mul _ hm] at h
  have k : wt b * (|b.det| ^ N)⁻¹ = |(mL b).det|⁻¹ := by
    rw [det_leftMulMatrix b hb, Finset.abs_prod, abs_diag hb, ← Finset.prod_pow, ← Finset.prod_inv_distrib,
      ← Finset.prod_inv_distrib, wt, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have := abs_ne_zero.2 (hj j)
    rw [abs_pow]; field_simp
    rw [← pow_add]; congr 1; omega
  rw [k] at h
  refine ((ENNReal.mul_right_inj ?_ ENNReal.ofReal_ne_top).1 h).symm
  simpa using hJ

theorem U_orth (Y : M N) {k : M N} (hk : k ∈ Matrix.orthogonalGroup (Fin N) ℝ) : U (Y * k) = U Y := by
  simp only [U, ← Matrix.mul_assoc, borelModulus_mul_orthogonal _ hk]

theorem H_orth (Y : M N) {k : M N} (hk : k ∈ Matrix.orthogonalGroup (Fin N) ℝ) : H (Y * k) = H Y := by
  simp only [H, ← Matrix.mul_assoc, borelModulus_mul_orthogonal _ hk]

theorem U_eq (Y : M N) (h : Y.det ≠ 0) : U Y = U (1 : M N) * ENNReal.ofReal ((|Y.det| ^ N)⁻¹) := by
  obtain ⟨b, k, hb, hd, hk, rfl⟩ := iwasawa_exists_triangular_mul_orthogonal Y h
  rw [Matrix.det_mul, abs_mul, orth_det hk, mul_one, U_borel hb hd, ← U_orth 1 hk, Matrix.one_mul, mul_comm]

theorem H_eq (Y : M N) (h : Y.det ≠ 0) : H Y = H (1 : M N) := by
  obtain ⟨b, k, hb, hd, hk, rfl⟩ := iwasawa_exists_triangular_mul_orthogonal Y h
  rw [H_borel hb hd, ← H_orth 1 hk, Matrix.one_mul]

theorem H_ne_top : H (1 : M N) ≠ ⊤ := by
  let S : Set (P N → ℝ) := (fun p => (toT p)⁻¹) ⁻¹' K0
  have hinv : ContinuousOn (fun X : M N => X⁻¹) K0 := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (ContinuousOn.inv₀ (by fun_prop) fun x hx => K0_det hx).smul (by fun_prop)
  let K1 : Set (P N → ℝ) := (fun X : M N => fun q : P N => X q.1.1 q.1.2) '' ((fun X : M N => X⁻¹) '' K0)
  have hK1 : IsCompact K1 := (compact_K0.image_of_continuousOn hinv).image (by fun_prop)
  have hdet : ∀ p : P N → ℝ, p ∈ S → (toT p).det ≠ 0 := fun p hp h0 =>
    K0_det (show (toT p)⁻¹ ∈ K0 from hp) (by simp [h0])
  have hS : S ⊆ K1 := fun p hp => ⟨_, ⟨_, hp, rfl⟩, funext fun q => by
    simp only [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdet p hp))]
    simp [toT, q.2]⟩
  obtain ⟨A, hA⟩ := hK1.bddAbove_image (f := fun p : P N → ℝ => wt (toT p)) (by unfold wt; fun_prop)
  obtain ⟨B, hB⟩ := compact_K0.bddAbove_image (f := fun X : M N => |X.det| ^ N) (by fun_prop)
  have hle : H (1 : M N) ≤ ∫⁻ p, K1.indicator (fun _ => ENNReal.ofReal (A * B)) p := by
    refine lintegral_mono fun p => ?_
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem (hS hp), Matrix.mul_one, ph, Set.indicator_of_mem (show (toT p)⁻¹ ∈ K0 from hp),
        Pi.one_apply, one_mul]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul (hA ⟨p, hS hp, rfl⟩) ?_ (by positivity)
        (le_trans (wt_nonneg _) (hA ⟨p, hS hp, rfl⟩)))
      have := hB ⟨_, hp, rfl⟩
      simpa [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv] using this
    · rw [Matrix.mul_one, ph, Set.indicator_of_notMem (show (toT p)⁻¹ ∉ K0 from hp), zero_mul]
      exact zero_le
  refine ne_top_of_le_ne_top ?_ hle
  rw [lintegral_indicator hK1.measurableSet, setLIntegral_const]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK1.measure_ne_top

theorem H_ne_zero : H (1 : M N) ≠ 0 := by
  intro h
  let S : Set (P N → ℝ) := {p | (toT p).det ≠ 0} ∩ (fun p => (toT p)⁻¹) ⁻¹' U0
  have ho : IsOpen S := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_ne_fun (by fun_prop) continuous_const) isOpen_U0
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (ContinuousOn.inv₀ (by fun_prop) fun x hx => hx).smul (by fun_prop)
  let p1 : P N → ℝ := fun q => if q.1.1 = q.1.2 then 1 else 0
  have e1 : toT p1 = 1 := by
    ext i j
    by_cases hij : i ≤ j
    · simp [toT, p1, hij, Matrix.one_apply]
    · simp [toT, hij, Matrix.one_apply, show i ≠ j from fun e => hij e.le]
  have hmem : p1 ∈ S := by
    constructor
    · simp [e1]
    · simpa [e1] using orth_U0 (N := N) (one_mem _)
  have hz := (lintegral_eq_zero_iff ((meas_inv continuous_toTriangular continuous_const).mul measurable_weight_mul_inv_det_pow.ennreal_ofReal)).1 h
  refine (ho.measure_pos volume ⟨p1, hmem⟩).ne' (measure_mono_null (fun p hp => ?_) (ae_iff.1 hz))
  obtain ⟨hd, hp⟩ := hp
  have hw : 0 < wt (toT p) := Finset.prod_pos fun j _ => pow_pos (abs_pos.2 (diag_ne (toTriangular_blockTriangular p) hd j)) _
  simp [ph, hw]
  exact ⟨U0_sub hp, pow_pos (abs_pos.2 hd) _⟩

end ArtinGaloisProofs.a5_l2a
