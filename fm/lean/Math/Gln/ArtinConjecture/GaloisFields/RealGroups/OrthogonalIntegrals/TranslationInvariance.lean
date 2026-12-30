import Gln.ArtinConjecture.GaloisFields.RealGroups.OrthogonalIntegrals.BorelModulus
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix MeasureTheory
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.a5_l2a
variable {N : ℕ}

abbrev O (N : ℕ) := Matrix.orthogonalGroup (Fin N) ℝ

instance : BorelSpace (O N) := ⟨rfl⟩
instance : SecondCountableTopology (M N) := inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℝ))
instance : CompactSpace (O N) := by
  refine isCompact_iff_compactSpace.1 (compact_K0.of_isClosed_subset ?_ fun k hk => U0_sub (orth_U0 hk))
  have : (↑(Matrix.orthogonalGroup (Fin N) ℝ) : Set (M N)) = {k | k * kᵀ = 1} := by
    ext k
    exact (Matrix.mem_orthogonalGroup_iff _ _).trans (by simp [Matrix.star_eq_conjTranspose])
  rw [this]
  exact isClosed_eq (by fun_prop) continuous_const

def InvertibleRealMatrices : Set (M N) := {X | X.det ≠ 0}

theorem open_GL0 : IsOpen (InvertibleRealMatrices : Set (M N)) := isOpen_ne_fun (by fun_prop) continuous_const

def ff (u : M N → ℝ) (X : M N) : ℝ≥0∞ := InvertibleRealMatrices.indicator (fun Y => ENNReal.ofReal (u Y)) X

theorem measurable_integrand_comp {α : Type} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] {u : M N → ℝ}
    (hu : ContinuousOn u InvertibleRealMatrices) {F : α → M N} (hF : Continuous F) : Measurable fun x => ff u (F x) := by
  classical
  have hs : MeasurableSet (F ⁻¹' InvertibleRealMatrices) := (open_GL0.preimage hF).measurableSet
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · have hc : Continuous fun x : F ⁻¹' InvertibleRealMatrices => u (F x) :=
      hu.comp_continuous (hF.comp continuous_subtype_val) fun x => x.2
    convert hc.measurable.ennreal_ofReal using 1
    funext x; exact Set.indicator_of_mem (s := InvertibleRealMatrices) x.2 (fun Y => ENNReal.ofReal (u Y))
  · convert (measurable_const (a := (0 : ℝ≥0∞))) using 1
    funext x; exact Set.indicator_of_notMem (s := InvertibleRealMatrices) x.2 (fun Y => ENNReal.ofReal (u Y))

def Eqv (u : M N → ℝ) : Prop := ∀ b X : M N, b.BlockTriangular id → b.det ≠ 0 → X.det ≠ 0 → u (b * X) = dl b * u X

theorem ff_blockTriangular_mul {u : M N → ℝ} (he : Eqv u) {b X : M N} (hb : b.BlockTriangular id) (hd : b.det ≠ 0)
    (hX : X.det ≠ 0) : ff u (b * X) = ENNReal.ofReal (dl b) * ff u X := by
  have h : b * X ∈ InvertibleRealMatrices := by simp [InvertibleRealMatrices, hd, hX]
  rw [ff, ff, Set.indicator_of_mem h, Set.indicator_of_mem (show X ∈ InvertibleRealMatrices from hX), he b X hb hd hX,
    ENNReal.ofReal_mul (borelModulus_nonneg b)]

def OrthogonalGroupLIntegral (μ : Measure (O N)) (u : M N → ℝ) (r : M N) : ℝ≥0∞ := ∫⁻ k : O N, ff u ((k : M N) * r) ∂μ
def AA (u : M N → ℝ) (r : M N) : ℝ≥0∞ := ∫⁻ x, ff u (toM x * r) * ph (toM x)
def MM (u : M N → ℝ) : ℝ≥0∞ := ∫⁻ x, ff u (toM x) * ph (toM x) * ENNReal.ofReal ((|(toM x).det| ^ N)⁻¹)

theorem orthogonal_integral_translate_identity {u : M N → ℝ} (hu : ContinuousOn u InvertibleRealMatrices) (he : Eqv u) (r : M N) (hr : r.det ≠ 0) :
    H (1 : M N) * AA u r = U (1 : M N) * MM u := by
  have hur : IsUnit r.det := isUnit_iff_ne_zero.2 hr
  have hs : r⁻¹.det ≠ 0 := by simpa [Matrix.det_nonsing_inv] using hr
  have hrN : 0 < |r.det| ^ N := pow_pos (abs_pos.2 hr) _
  let Fn : V N → (P N → ℝ) → ℝ≥0∞ := fun x p =>
    ff u (toT p * toM x) * ph (toT p * toM x * r⁻¹) * ph (toM x) * ENNReal.ofReal (wt (toT p))
  have hw : Continuous fun p : P N → ℝ => wt (toT p) := by unfold wt; fun_prop
  have hm : Measurable (Function.uncurry Fn) :=
    (((measurable_integrand_comp hu (by fun_prop)).mul (measurable_borelModulus_comp (by fun_prop))).mul (measurable_borelModulus_comp (by fun_prop))).mul
      (hw.comp continuous_snd).measurable.ennreal_ofReal
  have e1 : ∀ x, ∫⁻ p, Fn x p = ff u (toM x) * ph (toM x) * ENNReal.ofReal ((|(toM x).det| ^ N)⁻¹) *
      (U (1 : M N) * ENNReal.ofReal (|r.det| ^ N)) := by
    intro x
    by_cases hx : (toM x).det = 0
    · simp [Fn, borelModulus_eq_zero_of_det hx]
    have hf : ∀ p, Fn x p = ff u (toM x) * ph (toM x) *
        (ph (toT p * (toM x * r⁻¹)) * ENNReal.ofReal (dl (toT p) * wt (toT p))) := by
      intro p
      by_cases hp : (toT p).det = 0
      · simp only [Fn, ← Matrix.mul_assoc]
        rw [borelModulus_eq_zero_of_det (X := toT p * toM x * r⁻¹) (by simp [hp])]; simp
      simp only [Fn, ff_blockTriangular_mul he (toTriangular_blockTriangular p) hp hx, ← Matrix.mul_assoc, ENNReal.ofReal_mul (borelModulus_nonneg _)]
      ring
    simp only [hf]
    have hk : Measurable fun p : P N → ℝ =>
        ph (toT p * (toM x * r⁻¹)) * ENNReal.ofReal (dl (toT p) * wt (toT p)) :=
      (measurable_borelModulus_comp (by fun_prop)).mul measurable_borelModulus_mul_weight.ennreal_ofReal
    rw [lintegral_const_mul _ hk]
    change _ * U (toM x * r⁻¹) = _
    rw [U_eq _ (by simp [hx, hr]), show (|(toM x * r⁻¹).det| ^ N)⁻¹ = (|(toM x).det| ^ N)⁻¹ * |r.det| ^ N by
      simp [abs_mul, mul_pow, abs_inv, Matrix.det_nonsing_inv, mul_comm], ENNReal.ofReal_mul (inv_nonneg.2 (by positivity))]
    ring
  have mG : ∀ p : P N → ℝ, Measurable fun x : V N => ff u (toM x) * ph (toM x * r⁻¹) * ph ((toT p)⁻¹ * toM x) :=
    fun p => ((measurable_integrand_comp hu continuous_toMatrix₂).mul (measurable_borelModulus_comp (by fun_prop))).mul (measurable_borelModulus_comp (by fun_prop))
  have e2 : ∀ p, ∫⁻ x, Fn x p = ∫⁻ x, ff u (toM x) * ph (toM x * r⁻¹) *
      (ph ((toT p)⁻¹ * toM x) * ENNReal.ofReal (wt (toT p) * (|(toT p).det| ^ N)⁻¹)) := by
    intro p
    by_cases hp : (toT p).det = 0
    · have a : ∀ x, Fn x p = 0 := fun x => by
        simp only [Fn]; rw [borelModulus_eq_zero_of_det (X := toT p * toM x * r⁻¹) (by simp [hp])]; simp
      have c : ∀ x : V N, ph ((toT p)⁻¹ * toM x) = 0 := fun x => borelModulus_eq_zero_of_det (by simp [hp])
      simp [a, c]
    have h := lint_mulL (toT p) hp (fun Z => ff u Z * ph (Z * r⁻¹) * ph ((toT p)⁻¹ * Z)) (mG p)
    simp only [Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 hp)] at h
    have mL' : Measurable fun x : V N => ff u (toT p * toM x) * ph (toT p * toM x * r⁻¹) * ph (toM x) :=
      ((measurable_integrand_comp hu (by fun_prop)).mul (measurable_borelModulus_comp (by fun_prop))).mul (measurable_borelModulus_comp (by fun_prop))
    simp only [Fn]
    rw [lintegral_mul_const _ mL', h]
    simp only [← mul_assoc]
    rw [lintegral_mul_const _ (mG p), ENNReal.ofReal_mul (wt_nonneg _)]
    ring
  have h := lintegral_lintegral_swap (μ := (volume : Measure (V N))) (ν := (volume : Measure (P N → ℝ)))
    hm.aemeasurable
  simp only [e1, e2] at h
  have mM : Measurable fun x : V N => ff u (toM x) * ph (toM x) * ENNReal.ofReal ((|(toM x).det| ^ N)⁻¹) :=
    ((measurable_integrand_comp hu continuous_toMatrix₂).mul (measurable_borelModulus_comp continuous_toMatrix₂)).mul
      (Continuous.measurable (f := fun x : V N => |(toM x).det| ^ N) (by fun_prop)).inv.ennreal_ofReal
  rw [lintegral_mul_const _ mM] at h
  have hm2 : Measurable (Function.uncurry fun (p : P N → ℝ) (x : V N) => ff u (toM x) * ph (toM x * r⁻¹) *
      (ph ((toT p)⁻¹ * toM x) * ENNReal.ofReal (wt (toT p) * (|(toT p).det| ^ N)⁻¹))) :=
    ((measurable_integrand_comp hu (by fun_prop)).mul (measurable_borelModulus_comp (by fun_prop))).mul
      ((meas_inv (by fun_prop) (by fun_prop)).mul (measurable_weight_mul_inv_det_pow.comp measurable_fst).ennreal_ofReal)
  rw [lintegral_lintegral_swap hm2.aemeasurable] at h
  have e3 : ∀ x : V N, ∫⁻ p : P N → ℝ, ff u (toM x) * ph (toM x * r⁻¹) *
      (ph ((toT p)⁻¹ * toM x) * ENNReal.ofReal (wt (toT p) * (|(toT p).det| ^ N)⁻¹)) =
      ff u (toM x) * ph (toM x * r⁻¹) * H (1 : M N) := by
    intro x
    by_cases hx : (toM x).det = 0
    · simp [borelModulus_eq_zero_of_det (X := toM x * r⁻¹) (by simp [hx])]
    have hk : Measurable fun p : P N → ℝ =>
        ph ((toT p)⁻¹ * toM x) * ENNReal.ofReal (wt (toT p) * (|(toT p).det| ^ N)⁻¹) :=
      (meas_inv continuous_toTriangular continuous_const).mul measurable_weight_mul_inv_det_pow.ennreal_ofReal
    rw [lintegral_const_mul _ hk]
    change _ * H (toM x) = _
    rw [H_eq _ hx]
  have mB : Measurable fun x : V N => ff u (toM x) * ph (toM x * r⁻¹) :=
    (measurable_integrand_comp hu continuous_toMatrix₂).mul (measurable_borelModulus_comp (by fun_prop))
  simp only [e3] at h
  rw [lintegral_mul_const _ mB] at h
  have hA := lint_mulR r hr (fun Z => ff u Z * ph (Z * r⁻¹)) mB
  simp only [Matrix.mul_nonsing_inv_cancel_right _ _ hur] at hA
  rw [show AA u r = _ from hA, ← mul_assoc, mul_comm _ (ENNReal.ofReal _), mul_assoc, mul_comm (H _), ← h]
  change ENNReal.ofReal (|r.det| ^ N)⁻¹ * (MM u * (U (1 : M N) * ENNReal.ofReal (|r.det| ^ N))) = _
  rw [← mul_assoc (MM u), mul_comm, mul_assoc, ← ENNReal.ofReal_mul hrN.le, mul_inv_cancel₀ hrN.ne',
    ENNReal.ofReal_one, mul_one, mul_comm]

theorem AA_eq_lintegral_orthogonal_average (μ : Measure (O N)) [IsProbabilityMeasure μ] {u : M N → ℝ} (hu : ContinuousOn u InvertibleRealMatrices) (r : M N) :
    AA u r = ∫⁻ x : V N, ph (toM x) * ∫⁻ k : O N, ff u (toM x * (k : M N) * r) ∂μ := by
  have hk : ∀ k : O N, ∫⁻ x, ph (toM x) * ff u (toM x * (k : M N) * r) = AA u r := by
    intro k
    have hd : (k : M N).det ≠ 0 := fun h => by simpa [h] using orth_det k.2
    have h := lint_mulR (k : M N) hd (fun Z => ff u (Z * r) * ph Z)
      ((measurable_integrand_comp hu (by fun_prop)).mul (measurable_borelModulus_comp continuous_toMatrix₂))
    simp only [borelModulus_mul_orthogonal _ k.2, orth_det k.2, one_pow, inv_one, ENNReal.ofReal_one, one_mul] at h
    rw [AA, ← h]; simp [mul_comm]
  calc AA u r = ∫⁻ _k : O N, AA u r ∂μ := by simp
    _ = ∫⁻ k : O N, (∫⁻ x : V N, ph (toM x) * ff u (toM x * (k : M N) * r)) ∂μ := by simp only [hk]
    _ = ∫⁻ x : V N, ∫⁻ k : O N, ph (toM x) * ff u (toM x * (k : M N) * r) ∂μ := by
      refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
      exact (measurable_borelModulus_comp (F := fun z : O N × V N => toM z.2) (by fun_prop)).mul
        (measurable_integrand_comp hu (F := fun z : O N × V N => toM z.2 * (z.1 : M N) * r) (by fun_prop))
    _ = _ := lintegral_congr fun x => lintegral_const_mul _ (measurable_integrand_comp hu (by fun_prop))

theorem orthogonalGroupLIntegral_eq_at_one (μ : Measure (O N)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {u : M N → ℝ}
    (hu : ContinuousOn u InvertibleRealMatrices) (he : Eqv u) (r : M N) (hr : r.det ≠ 0) : OrthogonalGroupLIntegral μ u r = OrthogonalGroupLIntegral μ u 1 := by
  have mJ : ∀ r : M N, Measurable fun x : V N => ph (toM x) * ∫⁻ k : O N, ff u (toM x * (k : M N) * r) ∂μ := fun r =>
    (measurable_borelModulus_comp continuous_toMatrix₂).mul (Measurable.lintegral_prod_right'
      (f := fun z : V N × O N => ff u (toM z.1 * (z.2 : M N) * r)) (measurable_integrand_comp hu (by fun_prop)))
  have key : OrthogonalGroupLIntegral μ u 1 * AA u r = OrthogonalGroupLIntegral μ u r * AA u 1 := by
    rw [AA_eq_lintegral_orthogonal_average μ hu r, AA_eq_lintegral_orthogonal_average μ hu 1, ← lintegral_const_mul _ (mJ r), ← lintegral_const_mul _ (mJ 1)]
    refine lintegral_congr fun x => ?_
    by_cases hx : (toM x).det = 0
    · simp [borelModulus_eq_zero_of_det hx]
    obtain ⟨b, o, hb, hd, ho, e⟩ := iwasawa_exists_triangular_mul_orthogonal _ hx
    have J : ∀ s : M N, s.det ≠ 0 →
        ∫⁻ k : O N, ff u (toM x * (k : M N) * s) ∂μ = ENNReal.ofReal (dl b) * OrthogonalGroupLIntegral μ u s := by
      intro s hs
      have hf : ∀ k : O N, ff u (toM x * (k : M N) * s) =
          ENNReal.ofReal (dl b) * ff u (((⟨o, ho⟩ * k : O N) : M N) * s) := fun k => by
        have hks : (((⟨o, ho⟩ * k : O N) : M N) * s).det ≠ 0 := by
          rw [Matrix.det_mul]; exact mul_ne_zero (fun h => one_ne_zero (α := ℝ) (by rw [← orth_det (⟨o, ho⟩ * k : O N).2, h, abs_zero])) hs
        rw [← ff_blockTriangular_mul he hb hd hks, e]; simp [Matrix.mul_assoc]
      simp only [hf]
      rw [lintegral_const_mul _ (measurable_integrand_comp hu (by fun_prop)),
        lintegral_mul_left_eq_self (μ := μ) (fun k : O N => ff u ((k : M N) * s)) ⟨o, ho⟩]
      rfl
    rw [J r hr, J 1 (by simp)]; ring
  have hAA : AA u r = AA u 1 := (ENNReal.mul_right_inj H_ne_zero H_ne_top).1
    ((orthogonal_integral_translate_identity hu he r hr).trans (orthogonal_integral_translate_identity hu he 1 (by simp)).symm)
  by_cases h0 : AA u 1 = 0
  · have z : ∀ s : M N, s.det ≠ 0 → AA u s = 0 → OrthogonalGroupLIntegral μ u s = 0 := by
      intro s hs h
      let S : Set (V N) := toM ⁻¹' U0 ∩ (fun x => u (toM x * s)) ⁻¹' Set.Ioi 0
      have hU : ∀ X ∈ (U0 : Set (M N)), (X * s).det ≠ 0 := fun X hX => by
        rw [Matrix.det_mul]; exact mul_ne_zero (K0_det (U0_sub hX)) hs
      have hS : IsOpen S := ContinuousOn.isOpen_inter_preimage
        (hu.comp (Continuous.continuousOn (by fun_prop)) fun x hx => hU _ hx) (isOpen_U0.preimage continuous_toMatrix₂) isOpen_Ioi
      have hnull := (lintegral_eq_zero_iff ((measurable_integrand_comp hu (by fun_prop)).mul (measurable_borelModulus_comp continuous_toMatrix₂))).1 h
      have hS0 : volume S = 0 := measure_mono_null (fun x hx => by
        obtain ⟨h1, h2⟩ := hx
        have a : toM x * s ∈ InvertibleRealMatrices := hU _ h1
        have c : toM x ∈ K0 := U0_sub h1
        simp [ff, ph, a, c, show 0 < u (toM x * s) from h2]) (ae_iff.1 hnull)
      have hE := hS.measure_eq_zero_iff volume |>.1 hS0
      rw [OrthogonalGroupLIntegral, lintegral_eq_zero_iff (measurable_integrand_comp hu (by fun_prop))]
      refine Filter.Eventually.of_forall fun k => ?_
      have hk : ¬ 0 < u ((k : M N) * s) := fun h => by
        have : (fun p => (k : M N) p.1 p.2) ∈ S := ⟨orth_U0 k.2, h⟩
        rw [hE] at this; exact this
      simp [ff, Set.indicator_apply, not_lt.1 hk]
    rw [z r hr (hAA.trans h0), z 1 (by simp) h0]
  · have htop : AA u 1 ≠ ⊤ := by
      obtain ⟨C, hC⟩ := compact_K0.bddAbove_image (hu.mono fun X hX => K0_det hX)
      let S : Set (V N) := toM ⁻¹' K0
      have hcS : IsCompact S := by
        have : S = (fun (X : M N) (q : Fin N × Fin N) => X q.1 q.2) '' K0 := by
          ext x; exact ⟨fun h => ⟨toM x, h, rfl⟩, fun ⟨X, hX, e⟩ => e ▸ hX⟩
        rw [this]; exact compact_K0.image (by fun_prop)
      have hle : AA u 1 ≤ ∫⁻ x, S.indicator (fun _ => ENNReal.ofReal C) x := by
        refine lintegral_mono fun x => ?_
        by_cases hx : toM x ∈ K0
        · simpa [ph, ff, InvertibleRealMatrices, hx, K0_det hx, S] using ENNReal.ofReal_le_ofReal (hC ⟨_, hx, rfl⟩)
        · simp [ph, hx]
      refine ne_top_of_le_ne_top ?_ hle
      rw [lintegral_indicator hcS.measurableSet, setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcS.measure_ne_top
    rw [hAA] at key
    exact ((ENNReal.mul_left_inj h0 htop).1 key).symm

theorem real_eq (μ : Measure (O N)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {u : M N → ℝ}
    (hu : ContinuousOn u InvertibleRealMatrices) (he : Eqv u) (r : M N) (hr : r.det ≠ 0) :
    ∫ k, u ((k : M N) * r) ∂μ = ∫ k, u (k : M N) ∂μ := by
  have hd : ∀ s : M N, s.det ≠ 0 → ∀ k : O N, ((k : M N) * s).det ≠ 0 := fun s hs k => by
    rw [Matrix.det_mul]; exact mul_ne_zero (fun h => by simpa [h] using orth_det k.2) hs
  have hi : ∀ s : M N, s.det ≠ 0 → Integrable (fun k : O N => u ((k : M N) * s)) μ := fun s hs =>
    (hu.comp_continuous (by fun_prop) (hd s hs)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn : ∀ v : M N → ℝ, ∀ s : M N, s.det ≠ 0 →
      ∫⁻ k, ENNReal.ofReal (v ((k : M N) * s)) ∂μ = OrthogonalGroupLIntegral μ v s := fun v s hs =>
    lintegral_congr fun k => (Set.indicator_of_mem (s := InvertibleRealMatrices) (show (k : M N) * s ∈ InvertibleRealMatrices from hd s hs k)
      (fun Y => ENNReal.ofReal (v Y))).symm
  have he' : Eqv (fun X => -u X) := fun b X hb hd hX => by simp [he b X hb hd hX]
  have one : (1 : M N).det ≠ 0 := by simp
  have h1 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hi r hr)
  have h2 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hi 1 one)
  rw [hn u r hr, hn (fun X => -u X) r hr, orthogonalGroupLIntegral_eq_at_one μ hu he r hr, orthogonalGroupLIntegral_eq_at_one μ (u := fun X => -u X) hu.neg he' r hr] at h1
  rw [hn u 1 one, hn (fun X => -u X) 1 one, ← h1] at h2
  simpa using h2.symm

end ArtinGaloisProofs.a5_l2a
