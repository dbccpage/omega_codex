import Mathlib
section
open MeasureTheory Set Complex
open scoped Real
noncomputable section
namespace ClassFieldsTheory.Th
lemma int_exp (g : ℝ → ℂ) : ∫ y in Ioi 0, g y = ∫ x, (Real.exp x : ℂ) * g (Real.exp x) := by
  rw [← Real.range_exp, ← image_univ, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  simp [abs_of_pos (Real.exp_pos _), -ofReal_exp]
lemma integral_exp_neg_mul_exp_sq_eq_Gamma₂ {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re) :
    ∫ u : ℝ, cexp (-(a * Real.exp u ^ 2 : ℝ)) * cexp (2 * z * u) = 1 / 2 * ((1 / a : ℂ) ^ z * Gamma z) := by
  rw [← integral_cpow_mul_exp_neg_mul_Ioi hz (by simpa using ha), int_exp]
  have := Measure.integral_comp_mul_left (fun x : ℝ => (Real.exp x : ℂ) * ((Real.exp x : ℂ) ^ (z - 1) *
    cexp (-(a * Real.exp x)))) 2
  rw [show (1 / 2 : ℂ) = ((|(2 : ℝ)⁻¹| : ℝ) : ℂ) by rw [abs_of_pos (by norm_num)]; norm_num, ← real_smul, ← this]
  congr 1; ext u
  rw [ofReal_exp (2 * u), ← mul_assoc, cpow_def_of_ne_zero (exp_ne_zero _), log_exp (by simp; positivity) (by simp; positivity),
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; rw [← Complex.exp_nat_mul]; push_cast; ring
def gR (o : Prop) [Decidable o] (u x : ℝ) : ℂ :=
  (if o then ((Real.exp u * x : ℝ) : ℂ) else 1) * cexp (-(π * x ^ 2 * Real.exp u ^ 2 : ℝ))
def gC (u : ℝ) (z : ℂ) : ℂ := cexp (-(2 * π * ‖z‖ ^ 2 * Real.exp u ^ 2 : ℝ))
lemma pw {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    (1 / ((a * b ^ 2 : ℝ) : ℂ)) ^ z = (a : ℂ) ^ (-z) * (b : ℂ) ^ (-(2 * z)) := by
  have h (c : ℝ) (hc : 0 < c) (w : ℂ) : (c : ℂ) ^ w = cexp (Real.log c * w) := by
    rw [cpow_def_of_ne_zero (by exact_mod_cast hc.ne'), ofReal_log hc.le]
  rw [← ofReal_one, ← ofReal_div, h _ (by positivity), h _ ha, h _ hb, ← Complex.exp_add,
    one_div, Real.log_inv, Real.log_mul ha.ne' (by positivity), Real.log_pow]
  congr 1; push_cast; ring
lemma pw0 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    (1 / ((a * b : ℝ) : ℂ)) ^ z = (a : ℂ) ^ (-z) * (b : ℂ) ^ (-z) := by
  have h (c : ℝ) (hc : 0 < c) (w : ℂ) : (c : ℂ) ^ w = cexp (Real.log c * w) := by
    rw [cpow_def_of_ne_zero (by exact_mod_cast hc.ne'), ofReal_log hc.le]
  rw [← ofReal_one, ← ofReal_div, h _ (by positivity), h _ ha, h _ hb, ← Complex.exp_add,
    one_div, Real.log_inv, Real.log_mul ha.ne' hb.ne']
  congr 1; push_cast; ring
lemma mellin_complexGaussian_eq_complexGammaFactor {z : ℂ} (hz : z ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    ∫ u : ℝ, gC u z * cexp (s * (2 * u : ℝ)) = 1 / 4 * Gammaℂ s * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (-s) := by
  have n : 0 < ‖z‖ := norm_pos_iff.2 hz
  have := integral_exp_neg_mul_exp_sq_eq_Gamma₂ (a := 2 * π * ‖z‖ ^ 2) (by positivity) hs
  rw [pw0 (by positivity) (by positivity)] at this
  simp only [gC, show ∀ u : ℝ, s * (2 * u : ℝ) = 2 * s * u from fun u => by push_cast; ring]
  rw [this, Gammaℂ_def]; push_cast; ring
lemma mellin_realGaussian_eq_realGammaFactor (o : Prop) [Decidable o] {x : ℝ} (hx : x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    ∫ u : ℝ, gR o u x * cexp (s * u) = 1 / 2 * Gammaℝ (s + if o then 1 else 0) *
      ((if o then (SignType.sign x : ℂ) else 1) * ((|x| : ℝ) : ℂ) ^ (-s)) := by
  have n : 0 < |x| := abs_pos.2 hx
  have h (z : ℂ) (hz : 0 < z.re) := integral_exp_neg_mul_exp_sq_eq_Gamma₂ (a := π * |x| ^ 2) (by positivity) (z := z / 2) (by simpa using hz)
  simp only [pw Real.pi_pos n] at h
  simp only [sq_abs] at h
  unfold gR
  split_ifs
  · have := h (s + 1) (by simp; linarith)
    have e : ∀ u : ℝ, ((Real.exp u * x : ℝ) : ℂ) * cexp (-(π * x ^ 2 * Real.exp u ^ 2 : ℝ)) * cexp (s * u) =
        x * (cexp (-(π * x ^ 2 * Real.exp u ^ 2 : ℝ)) * cexp (2 * ((s + 1) / 2) * u)) := fun u => by
      rw [show 2 * ((s + 1) / 2) * u = s * u + u by ring, Complex.exp_add, ofReal_mul, ofReal_exp u]; ring
    simp only [e]
    rw [integral_const_mul, this, Gammaℝ_def, show -(2 * ((s + 1) / 2)) = -s + -1 by ring,
      cpow_add _ _ (by exact_mod_cast n.ne'), cpow_neg_one, neg_div]
    have : (x : ℂ) = (SignType.sign x : ℂ) * (|x| : ℝ) := by
      have := congrArg (ofReal) (sign_mul_abs x).symm
      rw [this]; rcases lt_or_gt_of_ne hx with h | h <;> simp [h]
    have n' : ((|x| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast n.ne'
    conv_lhs => enter [1]; rw [this]
    field_simp
  · have := h s hs
    simp only [one_mul, add_zero, show 2 * (s / 2) = s by ring] at this ⊢
    rw [this, Gammaℝ_def, neg_div]; ring
lemma sq_cpow_two_inv' {t : ℝ} (h : 0 < t := by positivity) : ((t : ℂ) ^ 2) ^ (2⁻¹ : ℂ) = t :=
  sq_cpow_two_inv (by simpa using h)
lemma fourier_realGaussian₂ (o : Prop) [Decidable o] (u y : ℝ) :
    ∫ x : ℝ, gR o u x * cexp (2 * π * I * (x * y : ℝ)) = (if o then I else 1) * (Real.exp (-u) : ℝ) * gR o (-u) y := by
  set t := Real.exp u with ht
  have t0 : 0 < t := Real.exp_pos u
  have t' : (t : ℂ) ≠ 0 := by exact_mod_cast t0.ne'
  have p' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  let b : ℂ := -(π * t ^ 2 : ℝ)
  let c : ℂ := 2 * π * I * y
  have hb : b.re < 0 := by simp only [b, neg_re, ofReal_re, neg_lt_zero]; positivity
  have e (x : ℝ) : cexp (-(π * x ^ 2 * t ^ 2 : ℝ)) * cexp (2 * π * I * (x * y : ℝ)) = cexp (b * x ^ 2 + c * x + 0) := by
    rw [← Complex.exp_add]; congr 1; simp only [b, c]; push_cast; ring
  have h0 : ∫ x : ℝ, cexp (b * x ^ 2 + c * x + 0) = (t⁻¹ : ℝ) * cexp (-(π * y ^ 2 * t⁻¹ ^ 2 : ℝ)) := by
    rw [integral_cexp_quadratic hb]
    congr 1
    · rw [show (π : ℂ) / -b = ((t⁻¹ : ℝ) : ℂ) ^ 2 by simp only [b]; push_cast; field_simp]
      rw [one_div, sq_cpow_two_inv'] 
    · congr 1; simp only [b, c]; push_cast; field_simp; rw [I_sq]; ring
  have i0 := integrable_cexp_quadratic' hb c 0
  have i1 : Integrable fun x : ℝ => x * cexp (b * x ^ 2 + c * x + 0) := by
    have := (integrable_mul_cexp_neg_mul_sq (b := -b) (by simpa using hb)).mul_bdd (c := 1)
      (g := fun x : ℝ => cexp (c * x)) (by fun_prop) (.of_forall fun x => by rw [norm_exp]; simp [c])
    refine this.congr (.of_forall fun x => ?_)
    simp [Complex.exp_add, mul_assoc]
  have h1 : 2 * b * (∫ x : ℝ, x * cexp (b * x ^ 2 + c * x + 0)) + c * ∫ x : ℝ, cexp (b * x ^ 2 + c * x + 0) = 0 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _) (i0.const_mul _)]
    refine integral_eq_zero_of_hasDerivAt_of_integrable (fun x => ?_) ((i1.const_mul _).add (i0.const_mul _)) i0
    have := (((((hasDerivAt_id (x : ℂ)).pow 2).const_mul b).add ((hasDerivAt_id (x : ℂ)).const_mul c)).add_const 0).cexp.comp_ofReal
    convert this using 1
    · rfl
    · simp; ring
  simp only [gR, Real.exp_neg, ← ht]
  split_ifs
  · simp only [mul_assoc _ _ (cexp _), e, ofReal_mul t, mul_assoc (t : ℂ)]
    rw [integral_const_mul]
    have b0 : 2 * b ≠ 0 := by simp [b, t', p']
    apply mul_left_cancel₀ b0
    rw [mul_left_comm, eq_neg_of_add_eq_zero_left h1, h0]
    simp only [b, c]; push_cast; field_simp
  · simp only [one_mul, e, h0]
lemma fourier_complexGaussian₂ (u : ℝ) (y : ℂ) :
    ∫ z : ℂ, gC u z * cexp (2 * π * I * (2 * (z * y).re : ℝ)) = 1 / 2 * (Real.exp (-(2 * u)) : ℝ) * gC (-u) y := by
  set t := Real.exp u with ht
  have t0 : 0 < t := Real.exp_pos u
  have t' : (t : ℂ) ≠ 0 := by exact_mod_cast t0.ne'
  have p' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ℂ) (b := (2 * π * t ^ 2 : ℝ))
    (by rw [ofReal_re]; positivity) (4 * π * I) (starRingEnd ℂ y)
  rw [show Real.exp (-(2 * u)) = t⁻¹ ^ 2 by rw [ht, ← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; push_cast; ring]
  simp only [gC, Real.exp_neg, ← ht]
  convert this using 2
  · ext z; rw [← Complex.exp_add]; congr 1; simp; ring
  · simp; field_simp
  · congr 1; simp only [norm_conj]; push_cast; field_simp; rw [I_sq]; ring
end ClassFieldsTheory.Th
end
end
section
open MeasureTheory Set Complex
noncomputable section
namespace ClassFieldsTheory.Th
variable {ι : Type} [Fintype ι]
def halfOpenLatticeCube (k : ι → ℤ) : Set (ι → ℝ) := {x | ∀ i, x i ∈ Ioc (k i : ℝ) (k i + 1)}
lemma measurableSet_halfOpenLatticeCube (k : ι → ℤ) : MeasurableSet (halfOpenLatticeCube k) := by
  have : halfOpenLatticeCube k = Set.pi univ fun i => Ioc (k i : ℝ) (k i + 1) := by ext; simp [halfOpenLatticeCube]
  rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
lemma hasSum_cube {F : (ι → ℝ) → ℂ} (hF : Integrable F) :
    HasSum (fun k : ι → ℤ => ∫ x in halfOpenLatticeCube 0, F (x + fun i => (k i : ℝ))) (∫ x, F x) := by
  have U : (⋃ k : ι → ℤ, halfOpenLatticeCube k) = univ := eq_univ_of_forall fun x =>
    mem_iUnion.2 ⟨fun i => ⌈x i⌉ - 1, fun i => by
      push_cast; exact ⟨by linarith [Int.ceil_lt_add_one (x i)], by linarith [Int.le_ceil (x i)]⟩⟩
  have h := hasSum_integral_iUnion (μ := volume) (f := F) measurableSet_halfOpenLatticeCube (fun k l hkl => ?_) (by rw [U]; exact hF.integrableOn)
  · rw [U, Measure.restrict_univ] at h
    refine h.congr_fun fun k => Eq.symm ?_
    rw [← (measurePreserving_add_right volume (fun i => (k i : ℝ))).setIntegral_preimage_emb
      (measurableEmbedding_addRight _)]
    congr 2; ext x; simp [halfOpenLatticeCube, add_comm (x _)]
  · refine Set.disjoint_left.2 fun x h1 h2 => hkl (funext fun i => ?_)
    have a := h1 i; have b := h2 i
    have : (k i : ℝ) < l i + 1 := a.1.trans_le b.2
    have : (l i : ℝ) < k i + 1 := b.1.trans_le a.2
    have : k i < l i + 1 := by exact_mod_cast ‹(k i : ℝ) < l i + 1›
    have : l i < k i + 1 := by exact_mod_cast ‹(l i : ℝ) < k i + 1›
    omega
def ch (k : ι → ℤ) (x : ι → ℝ) : ℂ := cexp (2 * Real.pi * I * (∑ i, k i * x i : ℝ))
lemma torusChar_add_int (k l : ι → ℤ) (x : ι → ℝ) : ch k (x + fun i => (l i : ℝ)) = ch k x := by
  have : (∑ i, k i * (x + fun i => (l i : ℝ)) i : ℝ) = (∑ i, k i * x i : ℝ) + (∑ i, k i * l i : ℤ) := by
    simp [mul_add, Finset.sum_add_distrib]
  rw [ch, ch, this, ofReal_add, mul_add, Complex.exp_add, ofReal_intCast, mul_comm _ ((_ : ℤ) : ℂ),
    exp_int_mul_two_pi_mul_I, mul_one]
lemma norm_torusChar (k : ι → ℤ) (x : ι → ℝ) : ‖ch k x‖ = 1 := by
  rw [ch, norm_exp]; simp [-ofReal_sum]
lemma continuous_torusChar (k : ι → ℤ) : Continuous (ch k) := by unfold ch; fun_prop
lemma mFourier_eq_torusChar (k : ι → ℤ) (x : ι → ℝ) : UnitAddTorus.mFourier k (fun i => (x i : UnitAddCircle)) = ch k x := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, ch, ← Complex.exp_sum]
  congr 1; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
theorem poisson0 {f : (ι → ℝ) → ℂ} (fc : Continuous f) (fi : Integrable f)
    (fb : ∀ K, IsCompact K → ∃ u : (ι → ℤ) → ℝ, Summable u ∧ ∀ x ∈ K, ∀ k, ‖f (x + fun i => (k i : ℝ))‖ ≤ u k)
    (fs : Summable fun k => ∫ x, f x * ch k x) :
    ∑' k : ι → ℤ, f (fun i => k i) = ∑' k, ∫ x, f x * ch k x := by
  let g : (ι → ℝ) → ℂ := fun x => ∑' k : ι → ℤ, f (x + fun i => (k i : ℝ))
  have gc : Continuous g := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨K, k1, k2⟩ := exists_compact_mem_nhds x
    obtain ⟨u, u1, u2⟩ := fb K k1
    exact (continuousOn_tsum (fun r => (by fun_prop : Continuous _).continuousOn) u1
      fun r y hy => u2 y hy r).continuousAt k2
  have gp (x) (l : ι → ℤ) : g (x + fun i => (l i : ℝ)) = g x := by
    refine (tsum_congr fun k => ?_).trans ((Equiv.addLeft l).tsum_eq (fun k : ι → ℤ => f (x + fun i => (k i : ℝ))))
    congr 1; ext i; simp [add_assoc]
  have hG (x : ι → ℝ) : g (fun i => Quotient.out (x i : UnitAddCircle)) = g x := by
    have this (i) : ∃ l : ℤ, Quotient.out (x i : UnitAddCircle) = x i + l := by
      obtain ⟨⟨_, l, rfl⟩, h⟩ := QuotientAddGroup.mk_out_eq_add (AddSubgroup.zmultiples (1 : ℝ)) (x i)
      exact ⟨l, by simpa using h⟩
    choose l hl using this
    rw [← gp x l]; congr 1; ext i; exact hl i
  have q : IsOpenQuotientMap (Pi.map fun (_ : ι) (x : ℝ) => (x : UnitAddCircle)) :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  let G : C(UnitAddTorus ι, ℂ) := ⟨fun t => g fun i => Quotient.out (t i), by
    rw [← q.continuous_comp_iff]; convert gc using 1; ext x; exact hG x⟩
  have GG (x : ι → ℝ) : G (fun i => x i) = g x := hG x
  have co (k) : UnitAddTorus.mFourierCoeff G k = ∫ x, f x * ch (-k) x := by
    rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ 0]
    have hi : Integrable fun x => f x * ch (-k) x :=
      fi.mul_bdd (c := 1) (continuous_torusChar _).aestronglyMeasurable (.of_forall fun x => (norm_torusChar _ _).le)
    have e : {x : ι → ℝ | ∀ i, x i ∈ Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} = halfOpenLatticeCube 0 := by ext; simp [halfOpenLatticeCube]
    obtain ⟨u, u1, u2⟩ := fb (Icc 0 1) isCompact_Icc
    have sub : halfOpenLatticeCube (0 : ι → ℤ) ⊆ Icc 0 1 := fun x h =>
      ⟨fun i => by simpa using (h i).1.le, fun i => by simpa using (h i).2⟩
    have fin : IsFiniteMeasure (volume.restrict (halfOpenLatticeCube (0 : ι → ℤ))) :=
      ⟨by simpa using (measure_mono sub).trans_lt isCompact_Icc.measure_lt_top⟩
    rw [e]
    refine HasSum.unique ?_ (hasSum_cube hi)
    refine hasSum_integral_of_dominated_convergence (fun l _ => u l)
      (fun l => Continuous.aestronglyMeasurable (by have := continuous_torusChar (-k); fun_prop)) (fun l => ?_)
      (.of_forall fun _ => u1) (integrable_const _) ?_
    · filter_upwards [ae_restrict_mem (measurableSet_halfOpenLatticeCube 0)] with x hx
      rw [norm_mul, norm_torusChar, mul_one]; exact u2 x (sub hx) l
    · filter_upwards [ae_restrict_mem (measurableSet_halfOpenLatticeCube 0)] with x hx
      simp only [torusChar_add_int, GG, mFourier_eq_torusChar, smul_eq_mul]; rw [mul_comm]
      exact (Summable.of_norm_bounded u1 (u2 x (sub hx))).hasSum.mul_right _
  have := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := G)
    (by rw [funext co]; exact (Equiv.neg _).summable_iff.2 fs) (fun i => ((0 : ι → ℝ) i : UnitAddCircle))
  rw [GG] at this
  simp only [mFourier_eq_torusChar, co, ch, Pi.zero_apply, mul_zero, Finset.sum_const_zero, ofReal_zero, exp_zero, smul_eq_mul, mul_one] at this
  rw [← (Equiv.neg _).tsum_eq fun k => ∫ x, f x * ch k x]
  simpa [g, ch] using this.tsum_eq.symm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
lemma map_basis (b : Module.Basis ι ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure] (F : E → ℂ) :
    (Integrable F μ → Integrable fun x => F (b.equivFun.symm x)) ∧
    ∫ x, F x ∂μ = μ.real (ZSpan.fundamentalDomain b) * ∫ x, F (b.equivFun.symm x) := by
  have := Module.Finite.of_basis b
  let e := b.equivFunL.symm
  have h := Measure.isAddLeftInvariant_eq_smul μ (volume.map e)
  set c := μ.addHaarScalarFactor (volume.map e)
  have c0 : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have me := e.toHomeomorph.measurableEmbedding
  have v : μ.real (ZSpan.fundamentalDomain b) = c := by
    rw [h, measureReal_nnreal_smul_apply, Measure.real]
    erw [me.map_apply]
    have : e ⁻¹' ZSpan.fundamentalDomain b = Set.pi univ fun _ => Ico 0 1 := by
      ext x
      have : ⇑(b.repr (e x)) = x := b.equivFun.apply_symm_apply x
      simp [ZSpan.fundamentalDomain, this]
    erw [this]; simp [volume_pi_pi]
  constructor
  · intro hF
    rw [h] at hF
    exact me.integrable_map_iff.1 ((integrable_smul_measure (by simpa using c0.ne') (by simp)).1 hF)
  · rw [v]; conv_lhs => rw [h]
    rw [integral_smul_nnreal_measure]; erw [me.integral_map]; rfl
theorem poisson (b : Module.Basis ι ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℂ} (fc : Continuous f)
    (fi : Integrable f μ) (fb : ∀ K, IsCompact K → ∃ u : (ι → ℤ) → ℝ, Summable u ∧ ∀ x ∈ K, ∀ k,
      ‖f (x + b.equivFun.symm fun i => (k i : ℝ))‖ ≤ u k)
    (fs : Summable fun k => ∫ x, f x * ch k (b.equivFun x) ∂μ) :
    μ.real (ZSpan.fundamentalDomain b) * ∑' k : ι → ℤ, f (b.equivFun.symm fun i => k i) =
      ∑' k, ∫ x, f x * ch k (b.equivFun x) ∂μ := by
  have ec : Continuous b.equivFun.symm := b.equivFunL.symm.continuous
  have h (k) := (map_basis b μ fun x => f x * ch k (b.equivFun x)).2
  simp only [LinearEquiv.apply_symm_apply] at h
  have c0 : (μ.real (ZSpan.fundamentalDomain b) : ℂ) ≠ 0 := by
    have := Module.Finite.of_basis b
    exact_mod_cast (measureReal_ne_zero_iff (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne).2
      (ZSpan.measure_fundamentalDomain_ne_zero b)
  simp only [h] at fs ⊢
  rw [tsum_mul_left, poisson0 (f := fun x => f (b.equivFun.symm x)) (fc.comp ec) ((map_basis b μ f).1 fi) ?_
    ((summable_mul_left_iff c0).1 fs)]
  intro K hK
  obtain ⟨u, u1, u2⟩ := fb _ (hK.image ec)
  exact ⟨u, u1, fun x hx k => by rw [map_add]; exact u2 _ ⟨x, hx, rfl⟩ k⟩
end ClassFieldsTheory.Th
end
end
