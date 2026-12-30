import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.IntermediateStatements
open MeasureTheory Filter Topology
noncomputable section
namespace EisensteinContinuation
namespace Data
variable {X : Type} {d : Data X}
theorem Basic.npos (hb : d.Basic) (x : X) (r : ℝ) : 0 < d.nrm x ^ r :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (hb.nrm_ge x)) r
theorem Bd.nonneg (hb : d.Basic) {r B φ} (h : d.Bd r B φ) (x : X) : 0 ≤ B :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h x)) (hb.npos x r)
theorem Bd.mono (hb : d.Basic) {r r' B B' φ} (h : d.Bd r B φ) (hr : r ≤ r') (hB : B ≤ B') : d.Bd r' B' φ :=
  fun x => (h x).trans (mul_le_mul hB (Real.rpow_le_rpow_of_exponent_le (hb.nrm_ge x) hr)
    (hb.npos x r).le ((h.nonneg hb x).trans hB))
theorem Bd.add {r B B' φ φ'} (h : d.Bd r B φ) (h' : d.Bd r B' φ') : d.Bd r (B + B') (φ + φ') :=
  fun x => (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (h x) (h' x))
theorem Bd.smul {r B φ} (h : d.Bd r B φ) (c : ℂ) : d.Bd r (‖c‖ * B) (c • φ) := fun x => by
  rw [Pi.smul_apply, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h x) (norm_nonneg _)
theorem Bd.sub {r B B' φ φ'} (h : d.Bd r B φ) (h' : d.Bd r B' φ') : d.Bd r (B + B') (φ - φ') :=
  fun x => (norm_sub_le _ _).trans (by rw [add_mul]; exact add_le_add (h x) (h' x))
theorem constantTerm_smul₂ (j) (c : ℂ) (φ : X → ℂ) : d.constantTerm₂ j (c • φ) = c • d.constantTerm₂ j φ := by
  funext x; simp only [constantTerm₂, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]; congr 1; funext u; ring
theorem Basic.constantTerm_add₂ (hb : d.Basic) (j) {φ φ'} (h : φ ∈ d.𝒞) (h' : φ' ∈ d.𝒞) :
    d.constantTerm₂ j (φ + φ') = d.constantTerm₂ j φ + d.constantTerm₂ j φ' := by
  funext x; simp only [constantTerm₂, Pi.add_apply, mul_add]
  exact integral_add (hb.constantTermIntegrable j φ h x) (hb.constantTermIntegrable j φ' h' x)
theorem Basic.constantTerm_sub (hb : d.Basic) (j) {φ φ'} (h : φ ∈ d.𝒞) (h' : φ' ∈ d.𝒞) :
    d.constantTerm₂ j (φ - φ') = d.constantTerm₂ j φ - d.constantTerm₂ j φ' := by
  funext x; simp only [constantTerm₂, Pi.sub_apply, mul_sub]
  exact integral_sub (hb.constantTermIntegrable j φ h x) (hb.constantTermIntegrable j φ' h' x)
theorem constantTerm_zero₂ (j) : d.constantTerm₂ j 0 = 0 := by funext x; simp [constantTerm₂]
theorem Basic.constantTerm_finset_sum (hb : d.Basic) (j) {ι : Type} (s : Finset ι) (φ : ι → X → ℂ) (h : ∀ i ∈ s, φ i ∈ d.𝒞) :
    d.constantTerm₂ j (∑ i ∈ s, φ i) = ∑ i ∈ s, d.constantTerm₂ j (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [constantTerm_zero₂]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hb.constantTerm_add₂ j (h a (by simp))
      (Submodule.sum_mem _ fun i hi => h i (by simp [hi])), ih fun i hi => h i (by simp [hi])]
theorem Basic.norm_constantTerm_le_of_ae_le (hb : d.Basic) (j) (x : X) {φ : X → ℂ} {K : ℝ}
    (h : ∀ᵐ u ∂d.ν j, ‖φ (d.nn j u x)‖ ≤ K) : ‖d.constantTerm₂ j φ x‖ ≤ K := by
  have := hb.prob j
  have := norm_integral_le_of_norm_le_const (μ := d.ν j) (C := K)
    (f := fun u => d.cf j u * φ (d.nn j u x)) (by
      filter_upwards [h] with u hu
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb.norm_coeff_le_one₂ j u)).trans hu)
  simpa [constantTerm₂] using this
theorem Basic.exists_norm_constantTerm_le_mul (hb : d.Basic) (j) (x : X) (r : ℝ) :
    ∃ C, ∀ φ B, d.Bd r B φ → ‖d.constantTerm₂ j φ x‖ ≤ C * B := by
  obtain ⟨C, hC⟩ := hb.norm_ae_bounded j x
  refine ⟨C ^ |r|, fun φ B h => hb.norm_constantTerm_le_of_ae_le j x ?_⟩
  filter_upwards [hC] with u hu
  refine (h.mono hb (le_abs_self r) le_rfl _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (zero_le_one.trans (hb.nrm_ge _)) hu (abs_nonneg r))
    (h.nonneg hb x)
theorem wt_add (r) (φ φ' : X → ℂ) : d.wt r (φ + φ') = d.wt r φ + d.wt r φ' := by
  funext y; simp [wt, add_mul]
theorem wt_smul (r) (c : ℂ) (φ : X → ℂ) : d.wt r (c • φ) = c • d.wt r φ := by
  funext y; simp [wt, mul_assoc]
theorem Basic.wt_meas (hb : d.Basic) (r) {φ} (h : φ ∈ d.𝒞) : AEStronglyMeasurable (d.wt r φ) d.μ :=
  (hb.meas φ h).mul (Complex.measurable_ofReal.comp_aemeasurable
    (hb.meas_nrm.pow_const (-r))).aestronglyMeasurable
theorem Basic.wt_le (hb : d.Basic) {r B φ} (h : d.Bd r B φ) (y) : ‖d.wt r φ y‖ ≤ B := by
  have h1 := hb.npos (d.σ y) r
  have h0 : 0 ≤ d.nrm (d.σ y) := zero_le_one.trans (hb.nrm_ge _)
  rw [wt, norm_mul, Complex.norm_real, Real.rpow_neg h0, Real.norm_of_nonneg (inv_nonneg.2 h1.le),
    ← div_eq_mul_inv, div_le_iff₀ h1]
  exact h _
theorem Basic.inE (hb : d.Basic) {r B φ} (hφ : φ ∈ d.𝒞) (h : d.Bd r B φ) : d.InWeightedL2 r φ := by
  have := hb.fin
  exact ⟨hφ, MemLp.of_bound (hb.wt_meas r hφ) B (ae_of_all _ (hb.wt_le h))⟩
def WeightedFunctionSubmodule (d : Data X) (r : ℝ) : Submodule ℂ (X → ℂ) where
  carrier := {φ | d.InWeightedL2 r φ}
  zero_mem' := ⟨d.𝒞.zero_mem, by
    have : d.wt r 0 = 0 := by funext y; simp [wt]
    rw [this]; exact MemLp.zero⟩
  add_mem' := fun a b => ⟨d.𝒞.add_mem a.1 b.1, by rw [wt_add]; exact a.2.add b.2⟩
  smul_mem' := fun c _ a => ⟨d.𝒞.smul_mem c a.1, by rw [wt_smul]; exact a.2.const_smul c⟩
def weightedToLp (d : Data X) (r : ℝ) : d.WeightedFunctionSubmodule r →ₗ[ℂ] Lp ℂ 2 d.μ where
  toFun φ := φ.2.2.toLp _
  map_add' a b := by
    rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (by rw [Submodule.coe_add, wt_add])
  map_smul' c a := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (by rw [Submodule.coe_smul, wt_smul])
theorem norm_weightedL2Embedding (r) (φ : d.WeightedFunctionSubmodule r) : ‖d.weightedToLp r φ‖ = d.weightedL2Norm r φ.1 := Lp.norm_toLp _ φ.2.2
theorem jL_ae_eq_wt (r) (φ : d.WeightedFunctionSubmodule r) : (d.weightedToLp r φ : d.Y → ℂ) =ᵐ[d.μ] d.wt r φ.1 := MemLp.coeFn_toLp φ.2.2
theorem Basic.weightedL2Embedding_injective (hb : d.Basic) (r) : Function.Injective (d.weightedToLp r) := by
  rw [injective_iff_map_eq_zero]
  intro φ h
  refine Subtype.ext (hb.inj φ.1 φ.2.1 ?_)
  have h1 := jL_ae_eq_wt r φ
  rw [h] at h1
  filter_upwards [h1, Lp.coeFn_zero ℂ 2 d.μ] with y hy hy0
  rw [hy0] at hy
  have := (hb.npos (d.σ y) (-r)).ne'
  simpa [wt, this] using hy.symm
theorem Basic.nE_le (hb : d.Basic) (r) : ∃ C, 0 ≤ C ∧ ∀ φ, ∀ B, 0 ≤ B → d.Bd r B φ → d.weightedL2Norm r φ ≤ C * B := by
  have := hb.fin
  refine ⟨(d.μ Set.univ ^ (2 : ENNReal).toReal⁻¹).toReal, ENNReal.toReal_nonneg, fun φ B hB h => ?_⟩
  by_cases hm : AEStronglyMeasurable (d.wt r φ) d.μ
  swap
  · change (eLpNorm (d.wt r φ) 2 d.μ).toReal ≤ _
    rw [eLpNorm_of_not_aestronglyMeasurable hm, ENNReal.toReal_top]
    exact mul_nonneg ENNReal.toReal_nonneg hB
  have := eLpNorm_le_of_ae_bound (p := 2) (μ := d.μ) hm (ae_of_all _ (hb.wt_le h))
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (measure_ne_top _ _)) ENNReal.ofReal_ne_top) this
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] at h2
theorem nE_nonneg (r φ) : 0 ≤ d.weightedL2Norm r φ := ENNReal.toReal_nonneg
theorem flatSection_apply (s f x) : d.flatSection s f x = Complex.exp (s * d.H x) * f x := rfl
theorem flatSection_flatSection (s t : ℂ) (f) : d.flatSection s (d.flatSection t f) = d.flatSection (s + t) f := by
  funext x; simp only [flatSection_apply, add_mul, Complex.exp_add]; ring
theorem flatSection_zero (f) : d.flatSection 0 f = f := by funext x; simp [flatSection_apply]
theorem mulHeightFunction_add (b f g) : d.mulHeightFunction b (f + g) = d.mulHeightFunction b f + d.mulHeightFunction b g := by
  funext x; simp [mulHeightFunction, mul_add]
theorem mulHeightFunction_smul (b) (c : ℂ) (f) : d.mulHeightFunction b (c • f) = c • d.mulHeightFunction b f := by
  funext x; simp [mulHeightFunction]; ring
theorem flatSection_add (s f g) : d.flatSection s (f + g) = d.flatSection s f + d.flatSection s g := mulHeightFunction_add _ _ _
theorem flatSection_smul (s) (c : ℂ) (f) : d.flatSection s (c • f) = c • d.flatSection s f := mulHeightFunction_smul _ _ _
theorem adm_exp {s : ℂ} (hs : d.ρ < s.re) : d.Adm fun t => Complex.exp (s * t) :=
  ⟨by fun_prop, 1, s.re, hs, fun t => by simp [Complex.norm_exp]⟩
theorem Basic.flatSection_mem_ambientSpace (hb : d.Basic) (s) {φ} (h : φ ∈ d.𝒢) : d.flatSection s φ ∈ d.𝒢 :=
  hb.mul_G _ (by fun_prop) φ h
theorem Basic.integrable_petersson_integrand (hb : d.Basic) {r B φ c} (hφ : φ ∈ d.𝒞) (h : d.Bd r B φ) (hc : d.IsRapidlyDecreasingCusp c) :
    Integrable (fun y => φ (d.σ y) * starRingEnd ℂ (c (d.σ y))) d.μ ∧
      ∀ B', d.Bd (-r) B' c → ∀ y, ‖φ (d.σ y) * starRingEnd ℂ (c (d.σ y))‖ ≤ B' * B := by
  have := hb.fin
  have key : ∀ B', d.Bd (-r) B' c → ∀ y, ‖φ (d.σ y) * starRingEnd ℂ (c (d.σ y))‖ ≤ B' * B := by
    intro B' h' y
    rw [norm_mul, Complex.norm_conj]
    refine (mul_le_mul (h _) (h' _) (norm_nonneg _) ((norm_nonneg _).trans (h _))).trans (le_of_eq ?_)
    rw [Real.rpow_neg (zero_le_one.trans (hb.nrm_ge _))]
    have := (hb.npos (d.σ y) r).ne'
    field_simp
  obtain ⟨B', h'⟩ := hc.2.2 (-r)
  exact ⟨Integrable.of_bound ((hb.meas φ hφ).mul
    (Complex.continuous_conj.comp_aestronglyMeasurable (hb.meas c hc.1))) _ (ae_of_all _ (key B' h')), key⟩
theorem Basic.exists_norm_peterssonInner_le_mul (hb : d.Basic) (r) {c} (hc : d.IsRapidlyDecreasingCusp c) :
    ∃ C, ∀ φ ∈ d.𝒞, ∀ B, d.Bd r B φ → ‖d.ip φ c‖ ≤ C * B := by
  have := hb.fin
  obtain ⟨B', h'⟩ := hc.2.2 (-r)
  refine ⟨B' * d.μ.real Set.univ, fun φ hφ B h => ?_⟩
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ ((hb.integrable_petersson_integrand hφ h hc).2 B' h'))).trans (le_of_eq ?_)
  ring
theorem peterssonInner_smul_left (a : ℂ) (φ c) : d.ip (a • φ) c = a * d.ip φ c := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, mul_assoc]; exact integral_const_mul _ _
theorem Basic.peterssonInner_add_left (hb : d.Basic) {r B B' φ φ' c} (hφ : φ ∈ d.𝒞) (h : d.Bd r B φ) (hφ' : φ' ∈ d.𝒞)
    (h' : d.Bd r B' φ') (hc : d.IsRapidlyDecreasingCusp c) : d.ip (φ + φ') c = d.ip φ c + d.ip φ' c := by
  simp only [ip, Pi.add_apply, add_mul]
  exact integral_add (hb.integrable_petersson_integrand hφ h hc).1 (hb.integrable_petersson_integrand hφ' h' hc).1
theorem ae_eq_zero_of_integral_mul_conj_eq_zero {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {f : Y → ℂ}
    (hi : Integrable (fun y => f y * starRingEnd ℂ (f y)) μ)
    (h : ∫ y, f y * starRingEnd ℂ (f y) ∂μ = 0) : f =ᵐ[μ] 0 := by
  simp only [Complex.mul_conj] at hi h
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at h
  have hi' : Integrable (fun y => Complex.normSq (f y)) μ := by simpa using hi.re
  have := (integral_eq_zero_iff_of_nonneg (fun y => Complex.normSq_nonneg _) hi').1 h
  filter_upwards [this] with y hy
  simpa using hy
theorem Hecke.zero (hh : d.Hecke) (h) : d.R h 0 = 0 := by simpa using hh.smul h 0 0
theorem Hecke.sub (hh : d.Hecke) (h) {φ φ'} (a : φ ∈ d.𝒢) (b : φ' ∈ d.𝒢) :
    d.R h (φ - φ') = d.R h φ - d.R h φ' := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ φ', hh.add h φ a _ (d.𝒢.smul_mem _ b), hh.smul]; simp [sub_eq_add_neg]
def Hecke.HeckeLinearMap₃ (hh : d.Hecke) (h : d.ℋ) : d.𝒢 →ₗ[ℂ] d.𝒢 where
  toFun φ := ⟨d.R h φ.1, hh.mem_G h φ.1 φ.2⟩
  map_add' a b := Subtype.ext (hh.add h a.1 a.2 b.1 b.2)
  map_smul' c a := Subtype.ext (hh.smul h c a.1)
theorem Hecke.sum (hh : d.Hecke) (h) {ι : Type} (s : Finset ι) (φ : ι → X → ℂ) (hφ : ∀ i ∈ s, φ i ∈ d.𝒢) :
    d.R h (∑ i ∈ s, φ i) = ∑ i ∈ s, d.R h (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hh.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hh.add h _ (hφ a (by simp)) _
      (Submodule.sum_mem _ fun i hi => hφ i (by simp [hi])), ih fun i hi => hφ i (by simp [hi])]
theorem Hecke.hecke_iterate_mem_ambientSpace (hh : d.Hecke) (h i) {φ} (a : φ ∈ d.𝒢) : (d.R h)^[i] φ ∈ d.𝒢 := by
  induction i with
  | zero => exact a
  | succ i ih => rw [Function.iterate_succ_apply']; exact hh.mem_G h _ ih
theorem Hecke.hecke_iterate_mem_automorphicSpace (hh : d.Hecke) (h i) {φ} (a : φ ∈ d.𝒞) : (d.R h)^[i] φ ∈ d.𝒞 := by
  induction i with
  | zero => exact a
  | succ i ih => rw [Function.iterate_succ_apply']; exact hh.mem_C h _ ih
theorem Hecke.iterate_E (hh : d.Hecke) (h i) {r φ} (a : d.InWeightedL2 r φ) : d.InWeightedL2 r ((d.R h)^[i] φ) := by
  induction i with
  | zero => exact a
  | succ i ih => rw [Function.iterate_succ_apply']; exact ((hh.bdd h r).choose_spec _ ih).1
theorem Hecke.iterate_constantTerm₂ (hh : d.Hecke) (h i j) {φ} (a : φ ∈ d.𝒞) :
    d.constantTerm₂ j ((d.R h)^[i] φ) = (d.R h)^[i] (d.constantTerm₂ j φ) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hh.ct h j _ (hh.hecke_iterate_mem_automorphicSpace h i a), ih]
end Data
end EisensteinContinuation
