import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LoneResidue
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base}

theorem placeNorm_pos₆ (hB : B.toPlaces.HasBoundedNormMultiplicity) (p : B.P) : 0 < nm p := pow_pos (by linarith [hB.1 (pl p)]) _

theorem sh_exp (hB : B.toPlaces.HasBoundedNormMultiplicity) (a : B.P → ℂ) (u : ℂ) (p : B.P) :
    sh a u p = a p * exp (Complex.log (nm p) * -u) := by
  rw [sh, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 (placeNorm_pos₆ hB p).ne')]

theorem cont_sh (hB : B.toPlaces.HasBoundedNormMultiplicity) {Q : Type} [TopologicalSpace Q] {a : Q → B.P → ℂ} {u : Q → ℂ}
    (ha : ∀ p, Continuous fun q => a q p) (hu : Continuous u) (p : B.P) :
    Continuous fun q => sh (a q) (u q) p := by
  simp only [sh_exp hB]; fun_prop

theorem diff_sh (hB : B.toPlaces.HasBoundedNormMultiplicity) (a : B.P → ℂ) {u : ℂ → ℂ} (hu : Differentiable ℂ u) (p : B.P) :
    Differentiable ℂ fun w => sh a (u w) p := by
  simp only [sh_exp hB]; fun_prop

theorem mono_cont {Q : Type} [TopologicalSpace Q] {l : Q → B.P → ℂ}
    (h : ∀ p, Continuous fun q => l q p) (μ : B.P →₀ ℕ) : Continuous fun q => mono (l q) μ :=
  continuous_finsetProd _ fun p _ => (h p).pow _

theorem mono_diff {l : ℂ → B.P → ℂ} (h : ∀ p, Differentiable ℂ fun q => l q p) (μ : B.P →₀ ℕ) :
    Differentiable ℂ fun q => mono (l q) μ :=
  Differentiable.fun_finsetProd fun p _ => (h p).pow _

theorem mono_smul (t : ℂ) (l : B.P → ℂ) (μ : B.P →₀ ℕ) :
    mono (t • l) μ = t ^ (μ.sum fun _ k => k) * mono l μ := by
  simp only [mono, Finsupp.prod, Finsupp.sum, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem lenFin (hm : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (Y : ℝ) : {μ : B.P →₀ ℕ | (len μ : ℝ) ≤ Y}.Finite :=
  ((hm B.toPlaces hB).2.1 Y).2

theorem exists_finset_cutExp_eq_sum (hm : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (Y : ℝ) (hY : 0 < Y) :
    ∃ S : Finset (B.P →₀ ℕ), ∀ l : B.P → ℂ,
      lengthTruncatedExponential l Y = ∑ μ ∈ S, (η₀ (Real.log (len μ / Y)) : ℂ) * mono l μ / fact μ := by
  refine ⟨(lenFin hm hB (Real.exp 1 * Y)).toFinset, fun l => finsum_eq_sum_of_support_subset _ ?_⟩
  intro μ hμ
  simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  by_contra hlt
  have hlt' : Real.exp 1 ≤ (len μ : ℝ) / Y := by
    rw [le_div_iff₀ hY]; linarith
  have h1 : (1 : ℝ) ≤ Real.log (len μ / Y) := by
    have := Real.log_le_log (Real.exp_pos 1) hlt'
    rwa [Real.log_exp] at this
  apply hμ
  simp [η₀, Real.smoothTransition.zero_of_nonpos (show 1 - Real.log (len μ / Y) ≤ 0 by linarith)]

theorem continuous_cutExp (hm : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (Y : ℝ) (hY : 0 < Y) {Q : Type} [TopologicalSpace Q]
    {l : Q → B.P → ℂ} (h : ∀ p, Continuous fun q => l q p) : Continuous fun q => lengthTruncatedExponential (l q) Y := by
  obtain ⟨S, hS⟩ := exists_finset_cutExp_eq_sum hm hB Y hY
  simp only [hS]
  exact continuous_finsetSum _ fun μ _ => (continuous_const.mul (mono_cont h μ)).div_const _

theorem differentiable_cutExp (hm : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (Y : ℝ) (hY : 0 < Y)
    {l : ℂ → B.P → ℂ} (h : ∀ p, Differentiable ℂ fun q => l q p) :
    Differentiable ℂ fun q => lengthTruncatedExponential (l q) Y := by
  obtain ⟨S, hS⟩ := exists_finset_cutExp_eq_sum hm hB Y hY
  simp only [hS]
  exact Differentiable.fun_sum fun μ _ => ((differentiable_const _).mul (mono_diff h μ)).div_const _

theorem sReg_expand (hm : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (Y : ℝ) :
    ∃ (S : Finset (B.P →₀ ℕ)) (A E : (B.P →₀ ℕ) → (B.P →₀ ℕ) → ℂ), ∀ l : B.P → ℂ,
      sReg l Y = ∑ μ ∈ S, mono l μ / fact μ +
        ∑ μ ∈ S, ∑ ν ∈ S, mono l μ / fact μ * (mono l ν / fact ν) * ((∑' p, l p) * A μ ν - E μ ν) := by
  let S := (lenFin hm hB Y).toFinset
  let n : (B.P →₀ ℕ) → ℕ := fun μ => μ.sum fun _ k => k
  refine ⟨S, fun μ ν => ∫ t in (0:ℝ)..1, (1 - (t:ℂ)) ^ n μ * (t:ℂ) ^ n ν,
    fun μ ν => ∫ t in (0:ℝ)..1, (1 - (t:ℂ)) ^ n μ * ((n ν : ℂ) * (t:ℂ) ^ (n ν - 1)), fun l => ?_⟩
  have he : ∀ t : ℂ, eT l Y t = ∑ μ ∈ S, t ^ n μ * (mono l μ / fact μ) := by
    intro t
    have h2 := finsum_mem_eq_finite_toFinset_sum
      (f := fun μ => mono (t • l) μ / (fact μ : ℂ)) (lenFin hm hB Y)
    simp only [Set.mem_ofPred_eq] at h2
    rw [eT, h2]
    exact Finset.sum_congr rfl fun μ _ => by rw [mono_smul, mul_div_assoc]
  have hd : ∀ t : ℂ, deriv (eT l Y) t = ∑ μ ∈ S, (n μ : ℂ) * t ^ (n μ - 1) * (mono l μ / fact μ) := by
    intro t
    rw [funext he]
    exact (HasDerivAt.fun_sum fun μ _ => (hasDerivAt_pow (n μ) t).mul_const _).deriv
  unfold sReg
  congr 1
  · simp [he]
  have hpt : ∀ t : ℝ, eT l Y (1 - t) * gT l Y t = ∑ μ ∈ S, ∑ ν ∈ S,
      mono l μ / fact μ * (mono l ν / fact ν) * ((∑' p, l p) * ((1 - (t:ℂ)) ^ n μ * (t:ℂ) ^ n ν) -
        (1 - (t:ℂ)) ^ n μ * ((n ν : ℂ) * (t:ℂ) ^ (n ν - 1))) := by
    intro t
    rw [gT, hd, he, he, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  simp only [hpt]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun μ _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun ν _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul]
      · exact (by fun_prop : Continuous _).intervalIntegrable _ _
      · exact (by fun_prop : Continuous _).intervalIntegrable _ _
    · exact fun ν _ => (by fun_prop : Continuous _).intervalIntegrable _ _
  · exact fun μ _ => (by fun_prop : Continuous _).intervalIntegrable _ _

theorem tsum_fin {l : B.P → ℂ} (F : Finset B.P) (hl : ∀ p ∉ F, l p = 0) : ∑' p, l p = ∑ p ∈ F, l p :=
  tsum_eq_sum hl

theorem sReg_cont (hm : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (Y : ℝ) (F : Finset B.P) {Q : Type} [TopologicalSpace Q]
    {l : Q → B.P → ℂ} (h : ∀ p, Continuous fun q => l q p) (hl : ∀ q, ∀ p ∉ F, l q p = 0) :
    Continuous fun q => sReg (l q) Y := by
  obtain ⟨S, A, E, hS⟩ := sReg_expand hm hB Y
  simp only [hS, fun q => tsum_fin F (hl q)]
  have := mono_cont h
  fun_prop

theorem sReg_diff (hm : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (Y : ℝ) (F : Finset B.P)
    {l : ℂ → B.P → ℂ} (h : ∀ p, Differentiable ℂ fun q => l q p) (hl : ∀ q, ∀ p ∉ F, l q p = 0) :
    Differentiable ℂ fun q => sReg (l q) Y := by
  obtain ⟨S, A, E, hS⟩ := sReg_expand hm hB Y
  simp only [hS, fun q => tsum_fin F (hl q)]
  have := mono_diff h
  fun_prop

def wg (u : ℝ) : ℝ := (1 + u ^ 2)⁻¹

theorem integrable_lineWeight : Integrable wg := integrable_inv_one_add_sq

theorem tendsto_wg_cocompact : Tendsto wg (cocompact ℝ) (nhds 0) := by
  refine tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 ?_)
  have : Tendsto (fun u : ℝ => ‖u‖ ^ 2) (cocompact ℝ) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop
  simpa using this

def num (w : ℂ) : ℂ := -hat (fun ν => (deriv η₀ ν : ℝ)) w

theorem kernel_eq_numerator_div (w : ℂ) : MeanValueIntermediateSteps.kc w = num w / w := rfl

theorem num_bound (hk : MeanValueIntermediateSteps.KernelTransformProperties) : ∃ K, 0 ≤ K ∧ ∀ w : ℂ, |w.re| ≤ 1 → ‖num w‖ ≤ K * wg w.im := by
  obtain ⟨K, hK⟩ := hk.2.2.2 2 1
  refine ⟨|K|, abs_nonneg K, fun w hw => ?_⟩
  rw [num, norm_neg]
  refine (hK w hw).trans ?_
  have h1 : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have h2 : (1 + ‖w‖) ^ (-((2:ℕ) : ℝ)) ≤ wg w.im := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, wg]
    apply inv_anti₀ (by positivity)
    nlinarith [sq_abs w.im, abs_nonneg w.im, norm_nonneg w]
  calc K * (1 + ‖w‖) ^ (-((2:ℕ) : ℝ)) ≤ |K| * (1 + ‖w‖) ^ (-((2:ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (abs_nonneg K)

def ins {J : Type} [DecidableEq J] (l : J) (s : Finset J) (hl : l ∉ s) :
    (ℝ × (s → ℝ)) ≃ᵐ (↥(insert l s) → ℝ) where
  toFun q := fun j => if h : j.1 ∈ s then q.2 ⟨j.1, h⟩ else q.1
  invFun f := (f ⟨l, Finset.mem_insert_self _ _⟩, fun j => f ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
  left_inv q := by
    refine Prod.ext (by simp [hl]) (funext fun j => ?_)
    simp [j.2]
  right_inv f := by
    funext j
    rcases Finset.mem_insert.1 j.2 with h | h
    · have : j = ⟨l, Finset.mem_insert_self _ _⟩ := Subtype.ext h
      subst this; simp [hl]
    · simp [h]
  measurable_toFun := by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases h : j.1 ∈ s
    · simp only [Equiv.coe_fn_mk, h, dite_true]; fun_prop
    · simp only [Equiv.coe_fn_mk, h, dite_false]; fun_prop
  measurable_invFun := by
    simp only [Equiv.coe_fn_symm_mk]; fun_prop

theorem measurePreserving_ins {J : Type} [DecidableEq J] (l : J) (s : Finset J) (hl : l ∉ s) :
    MeasurePreserving (ins l s hl) ((volume : Measure ℝ).prod volume) volume := by
  refine ⟨(ins l s hl).measurable, (Measure.pi_eq fun S hS => ?_).symm⟩
  rw [MeasurableEquiv.map_apply]
  have : (ins l s hl) ⁻¹' Set.univ.pi S = S ⟨l, Finset.mem_insert_self _ _⟩ ×ˢ
      Set.univ.pi (fun j : s => S ⟨j.1, Finset.mem_insert_of_mem j.2⟩) := by
    ext q
    constructor
    · intro h
      refine ⟨?_, fun j _ => ?_⟩
      · simpa [ins, hl] using h ⟨l, Finset.mem_insert_self _ _⟩ trivial
      · simpa [ins, j.2] using h ⟨j.1, Finset.mem_insert_of_mem j.2⟩ trivial
    · rintro ⟨h1, h2⟩ j _
      rcases Finset.mem_insert.1 j.2 with h | h
      · have : j = ⟨l, Finset.mem_insert_self _ _⟩ := Subtype.ext h
        subst this; simpa [ins, hl] using h1
      · simpa [ins, h] using h2 ⟨j.1, h⟩ trivial
  rw [this, Measure.prod_prod, volume_pi_pi]
  let e : ↥(insert l s) ≃ Option s := Finset.subtypeInsertEquivOption hl
  rw [← e.symm.prod_comp fun j => volume (S j), Fintype.prod_option]
  rfl

theorem integral_eq_integral_comp_ins {J : Type} [DecidableEq J] (l : J) (s : Finset J) (hl : l ∉ s)
    (f : (↥(insert l s) → ℝ) → ℂ) :
    ∫ θ, f θ = ∫ q : ℝ × (s → ℝ), f (ins l s hl q) ∂((volume : Measure ℝ).prod volume) :=
  ((measurePreserving_ins l s hl).integral_comp' f).symm

end ArtinGaloisProofs.LoneResidue
