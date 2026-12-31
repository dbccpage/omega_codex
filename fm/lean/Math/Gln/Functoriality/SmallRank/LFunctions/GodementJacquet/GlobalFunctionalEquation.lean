import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.MellinTransforms
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetGlobal
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev AdelicMatrixSpace (K : Type) [Field K] [NumberField K] (n : ℕ) := AdelicRowVector K (Fin n × Fin n)
def mat (g : G K n) : AdelicMatrixSpace K n := fun p => adelicMatrixHom₂ g p.1 p.2
def kr (g : G K n) : GA K (Fin n × Fin n) := LocalHarmonicAnalysis.FlathNumberField.tG ⟨(1 : Matrix (Fin n) (Fin n) (AdeleRingProduct K)) ⊗ₖ adelicMatrixHom₂ g, (1 : Matrix (Fin n) (Fin n) (AdeleRingProduct K)) ⊗ₖ adelicMatrixHom₂ g⁻¹,
  by rw [← mul_kronecker_mul, ← map_mul]; simp, by rw [← mul_kronecker_mul, ← map_mul]; simp⟩
theorem vG_kr_eq_one_kronecker (g : G K n) : adelicMatrixHom₂ (kr g) = (1 : Matrix (Fin n) (Fin n) (AdeleRingProduct K)) ⊗ₖ adelicMatrixHom₂ g := rfl
theorem vG_kr_inv_eq_one_kronecker (g : G K n) : adelicMatrixHom₂ (kr g)⁻¹ = (1 : Matrix (Fin n) (Fin n) (AdeleRingProduct K)) ⊗ₖ adelicMatrixHom₂ g⁻¹ := rfl
theorem iT_kr_comm (g : G K n) : iT (kr g) = kr (iT g) := vG_injective (by
  rw [vG_iT_eq_transpose, vG_kr_inv_eq_one_kronecker, vG_kr_eq_one_kronecker, vG_iT_eq_transpose, ← kroneckerMap_transpose, transpose_one])
theorem absDet_kronecker (g : G K n) : ad (kr g) = ad g ^ n := by
  rw [ad, ad, ← idelicNorm_pow]; congr 1
  refine LocalHarmonicAnalysis.FlathNumberField.injective_vI ?_
  rw [map_pow, ← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, ← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA]
  show (adelicMatrixHom₂ (kr g)).det = (adelicMatrixHom₂ g).det ^ n
  rw [vG_kr_eq_one_kronecker, det_kronecker]; simp
theorem act_kronecker₃ (x : AdelicMatrixSpace K n) (g : G K n) (a b) : act x (kr g) (a, b) = (of (fun a b => x (a, b)) * adelicMatrixHom₂ g) a b := by
  simp [act, vG_kr_eq_one_kronecker, vecMul, dotProduct, Fintype.sum_prod_type, one_apply, mul_apply]
def Sing (Φ : AdelicMatrixSpace K n → ℂ) : Prop := ∀ x, (of fun a b => x (a, b)).det = 0 → Φ x = 0
theorem sum_rat {Φ : AdelicMatrixSpace K n → ℂ} (h : Sing Φ) (g : G K n) :
    ∑' ξ, Φ (act (rv ξ) (kr g)) = ∑' γ : ΓR K n n, Φ (mat (γ.1 * g)) := by
  choose r hr using fun γ : ΓR K n n => L2.mem_ΓR_top.1 γ.2
  have e (γ) : act (rv fun p => (r γ).val p.1 p.2) (kr g) = mat (γ.1 * g) := funext fun p => by
    rw [← hr, act_kronecker₃, mat, map_mul, adelicMatrix_rationalGL]; rfl
  simp only [← e]
  refine (Function.Injective.tsum_eq (g := fun γ : ΓR K n n => fun p : Fin n × Fin n => (r γ).val p.1 p.2)
    (f := fun ξ => Φ (act (rv ξ) (kr g))) (fun a b e => Subtype.ext ?_) fun ξ hξ => ?_).symm
  · rw [← hr, ← hr]; exact congrArg _ (Units.ext (Matrix.ext fun i j => congrFun e (i, j)))
  · have d : (of fun a b => ξ (a, b)).det ≠ 0 := fun z => hξ (h _ (by
      rw [show (of fun a b => act (rv ξ) (kr g) (a, b)) = (φK K).mapMatrix (of fun a b => ξ (a, b)) * adelicMatrixHom₂ g from
        Matrix.ext fun a b => act_kronecker₃ _ _ _ _, det_mul, ← RingHom.map_det, z, map_zero, zero_mul]))
    let γ : ΓR K n n := ⟨_, L2.mem_ΓR_top.2 ⟨GeneralLinearGroup.mkOfDetNeZero _ d, rfl⟩⟩
    have : r γ = GeneralLinearGroup.mkOfDetNeZero _ d := Units.ext (Matrix.ext fun a b => (φK K).injective
      (congrArg (fun g => adelicMatrixHom₂ g a b) (hr γ)))
    exact ⟨γ, funext fun p => by simp only [this]; rfl⟩
variable {μ : Measure (G K n)} [μ.IsHaarMeasure]
theorem unfold {D} (hD : IsRationalFundamentalDomain n μ D) {F : G K n → ℂ} (h : Integrable F μ) :
    ∫ g, F g ∂μ = ∫ g in D, ∑' γ : ΓR K n n, F (γ.1 * g) ∂μ := by
  have a := hD.lintegral_eq_tsum'' fun g => ‖F g‖ₑ
  have b := hD.integral_eq_tsum'' F h
  simp only [Subgroup.smul_def, smul_eq_mul] at a b
  rw [b, integral_tsum (f := fun (γ : ΓR K n n) g => F (γ.1 * g)) (fun γ => (h.comp_mul_left γ.1).1.restrict)
    (a.symm.trans_lt h.2).ne]
theorem flip {Φ : AdelicMatrixSpace K n → ℂ} (h : RapidDecayWithFourier Φ) (s1 : Sing Φ) (s2 : Sing (FT Φ)) {φ : G K n → ℂ} (hφ : ∀ γ g, φ (rationalToAdelicGL₄ K _ γ * g) = φ g)
    (A : ℝ → ℂ) (i1 : Integrable (fun g => Φ (mat g) * φ g * A (ad g)) μ)
    (i2 : Integrable (fun g => FT Φ (mat g) * φ (iT g) * (A (ad g)⁻¹ * ad g ^ n)) μ) :
    ∫ g, Φ (mat g) * φ g * A (ad g) ∂μ = ∫ g, FT Φ (mat g) * φ (iT g) * (A (ad g)⁻¹ * ad g ^ n) ∂μ := by
  obtain ⟨D, hD⟩ := L2.exists_FD n μ
  have a1 (γ : ΓR K n n) (g) : φ (γ.1 * g) = φ g ∧ φ (iT (γ.1 * g)) = φ (iT g) ∧ ad (γ.1 * g) = ad g := by
    obtain ⟨r, e⟩ := L2.mem_ΓR_top.1 γ.2
    rw [← e, adelicInvTranspose_mul, iT_ratG, hφ, hφ, ad_mul, ad_rat, one_mul]; exact ⟨rfl, rfl, rfl⟩
  rw [unfold hD i1, unfold hD i2, ← L2.integral_fundamentalDomain_inverseTranspose μ hD (fun g => ∑' γ : ΓR K n n, FT Φ (mat (γ.1 * g)) * φ (iT (γ.1 * g)) *
    (A (ad (γ.1 * g))⁻¹ * ad (γ.1 * g) ^ n)) fun r g => by
      simp only [← mul_assoc]
      exact (Equiv.mulRight (⟨_, L2.mem_ΓR_top.2 ⟨r, rfl⟩⟩ : ΓR K n n)).tsum_eq fun γ : ΓR K n n => FT Φ (mat (γ.1 * g)) *
        φ (iT (γ.1 * g)) * A (ad (γ.1 * g))⁻¹ * ad (γ.1 * g) ^ n]
  congr 1; ext g
  simp only [a1, tsum_mul_right, ← sum_rat s1, ← sum_rat s2, h.poisson, iT_kr_comm, absDet_kronecker, adelicInvTranspose_adelicInvTranspose, absDet_adelicInvTranspose, inv_inv]
  push_cast; ring
theorem mat_cont : Continuous (mat : G K n → _) := continuous_pi fun p => LocalHarmonicAnalysis.FlathNumberField.continuous_vG.matrix_elem p.1 p.2
theorem half {f : G K n → ℂ} (hf : Continuous f) {σ₀ : ℝ} (i : ∀ σ, σ₀ ≤ σ → Integrable (fun g => f g * (ad g ^ σ : ℝ)) μ)
    {S : Set ℝ} (hS : MeasurableSet S) (h1 : ∀ r ∈ S, 1 ≤ r) :
    (∀ s : ℂ, Integrable (fun g => f g * S.indicator (fun r : ℝ => (r : ℂ) ^ s) (ad g)) μ) ∧
    Differentiable ℂ fun s : ℂ => ∫ g, f g * S.indicator (fun r : ℝ => (r : ℂ) ^ s) (ad g) ∂μ := by
  have m (s : ℂ) : AEStronglyMeasurable (fun g => f g * S.indicator (fun r : ℝ => (r : ℂ) ^ s) (ad g)) μ :=
    (hf.measurable.mul ((Measurable.indicator (by fun_prop) hS).comp ad_cont.measurable)).aestronglyMeasurable
  have b (s : ℂ) (σ) (hs : s.re ≤ σ) (g) : ‖f g * S.indicator (fun r : ℝ => (r : ℂ) ^ s) (ad g)‖ ≤ ‖f g * (ad g ^ σ : ℝ)‖ := by
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases e : ad g ∈ S
    · rw [indicator_of_mem e, Complex.norm_cpow_eq_rpow_re_of_pos (ad_pos g), Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos (ad_pos g) _).le]
      exact Real.rpow_le_rpow_of_exponent_le (h1 _ e) hs
    · simp [e]
  refine ⟨fun s => (i _ (le_max_left σ₀ s.re)).norm.mono' (m s) (.of_forall (b s _ (le_max_right _ _))),
    differentiableOn_univ.1 (holo_int isOpen_univ (fun g => ?_) (fun s _ => m s) fun s _ => ⟨_, (i _ (le_max_left σ₀ (s.re + 1))).norm,
      {z | z.re < s.re + 1}, (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by simp),
      .of_forall fun g z hz => b z _ (le_max_of_le_right (le_of_lt hz)) g⟩)⟩
  by_cases e : ad g ∈ S
  · simp only [indicator_of_mem e]
    exact ((differentiable_id.const_cpow (.inl (Complex.ofReal_ne_zero.2 (ad_pos g).ne'))).const_mul _).differentiableOn
  · simp [e]
theorem full {f : G K n → ℂ} (hf : Continuous f) {s : ℂ} (i : Integrable (fun g => f g * (ad g ^ s.re : ℝ)) μ) :
    Integrable (fun g => f g * (ad g : ℂ) ^ s) μ := i.norm.mono' (hf.measurable.mul (by
      have := (ad_cont (K := K) (ι := Fin n)).measurable; fun_prop)).aestronglyMeasurable (.of_forall fun g => by
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (ad_pos g), Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos (ad_pos g) _).le])
theorem global_functional_equation {Φ : AdelicMatrixSpace K n → ℂ} (h : RapidDecayWithFourier Φ) (s1 : Sing Φ) (s2 : Sing (FT Φ)) {φ : G K n → ℂ} (hφ : Au φ) {σ₀ : ℝ}
    (i1 : ∀ σ, σ₀ ≤ σ → Integrable (fun g => Φ (mat g) * φ g * (ad g ^ σ : ℝ)) μ)
    (i2 : ∀ σ, σ₀ ≤ σ → Integrable (fun g => FT Φ (mat g) * φ (iT g) * (ad g ^ σ : ℝ)) μ) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, σ₀ ≤ s.re → ∫ g, Φ (mat g) * φ g * (ad g : ℂ) ^ s ∂μ = E s) ∧
      ∀ s : ℂ, σ₀ ≤ s.re → ∫ g, FT Φ (mat g) * φ (iT g) * (ad g : ℂ) ^ s ∂μ = E (n - s) := by
  have c1 : Continuous fun g => Φ (mat g) * φ g := (h.1.1.comp mat_cont).mul hφ.cont
  have c2 : Continuous fun g => FT Φ (mat g) * φ (iT g) := (h.2.1.comp mat_cont).mul (hφ.cont.comp continuous_adelicInvTranspose)
  obtain ⟨a1, d1⟩ := half c1 i1 measurableSet_Ici fun r (h : 1 ≤ r) => h
  obtain ⟨a2, d2⟩ := half c2 i2 measurableSet_Ioi fun r (h : 1 < r) => h.le
  have pw (s : ℂ) {r : ℝ} (hr : 0 < r) : ((r⁻¹ : ℝ) : ℂ) ^ s * r ^ n = (r : ℂ) ^ (n - s) := by
    rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by simp [Complex.arg_ofReal_of_nonneg hr.le, Real.pi_ne_zero.symm]),
      Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.2 hr.ne'), Complex.cpow_natCast, div_eq_inv_mul]
  have e1 (s : ℂ) (g : G K n) : (Iio 1).indicator (fun r : ℝ => (r : ℂ) ^ s) (ad g)⁻¹ * ad g ^ n =
      (Ioi 1).indicator (fun r : ℝ => (r : ℂ) ^ (n - s)) (ad g) := by
    simp only [indicator_apply, mem_Iio, mem_Ioi, inv_lt_one₀ (ad_pos g), ite_mul, zero_mul, pw s (ad_pos g)]
  have e2 (s : ℂ) (g : G K n) : (Ici 1).indicator (fun r : ℝ => (r : ℂ) ^ (n - s)) (ad g)⁻¹ * ad g ^ n =
      (Iic 1).indicator (fun r : ℝ => (r : ℂ) ^ s) (ad g) := by
    simp only [indicator_apply, mem_Iic, mem_Ici, one_le_inv₀ (ad_pos g), ite_mul, zero_mul, pw _ (ad_pos g), sub_sub_cancel]
  refine ⟨fun s => ∫ g, Φ (mat g) * φ g * (Ici 1).indicator (fun r : ℝ => (r : ℂ) ^ s) (ad g) ∂μ +
    ∫ g, FT Φ (mat g) * φ (iT g) * (Ioi 1).indicator (fun r : ℝ => (r : ℂ) ^ (n - s)) (ad g) ∂μ,
    d1.add (d2.comp (f := fun s : ℂ => n - s) (by fun_prop)), fun s hs => ?_, fun s hs => ?_⟩
  · have e (g : G K n) : Φ (mat g) * φ g * (Iio 1).indicator (fun r : ℝ => (r : ℂ) ^ s) (ad g) = Φ (mat g) * φ g * (ad g : ℂ) ^ s -
        Φ (mat g) * φ g * (Ici 1).indicator (fun r : ℝ => (r : ℂ) ^ s) (ad g) := by
      by_cases h : ad g < 1 <;> simp [indicator_apply, h, not_le.2, not_lt.1]
    have := flip (μ := μ) h s1 s2 hφ.inv ((Iio 1).indicator fun r : ℝ => (r : ℂ) ^ s)
      (by simp only [e]; exact (full c1 (i1 _ hs)).sub (a1 s)) (by simp only [e1]; exact a2 _)
    simp only [e1] at this
    simp only [← this, e]
    rw [integral_sub (full c1 (i1 _ hs)) (a1 s)]; ring
  · have e (g : G K n) : FT Φ (mat g) * φ (iT g) * (Iic 1).indicator (fun r : ℝ => (r : ℂ) ^ s) (ad g) =
        FT Φ (mat g) * φ (iT g) * (ad g : ℂ) ^ s - FT Φ (mat g) * φ (iT g) * (Ioi 1).indicator (fun r : ℝ => (r : ℂ) ^ s) (ad g) := by
      by_cases h : 1 < ad g <;> simp [indicator_apply, h, not_le.2, not_lt.1]
    have := flip (μ := μ) h s1 s2 hφ.inv ((Ici 1).indicator fun r : ℝ => (r : ℂ) ^ (n - s)) (a1 _)
      (by simp only [e2, e]; exact (full c2 (i2 _ hs)).sub (a2 s))
    simp only [e2] at this
    simp only [this, e, sub_sub_cancel]
    rw [integral_sub (full c2 (i2 _ hs)) (a2 s)]; ring
end RankinSelbergTheory.GodementJacquetGlobal
