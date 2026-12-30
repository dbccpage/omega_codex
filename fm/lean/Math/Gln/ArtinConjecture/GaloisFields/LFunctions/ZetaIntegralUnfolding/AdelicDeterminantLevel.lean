import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaSeries
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralUnfolding
open ArtinGalois.Z

lemma hermitianMatrix_realCoords_of_isHermitian {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (hM : M.IsHermitian) : hm (un M) = M := by
  ext a b
  have h := hM.apply b a
  apply Complex.ext
  · simp only [hm, un, Matrix.of_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, ← h, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  · simp only [hm, un, Matrix.of_apply, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, ← h, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring

lemma isHermitian_hm_coords {N : ℕ} (x : Fin N → Fin N → ℝ) : (hm x).IsHermitian := by
  ext a b
  apply Complex.ext
  · simp only [Matrix.conjTranspose_apply, hm, Matrix.of_apply, Complex.star_def, Complex.conj_re,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    ring
  · simp only [Matrix.conjTranspose_apply, hm, Matrix.of_apply, Complex.star_def, Complex.conj_im,
      Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    ring

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

lemma hermitianMatrix_act_eq_congruence (X : Setup K N) (g : GL (Fin N) K) (x : X.H) (σ : X.Φ) :
    hm (X.act g x σ) = g.val.map σ.1 * hm (x σ) * (g.val.map σ.1)ᴴ :=
  hermitianMatrix_realCoords_of_isHermitian _ (isHermitian_mul_mul_conjTranspose _ (isHermitian_hm_coords _))

lemma det_map (g : GL (Fin N) K) (σ : K →+* ℂ) : (g.val.map σ).det = σ g.val.det := by
  rw [RingHom.map_det]; rfl

lemma abs_norm_eq_prod (d : K) : |((Algebra.norm ℚ d : ℚ) : ℝ)| = ∏ σ : K →+* ℂ, ‖σ d‖ := by
  have h := congr_arg (‖·‖) (Algebra.norm_eq_prod_embeddings ℚ ℂ d)
  simp only [norm_prod] at h
  rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun f => ‖f d‖) (fun φ => ‖φ d‖)
    fun _ => by simp [RingHom.equivRatAlgHom_apply]] at h
  rw [← h, eq_ratCast, Complex.norm_ratCast]

lemma prod_normSq (X : Setup K N) (d : K) :
    ∏ σ : X.Φ, Complex.normSq (σ.1 d) = |((Algebra.norm ℚ d : ℚ) : ℝ)| := by
  rw [abs_norm_eq_prod, ← Finset.prod_mul_prod_compl X.Φ, Finset.prod_coe_sort X.Φ (fun σ => Complex.normSq (σ d))]
  have hc : ∏ σ ∈ X.Φᶜ, ‖σ d‖ = ∏ σ ∈ X.Φ, ‖σ d‖ := by
    refine Finset.prod_nbij' (fun σ => (starRingEnd ℂ).comp σ) (fun σ => (starRingEnd ℂ).comp σ) ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      have h1 : σ ∉ X.Φ := by simpa using hσ
      have h2 := (X.typ ((starRingEnd ℂ).comp σ)).mpr
      have h3 : (starRingEnd ℂ).comp ((starRingEnd ℂ).comp σ) = σ := by
        ext y; simp
      rw [h3] at h2
      simpa using h2 h1
    · intro σ hσ
      have h1 : (starRingEnd ℂ).comp σ ∉ X.Φ := (X.typ σ).mp (by simpa using hσ)
      simpa using h1
    · intro σ _; ext y; simp
    · intro σ _; ext y; simp
    · intro σ _; simp
  rw [hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [Complex.normSq_eq_norm_sq]; ring

def ConeAct : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N) (g : GL (Fin N) K) (x : X.H),
  x ∈ X.cone → X.act g x ∈ X.cone ∧ X.detProduct₂ (X.act g x) = X.detProduct₂ x * |((Algebra.norm ℚ g.val.det : ℚ) : ℝ)|

theorem coneAct : ConeAct := by
  intro K _ _ N X g x hx
  have hdet : ∀ σ : X.Φ, (g.val.map σ.1).det ≠ 0 := by
    intro σ
    rw [det_map]
    exact (map_ne_zero σ.1).mpr (g.isUnit.map Matrix.detMonoidHom).ne_zero
  refine ⟨fun σ => ?_, ?_⟩
  · rw [hermitianMatrix_act_eq_congruence]
    refine (hx σ).mul_mul_conjTranspose_same ?_
    have hU : IsUnit (g.val.map σ.1) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hdet σ))
    intro v w hvw
    have := congr_arg (fun t => t ᵥ* (g.val.map σ.1)⁻¹) hvw
    have hinv : g.val.map σ.1 * (g.val.map σ.1)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
    simpa [Matrix.vecMul_vecMul, hinv] using this
  · unfold Setup.detProduct₂
    rw [← prod_normSq X g.val.det, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [hermitianMatrix_act_eq_congruence, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, det_map, mul_comm (σ.1 g.val.det),
      mul_assoc, Complex.star_def, Complex.mul_conj, Complex.re_mul_ofReal]

lemma det_cpt_iK (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (g : GL (Fin N) K) :
    (cpt w (iK K N g)).val.det = FinitePlace.embedding w g.val.det := by
  have h : (cpt w (iK K N g)).val = g.val.map (FinitePlace.embedding w) := by
    ext i j; rfl
  rw [h, RingHom.map_det]; rfl

theorem adet_mul_abs_norm_det (g : GL (Fin N) K) :
    Setup.adet (iK K N g) * |((Algebra.norm ℚ g.val.det : ℚ) : ℝ)| = 1 := by
  have hd : g.val.det ≠ 0 := (g.isUnit.map Matrix.detMonoidHom).ne_zero
  have h1 : Setup.adet (iK K N g) = |((Algebra.norm ℚ g.val.det : ℚ) : ℝ)|⁻¹ := by
    unfold Setup.adet
    simp only [det_cpt_iK]
    have h := FinitePlace.prod_eq_inv_abs_norm hd
    push_cast at h
    rw [← h]
    conv_rhs => rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    simp only [FinitePlace.equivHeightOneSpectrum_symm_apply]
  have h2 : |((Algebra.norm ℚ g.val.det : ℚ) : ℝ)| ≠ 0 := by
    simpa using (Algebra.norm_ne_zero_iff (R := ℚ)).mpr hd
  rw [h1, inv_mul_cancel₀ h2]

lemma cpt_det (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (a : FiniteAdelicGeneralLinear₂ K N) :
    (cpt w a).val.det = (a.val.det : FiniteAdeles₈ K) w := by
  let f : FiniteAdeles₈ K →+* w.adicCompletion K := RestrictedProduct.evalRingHom _ w
  exact (RingHom.map_det f a.val).symm

lemma norm_le_one_of_mem {w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} {x : w.adicCompletion K}
    (h : x ∈ w.adicCompletionIntegers K) : ‖x‖ ≤ 1 :=
  (Valued.toNormedField.norm_le_one_iff).mpr ((IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ w).mp h)

lemma fin_mulSupport (a : FiniteAdelicGeneralLinear₂ K N) :
    (Function.mulSupport fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => ‖(cpt w a).val.det‖).Finite := by
  have hu : IsUnit (a.val.det) := a.isUnit.map Matrix.detMonoidHom
  obtain ⟨_, hev⟩ := RestrictedProduct.eventually_isUnit_of_isUnit hu
  have : ∀ᶠ w in Filter.cofinite, ‖(cpt w a).val.det‖ = 1 := by
    filter_upwards [hev] with w hw
    obtain ⟨h, hu⟩ := hw
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have h1 := norm_le_one_of_mem h
    have h2 := norm_le_one_of_mem y.2
    have h4 := congr_arg (fun t : w.adicCompletionIntegers K => ‖(t : w.adicCompletion K)‖) hy
    simp only [MulMemClass.coe_mul, norm_mul, OneMemClass.coe_one, norm_one] at h4
    have h5 := mul_le_mul_of_nonneg_left h2 (norm_nonneg ((⟨_, h⟩ : w.adicCompletionIntegers K) : w.adicCompletion K))
    have key : ‖((⟨_, h⟩ : w.adicCompletionIntegers K) : w.adicCompletion K)‖ = 1 := by
      apply le_antisymm h1
      nlinarith
    rw [cpt_det]
    exact key
  exact Filter.eventually_cofinite.mp this

theorem adelicDet_map_mul (a b : FiniteAdelicGeneralLinear₂ K N) : Setup.adet (a * b) = Setup.adet a * Setup.adet b := by
  unfold Setup.adet
  simp only [map_mul, Units.val_mul, Matrix.det_mul, norm_mul]
  exact finprod_mul_distrib (fin_mulSupport a) (fin_mulSupport b)

lemma norm_det_cpt_mul (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (a b : FiniteAdelicGeneralLinear₂ K N) :
    ‖(cpt w (a * b)).val.det‖ = ‖(cpt w a).val.det‖ * ‖(cpt w b).val.det‖ := by
  simp only [map_mul, Units.val_mul, Matrix.det_mul, norm_mul]

lemma norm_det_cpt_pow (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (a : FiniteAdelicGeneralLinear₂ K N) (n : ℕ) :
    ‖(cpt w (a ^ n)).val.det‖ = ‖(cpt w a).val.det‖ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, norm_det_cpt_mul, ih, pow_succ]

lemma continuous_norm_det_cpt (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Continuous fun a : FiniteAdelicGeneralLinear₂ K N => ‖(cpt w a).val.det‖ := by
  let f : FiniteAdeles₈ K →+* w.adicCompletion K := RestrictedProduct.evalRingHom _ w
  have hf : Continuous f := RestrictedProduct.continuous_eval w
  have h : (fun a : FiniteAdelicGeneralLinear₂ K N => ‖(cpt w a).val.det‖) = fun a => ‖(a.val.map f).det‖ := rfl
  rw [h]
  exact continuous_norm.comp ((Units.continuous_val.matrix_map hf).matrix_det)

lemma norm_det_cpt_le_one (X : Setup K N) (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (u : FiniteAdelicGeneralLinear₂ K N) (hu : u ∈ X.U) :
    ‖(cpt w u).val.det‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := X.cptU.exists_bound_of_continuousOn (continuous_norm_det_cpt w).continuousOn
  by_contra h
  rw [not_le] at h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h
  have := hC (u ^ n) (X.U.pow_mem hu n)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_det_cpt_pow] at this
  linarith

theorem adet_eq_one_of_mem_level (X : Setup K N) (u : FiniteAdelicGeneralLinear₂ K N) (hu : u ∈ X.U) : Setup.adet u = 1 := by
  unfold Setup.adet
  refine finprod_eq_one_of_forall_eq_one fun w => ?_
  have h1 := norm_det_cpt_le_one X w u hu
  have h2 := norm_det_cpt_le_one X w u⁻¹ (X.U.inv_mem hu)
  have h3 : ‖(cpt w u).val.det‖ * ‖(cpt w u⁻¹).val.det‖ = 1 := by
    rw [← norm_det_cpt_mul, mul_inv_cancel, map_one, Units.val_one, Matrix.det_one, norm_one]
  have h4 := mul_le_mul_of_nonneg_left h2 (norm_nonneg ((cpt w u).val.det))
  apply le_antisymm h1
  nlinarith [norm_nonneg ((cpt w u⁻¹).val.det)]
end ArtinGaloisProofs.ThetaIntegralUnfolding
