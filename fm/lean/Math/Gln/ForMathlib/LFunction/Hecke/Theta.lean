import Gln.ForMathlib.LFunction.Hecke.ArakelovClassGroup
later_mathlib

open Complex Matrix MeasureTheory Module NumberField.Divisor Submodule
open scoped Classical

namespace NumberField.ArakelovClassGroup

variable {K : Type*} [Field K] [NumberField K] (c : Divisor K → ℂ) (a : Divisor K)
  (u : InfinitePlace K → ℝ) (D : ArakelovClassGroup K)

noncomputable def effectivity (D : ArakelovDivisor K) : ℂ :=
  if 0 ≤ D.1 then c D.1 * radialGaussian D.2 else 0

noncomputable def theta : ArakelovClassGroup K → ℂ :=
  (ArakelovDivisor.principal K).periodize (effectivity c)

theorem effectivity_principal_add (x : Additive Kˣ) :
    effectivity c (ArakelovDivisor.principal K x + (a, u)) =
      if ↑x.toMul ∈ sections a then c (principal K x + a) * radialGaussian (logAbs x + u) else 0 :=
  if_congr coe_mem_sections.symm rfl rfl

open scoped ComplexOrder in
@[simp] theorem coe_norm_theta_one : ‖theta 1 D‖ = theta 1 D := by
  have nonneg (E : ArakelovDivisor K) : 0 ≤ effectivity 1 E :=
    ite_nonneg (by simp [radialGaussian, Real.exp_nonneg, -ofReal_exp]) le_rfl
  obtain ⟨D⟩ := D
  exact norm_of_nonneg' (tsum_nonneg fun _ => nonneg _)

theorem norm_theta_one_mk : ‖theta 1 (mk a u)‖ =
    ∑' x : Additive Kˣ, if ↑x.toMul ∈ sections a then radialGaussian (logAbs x + u) else 0 := by
  rw [← ofReal_inj, coe_norm_theta_one, ofReal_tsum]
  exact tsum_congr (by simp [effectivity_principal_add, apply_ite ofReal])

open FractionalIdeal nonZeroDivisors

theorem exists_basis_discr_eq_absNorm_sq_mul_discr (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ b : Basis (K →+* ℂ) ℚ K,
      (I.val : Submodule (𝓞 K) K).restrictScalars ℤ = span ℤ (Set.range b) ∧
      Algebra.discr ℚ b = I.val.absNorm ^ 2 * discr K := by
  let e : Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Free.ChooseBasisIndex ℤ I.val :=
    Fintype.equivOfCardEq (by simp only [← finrank_eq_card_chooseBasisIndex, fractionalIdeal_rank])
  let b := (basisOfFractionalIdeal K I).reindex e.symm
  refine ⟨b.reindex (equivReindex K).symm,
    Submodule.ext fun _ => by simpa [b] using (mem_span_basisOfFractionalIdeal K).symm, ?_⟩
  calc _ = (integralBasis K).det b ^ 2 * discr K := by
        rw [Basis.coe_reindex, Algebra.discr_reindex, coe_discr, Basis.det_apply,
          ← Algebra.discr_of_matrix_vecMul, Basis.toMatrix_map_vecMul]
    _ = _ := by rw [← sq_abs, det_basisOfFractionalIdeal_eq_absNorm]

theorem exists_basis : ∃ b : Basis (K →+* ℂ) ℚ K,
    (∀ x, x ∈ sections a ↔ x ∈ span ℤ (Set.range b)) ∧
    (∀ x, x ∈ sections (ofIdeal (differentIdeal ℤ (𝓞 K)) - a) ↔
      x ∈ span ℤ (Set.range b.traceDual)) ∧
    |(coordMatrix 1 u b).det| = Real.exp (mk a u).logCovolume := by
  obtain ⟨I, hI, count_eq⟩ := exists_count_eq K (-a).hasFiniteSupport
  obtain ⟨b, span_eq, discr_eq⟩ := exists_basis_discr_eq_absNorm_sq_mul_discr (.mk0 I hI)
  have count_dual (v) : (I.dual ℤ ℚ).count K v = -(ofIdeal (differentIdeal ℤ (𝓞 K)) - a) v := by
    simp [dual_eq_mul_inv ℤ ℚ I, count_mul, count_inv, hI, count_eq, ofIdeal_apply,
      coeIdeal_differentIdeal ℤ ℚ K, add_comm]
  have norm_eq : I.absNorm = Real.exp (-degree a) := by
    rw [← map_neg, degree_eq_log hI count_eq,
      Real.exp_log (mod_cast (absNorm_nonneg _).lt_of_ne' (by simpa))]
  refine ⟨b, fun x => ?_, fun x => ?_, ?_⟩
  · rw [← mem_iff_mem_sections hI count_eq, ← span_eq]
    rfl
  · rw [← mem_iff_mem_sections (dual_ne_zero ℤ ℚ hI) count_dual,
      ← traceDual_span_of_basis ℤ _ b span_eq, Units.val_mk0, ← coeToSubmodule_dual ℤ ℚ hI]
    rfl
  ·
    rw [← sq_eq_sq₀ (abs_nonneg _) (Real.exp_nonneg _), sq_abs, det_coordMatrix_sq, discr_eq]
    simp [norm_eq, logCovolume, logNorm_mk, Real.exp_add, Real.exp_log, discr_ne_zero, abs_mul,
      mul_pow, mul_left_comm, mul_assoc]

theorem poisson_summation_gaussian_coset_le (z : K) : ∃ T : ℝ,
    HasSum (fun x : Additive Kˣ =>
      if x.toMul - z ∈ sections a then radialGaussian (logAbs x + u) else 0) T ∧
    |Real.exp (mk a u).logCovolume * (T + if z ∈ sections a then 1 else 0) - 1| ≤
      ‖theta 1 (canonical K - mk a u)‖ := by
  obtain ⟨b, mem_iff, mem_dual_iff, det_eq⟩ := exists_basis a u
  let M := coordMatrix 1 u b
  let M' := coordMatrix (-1) (-u) b.traceDual
  have dual : M * M'ᵀ = 1 := (coordMatrix_mul_transpose ..).trans <| Matrix.ext fun i j => by
    simp [Basis.trace_mul_traceDual, Matrix.one_apply, apply_ite Rat.cast]
  obtain ⟨S, R, hS, hR, poisson⟩ := Real.exists_hasSum_standardGaussian dual (b.repr z ·)
  have theta_eq : ‖theta 1 (canonical K - mk a u)‖ = R - 1 := by
    rw [canonical, ← QuotientAddGroup.mk_sub, Prod.mk_sub_mk, zero_sub, norm_theta_one_mk]
    simpa [mem_dual_iff] using (hasSum_radialGaussian_coset (ε := -1) (-u) (by simp) b.traceDual 0
      (by simpa using hR)).tsum_eq
  simp only [mem_iff]
  exact ⟨_, hasSum_radialGaussian_coset u (by simp) b z hS,
    by rwa [sub_add_cancel, theta_eq, ← det_eq]⟩

theorem norm_theta_canonical_sub :
    ‖theta 1 (canonical K - D)‖ + 1 = Real.exp D.logCovolume * (‖theta 1 D‖ + 1) := by
  have le (D : ArakelovClassGroup K) :
      Real.exp D.logCovolume * (‖theta 1 D‖ + 1) ≤ ‖theta 1 (canonical K - D)‖ + 1 := by
    obtain ⟨⟨a, u⟩, rfl⟩ := QuotientAddGroup.mk_surjective D
    obtain ⟨T, lattice, close⟩ := poisson_summation_gaussian_coset_le a u 0
    have sum_eq : ‖theta 1 (mk a u)‖ = T := by simpa [norm_theta_one_mk] using lattice.tsum_eq
    simpa [sum_eq] using le_of_abs_le close
  refine le_antisymm ?_ (le D)
  simpa [Real.exp_neg, inv_mul_le_iff₀, Real.exp_pos] using le (canonical K - D)

variable {c} in
theorem integral_effectivity_mul_exp {s L : ℂ} (hs : 0 < s.re)
    (series : HasSum (fun a => if 0 ≤ a then c a * exp (-(s * degree a)) else 0) L) :
    let g (D : ArakelovDivisor K) := effectivity c D * exp (s * logCovolume (K := K) D)
    Integrable g (ArakelovDivisor.haar K) ∧
      ∫ D, g D ∂ArakelovDivisor.haar K = dedekindGammaFactor K s * L := by
  intro g
  set b := fun a => if 0 ≤ a then c a * exp (-(s * degree a)) else 0
  let W (u : InfinitePlace K → ℝ) :=
    radialGaussian u * exp (s * (logVolume u + Real.log √|(discr K : ℝ)|))
  have product : g = fun D => b D.1 * W D.2 := funext fun ⟨a, u⟩ => by
    simp [g, b, W, effectivity, logCovolume, logNorm_mk, mul_add, exp_add, mul_assoc, mul_left_comm]
  have counting : Integrable b .count := integrable_count_iff.2 series.summable.norm
  have mellin : ∫ u, W u = _ := integral_radialGaussian_mul_exp K hs
  have gamma : Integrable W :=
    .of_integral_ne_zero (by simp [mellin, dedekindGammaFactor_ne_zero_of_re_pos K hs])
  rw [product, integral_prod_mul b W, integral_countable counting, integral_smul_nnreal_measure,
    mellin]
  exact ⟨counting.mul_prod gamma.smul_measure_nnreal,
    by simp [series.tsum_eq, NNReal.smul_def, mul_comm L]⟩

variable (K) in
theorem hecke_integral_formula : ∃ ν : Measure (ArakelovClassGroup K),
    ν.IsAddLeftInvariant ∧ ν.IsNegInvariant ∧ ∀ {c : Divisor K → ℂ} {s L : ℂ}, 0 < s.re →
      HasSum (fun a => if 0 ≤ a then c a * exp (-(s * degree a)) else 0) L →
        Integrable (fun D => theta c D * exp (s * D.logCovolume)) ν ∧
          ∫ D, theta c D * exp (s * D.logCovolume) ∂ν = dedekindGammaFactor K s * L := by
  have : Countable K := .of_moduleFinite (R := ℚ)
  have : Countable (Additive Kˣ) := Units.val_injective.countable
  have measurable (c) : Measurable (effectivity (K := K) c) := by
    refine measurable_from_prod_countable_right fun _ => ?_
    simp only [effectivity, radialGaussian]
    split_ifs <;> fun_prop
  let p := ArakelovDivisor.principal K
  have summable (a u) : Summable fun x => effectivity 1 (p x + (a, u)) := by
    obtain ⟨_, lattice, -⟩ := poisson_summation_gaussian_coset_le a u 0
    simpa [p, effectivity_principal_add, apply_ite ofReal] using summable_ofReal.2 lattice.summable
  have positive (a u) : ∃ x, effectivity 1 (p x + (a, u)) ≠ 0 := by
    obtain ⟨x, effective, -⟩ := exists_principal_add_mem_Icc a
    exact ⟨x, by simp [p, effectivity_principal_add, coe_mem_sections, effective, radialGaussian]⟩
  obtain ⟨ν, add, neg, unfolding⟩ :=
    p.exists_invariant_measure_integral_periodize (ArakelovDivisor.haar K)
      (measurable 1) (fun D => summable D.1 D.2) fun D => positive D.1 D.2
  refine ⟨ν, add, neg, fun {c s L} hs series => ?_⟩
  obtain ⟨integrable, eq⟩ := integral_effectivity_mul_exp hs series
  have unfolded := unfolding _ ((measurable c).fun_mul (by fun_prop)) integrable
  rwa [eq, p.periodize_mul _ (exp <| s * logCovolume ·)] at unfolded

end NumberField.ArakelovClassGroup
