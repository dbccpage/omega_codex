import Gln.ForMathlib.Compatibility02.Zeta
import Gln.ForMathlib.Analysis.Fourier.Poisson
import Gln.ForMathlib.NumberField.Place.Average
later_mathlib

open Complex MeasureTheory Module NumberField.InfinitePlace
open scoped ComplexConjugate Real

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] (ε : ℝ) (u : InfinitePlace K → ℝ) (x y : K)

noncomputable def logVolume : (InfinitePlace K → ℝ) →ₗ[ℝ] ℝ :=
  ∑ w : InfinitePlace K, (w.mult : ℝ) • LinearMap.proj w

theorem logVolume_apply : logVolume u = ∑ w, w.mult * u w := by
  simp [logVolume]

noncomputable def logAbs : Additive Kˣ →+ InfinitePlace K → ℝ :=
  .mk' (fun x w => Real.log (w x.toMul)) fun _ _ => funext fun _ => by simp [Real.log_mul]

noncomputable def radialGaussian : ℝ := Real.exp (-π * ∑ w, w.mult * Real.exp (u w) ^ 2)

noncomputable def realCoord : K →+ (K →+* ℂ) → ℝ :=
  .mk' (fun x φ => Real.exp (u (.mk φ)) * ((φ x).re + ε * (φ x).im)) fun _ _ => by
    ext
    simp
    ring

theorem sum_realCoord_mul (ε' : ℝ) (u' : InfinitePlace K → ℝ) :
    ∑ φ, realCoord ε u x φ * realCoord ε' u' y φ = ∑ φ, Real.exp (u (.mk φ) + u' (.mk φ)) *
      ((φ x).re * (φ y).re + ε * ε' * ((φ x).im * (φ y).im)) := by
  let mixed (φ : K →+* ℂ) :=
    Real.exp (u (.mk φ) + u' (.mk φ)) * (ε * (φ x).im * (φ y).re + ε' * (φ x).re * (φ y).im)
  have odd (φ) : mixed (star φ) = -mixed φ := by
    simp [mixed, RingHom.star_apply]
    ring
  have cancel : ∑ φ, mixed φ = 0 := by
    simpa [odd, neg_eq_self] using star_involutive.bijective.sum_comp mixed
  rw [← sub_eq_zero, ← cancel, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun φ _ => ?_
  simp [realCoord, mixed, Real.exp_add]
  ring

variable {ε} in
theorem standardGaussian_realCoord (hε : ε * ε = 1) (x : Additive Kˣ) :
    Real.standardGaussian (realCoord ε u x.toMul) = radialGaussian (logAbs x + u) := by
  have size (w) : Real.exp ((logAbs x + u) w) = Real.exp (u w) * w x.toMul := by
    simp [logAbs, Real.exp_add, Real.exp_log (pos_iff.2 x.toMul.ne_zero), mul_comm]
  have squares := calc ∑ φ, realCoord ε u x.toMul φ ^ 2
    _ = ∑ φ : K →+* ℂ, Real.exp (u (.mk φ)) ^ 2 * normSq (φ x.toMul) := by
        simp [sq, sum_realCoord_mul, hε, Real.exp_add, normSq_apply]
    _ = ∑ w, w.mult * (Real.exp (u w) * w x.toMul) ^ 2 := by
        simp [← sum_comp_mk_eq_sum_mult_mul, mul_pow, normSq_eq_norm_sq]
  simp only [Real.standardGaussian, radialGaussian, size, squares]

section Matrix

open Matrix

variable (b b' : (K →+* ℂ) → K)

noncomputable def coordMatrix : Matrix (K →+* ℂ) (K →+* ℂ) ℝ := .of fun i => realCoord ε u (b i)

theorem coordMatrix_mul_transpose : coordMatrix 1 u b * (coordMatrix (-1) (-u) b')ᵀ =
    .of fun i j => (Algebra.trace ℚ K (b i * b' j) : ℝ) := by
  ext i j
  have trace : (Algebra.trace ℚ K (b i * b' j) : ℂ) = ∑ φ : K →+* ℂ, φ (b i * b' j) :=
    (trace_eq_sum_embeddings ℂ).trans ((RingHom.equivRatAlgHom K ℂ).sum_comp (· (b i * b' j))).symm
  exact (sum_realCoord_mul 1 _ _ _ (-1) _).trans
    (by simpa [sub_eq_add_neg] using congr(re $trace.symm))

theorem det_coordMatrix_sq [DecidableEq (K →+* ℂ)] :
    (coordMatrix 1 u b).det ^ 2 = Real.exp (logVolume u) ^ 2 * |(Algebra.discr ℚ b : ℝ)| := by
  let M := coordMatrix 1 0 b
  have dilation : coordMatrix 1 u b = M * diagonal fun φ => Real.exp (u (.mk φ)) := by
    ext i φ
    simp [M, coordMatrix, realCoord, mul_comm]
  have gram : M * (M.submatrix id star_involutive.toPerm)ᵀ = (Algebra.traceMatrix ℚ b).map (↑) := by
    convert! coordMatrix_mul_transpose 0 b b
    ext i φ
    simp [M, coordMatrix, realCoord, RingHom.star_apply]
  have square : |(Algebra.discr ℚ b : ℝ)| = M.det ^ 2 := by
    rw [Algebra.discr_def, Rat.cast_det, ← gram, det_mul, det_transpose, det_permute', abs_mul,
      abs_mul, abs_unit_intCast, one_mul, abs_mul_abs_self, sq]
  rw [square, dilation, det_mul, det_diagonal, ← Real.exp_sum, sum_comp_mk_eq_sum_mult_mul,
    logVolume_apply, mul_pow, mul_comm]

open Classical Submodule in
variable {ε} in
theorem hasSum_radialGaussian_coset (hε : ε * ε = 1) (b : Basis (K →+* ℂ) ℚ K) (z : K) {S : ℝ}
    (series : HasSum (fun n : (K →+* ℂ) → ℤ =>
      Real.standardGaussian ((fun i => b.repr z i + n i) ᵥ* coordMatrix ε u b)) S) :
    HasSum (fun x : Additive Kˣ =>
      if x.toMul - z ∈ span ℤ (Set.range b) then radialGaussian (logAbs x + u) else 0)
      (S - if z ∈ span ℤ (Set.range b) then 1 else 0) := by
  set L := span ℤ (Set.range b)
  let F (x) := Real.standardGaussian (realCoord ε u x)
  have coordinates (n : (K →+* ℂ) → ℤ) : realCoord ε u (z + ∑ i, n i • b i) =
      (fun i => b.repr z i + n i : _ → ℝ) ᵥ* coordMatrix ε u b := by
    nth_rw 1 [← b.sum_repr z]
    simp only [vecMul_eq_sum, add_smul, Finset.sum_add_distrib, map_add, map_sum, map_rat_smul,
      map_zsmul, Rat.cast_smul_eq_qsmul, Int.cast_smul_eq_zsmul]
    rfl
  have lattice : HasSum (fun y : L => F (z + y)) S := by
    rw [← (b.restrictScalars ℤ).equivFun.symm.toEquiv.hasSum_iff]
    simpa [F, ← coordinates, Function.comp_def] using series
  have coset : HasSum (fun x => if x - z ∈ L then F x else 0) S := by
    rw [← (Equiv.addLeft z).hasSum_iff]
    simpa [Function.comp_def]
      using! hasSum_subtype_iff_indicator (f := fun y => F (z + y)).1 lattice
  have punctured : HasSum (fun x : {x : K // x ≠ 0} => if x.1 - z ∈ L then F x else 0) (S - _) :=
    (hasSum_singleton 0 _).hasSum_iff_compl.1 coset
  simpa [F, Function.comp_def, ← standardGaussian_realCoord u hε]
    using! unitsEquivNeZero.hasSum_iff.2 punctured

end Matrix

theorem integral_exp_mul_exp {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) :
    ∫ u : ℝ, Real.exp (-(c * Real.exp u ^ 2)) * exp (z * u) =
      2⁻¹ * (c ^ (-z / 2) * Gamma (z / 2)) := by
  let g (t : ℝ) : ℂ := t ^ (z / 2 - 1) * exp (-(c * t))
  have integrand (u : ℝ) :
      Real.exp (-(c * Real.exp u ^ 2)) * exp (z * u) = Real.exp (2 * u) • g (Real.exp (2 * u)) := by
    simp [g, cpow_def_of_ne_zero, log_exp, Real.pi_pos, Real.pi_pos.le, ← exp_add, ← exp_nat_mul]
    ring_nf
  calc _ = 2⁻¹ * ∫ t in Set.Ioi 0, g t := by
        simp only [integrand, ← GeneralLemmas.integral_comp_exp]
        simpa using Measure.integral_comp_mul_left (fun v => Real.exp v • g (Real.exp v)) 2
    _ = _ := by
        rw [integral_cpow_mul_exp_neg_mul_Ioi (by simpa) hc, one_div, inv_cpow_ofReal_nonneg hc.le,
          neg_div, cpow_neg]

variable (K) in
noncomputable def dedekindGammaFactor (s : ℂ) : ℂ :=
  exp (s * Real.log √|(discr K : ℝ)|) * (s.Gammaℝ ^ nrRealPlaces K * s.Gammaℂ ^ nrComplexPlaces K)

variable (K) in
theorem dedekindGammaFactor_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    dedekindGammaFactor K s ≠ 0 := by
  simp [dedekindGammaFactor, Gammaℝ_ne_zero_of_re_pos, Gammaℂ_def, Gamma_ne_zero_of_re_pos, hs]

variable (K) in
theorem integral_radialGaussian_mul_exp {s : ℂ} (hs : 0 < s.re) :
    ∫ u : InfinitePlace K → ℝ,
      radialGaussian u * exp (s * (logVolume u + Real.log √|(discr K : ℝ)|)) =
      2⁻¹ ^ finrank ℚ K * dedekindGammaFactor K s := by
  classical
  simp only [mul_add, exp_add, ← mul_assoc, integral_mul_const]
  rw [dedekindGammaFactor, mul_comm (exp _), ← mul_assoc]
  congr 1
  have re_pos (w : InfinitePlace K) : 0 < (w.mult * s).re := by simp [hs, w.mult_pos]
  calc ∫ u : InfinitePlace K → ℝ, radialGaussian u * exp (s * logVolume u)
    _ = ∏ w : InfinitePlace K,
        ∫ u : ℝ, Real.exp (-(w.mult * π * Real.exp u ^ 2)) * exp (w.mult * s * u) := by
      rw [← integral_fintype_prod_volume_eq_prod]
      congr with u
      simp [radialGaussian, logVolume_apply, ← exp_sum, ← exp_add, Finset.mul_sum,
        Finset.sum_add_distrib]
      ring_nf
    _ = (∏ _w : {w : InfinitePlace K // w.IsReal}, 2⁻¹ * s.Gammaℝ) *
        ∏ _w : {w : InfinitePlace K // w.IsComplex}, 2⁻¹ ^ 2 * s.Gammaℂ := by
      simp only [integral_exp_mul_exp (mul_pos (Nat.cast_pos.2 mult_pos) Real.pi_pos) (re_pos _)]
      rw [prod_eq_prod_mul_prod]
      congr! 2 with w _ w
      · simp [Gammaℝ_def]
      · simp [Gammaℂ_def, neg_div, field]
    _ = _ := by
      rw [← card_add_two_mul_card_eq_rank, pow_add, pow_mul]
      simp only [Finset.prod_const, Finset.card_univ, mul_pow]
      ring

end NumberField
