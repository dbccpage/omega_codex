import Gln.AbcConjecture.NumberFields.Torelli.Curve.Defs

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

variable {f g : ℂ → ℂ} {z c r p q : ℂ}

theorem Plane_clm (L : ℂ →L[ℝ] ℂ) (v : ℂ) :
    L v = (L 1 - I * L I) / 2 * v + (L 1 + I * L I) / 2 * conj v := by
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, v = a + b * I := ⟨v.re, v.im, (re_add_im v).symm⟩
  have h : L (a + b * I) = a * L 1 + b * L I := by
    have e1 : ((a : ℂ) + b * I) = a • (1 : ℂ) + b • I := by simp [Complex.real_smul]
    rw [e1, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  rw [h]
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  linear_combination ((b : ℂ) * L I) * I_sq

theorem Plane_of_clm {L : ℂ →L[ℝ] ℂ} {p q : ℂ} (h : ∀ v, L v = p * v + q * conj v) :
    (L 1 - I * L I) / 2 = p ∧ (L 1 + I * L I) / 2 = q := by
  have h1 := h 1
  have hI := h I
  simp only [map_one, mul_one, conj_I] at h1 hI
  rw [h1, hI]
  constructor
  · linear_combination ((q - p) / 2) * I_sq
  · linear_combination ((p - q) / 2) * I_sq

theorem dz_dzBar_eq_of_fderiv (h : ∀ v, fderiv ℝ f z v = p * v + q * conj v) : dz f z = p ∧ dzBar f z = q :=
  Plane_of_clm h

theorem wirtingerDz_congr (h : f =ᶠ[𝓝 z] g) : dz f z = dz g z := by
  simp only [dz, h.fderiv_eq]
theorem dzBar_congr (h : f =ᶠ[𝓝 z] g) : dzBar f z = dzBar g z := by
  simp only [dzBar, h.fderiv_eq]
theorem fderiv_eq_dz_add_dzBar (v : ℂ) : fderiv ℝ f z v = dz f z * v + dzBar f z * conj v := Plane_clm _ v
theorem wirtingerDz_const (a : ℂ) : dz (fun _ => a) z = 0 := by simp [dz]
theorem dzBar_const (a : ℂ) : dzBar (fun _ => a) z = 0 := by simp [dzBar]
theorem wirtingerDz_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dz (fun u => f u + g u) z = dz f z + dz g z := by
  simp only [dz, fderiv_fun_add hf hg, ContinuousLinearMap.add_apply]; ring
theorem dzBar_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dzBar (fun u => f u + g u) z = dzBar f z + dzBar g z := by
  simp only [dzBar, fderiv_fun_add hf hg, ContinuousLinearMap.add_apply]; ring
theorem wirtingerDz_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dz (fun u => f u - g u) z = dz f z - dz g z := by
  simp only [dz, fderiv_fun_sub hf hg, ContinuousLinearMap.sub_apply]; ring
theorem dzBar_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dzBar (fun u => f u - g u) z = dzBar f z - dzBar g z := by
  simp only [dzBar, fderiv_fun_sub hf hg, ContinuousLinearMap.sub_apply]; ring
theorem wirtingerDz_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) (h : ∀ i ∈ s, DifferentiableAt ℝ (F i) z) :
    dz (fun u => ∑ i ∈ s, F i u) z = ∑ i ∈ s, dz (F i) z := by
  simp only [dz, fderiv_fun_sum h, ContinuousLinearMap.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_div]
theorem dzBar_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) (h : ∀ i ∈ s, DifferentiableAt ℝ (F i) z) :
    dzBar (fun u => ∑ i ∈ s, F i u) z = ∑ i ∈ s, dzBar (F i) z := by
  simp only [dzBar, fderiv_fun_sum h, ContinuousLinearMap.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_div]

theorem Plane_fderiv_const_mul (a : ℂ) : fderiv ℝ (fun u => a * f u) z = a • fderiv ℝ f z := by
  by_cases hf : DifferentiableAt ℝ f z
  · exact fderiv_const_mul hf a
  by_cases ha : a = 0
  · subst ha; simp
  have : ¬ DifferentiableAt ℝ (fun u => a * f u) z := by
    intro h
    apply hf
    have := h.const_mul a⁻¹
    simpa [← mul_assoc, inv_mul_cancel₀ ha] using this
  rw [fderiv_zero_of_not_differentiableAt this, fderiv_zero_of_not_differentiableAt hf, smul_zero]

theorem wirtingerDz_const_mul (a : ℂ) : dz (fun u => a * f u) z = a * dz f z := by
  simp only [dz, Plane_fderiv_const_mul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
theorem dzBar_const_mul (a : ℂ) : dzBar (fun u => a * f u) z = a * dzBar f z := by
  simp only [dzBar, Plane_fderiv_const_mul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
theorem dz_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dz (fun u => f u * g u) z = dz f z * g z + f z * dz g z := by
  simp only [dz, fderiv_fun_mul hf hg, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]; ring
theorem dzBar_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dzBar (fun u => f u * g u) z = dzBar f z * g z + f z * dzBar g z := by
  simp only [dzBar, fderiv_fun_mul hf hg, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]; ring

theorem Plane_fderiv_conj : fderiv ℝ (fun u => conj (f u)) z = (conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp (fderiv ℝ f z) := by
  have : (fun u => conj (f u)) = (conjCLE : ℂ ≃L[ℝ] ℂ) ∘ f := by ext u; simp
  rw [this, ContinuousLinearEquiv.comp_fderiv]

theorem wirtingerDz_conj : dz (fun u => conj (f u)) z = conj (dzBar f z) := by
  simp only [dz, dzBar, Plane_fderiv_conj, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, map_div₀, map_add, map_mul, conj_I, map_ofNat]; ring
theorem dzBar_conj : dzBar (fun u => conj (f u)) z = conj (dz f z) := by
  simp only [dz, dzBar, Plane_fderiv_conj, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, map_div₀, map_sub, map_mul, conj_I, map_ofNat]; ring

theorem Plane_fderiv_hol (h : DifferentiableAt ℂ f z) (v : ℂ) : fderiv ℝ f z v = deriv f z * v := by
  rw [h.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars']
  rw [show v = v • (1 : ℂ) by simp, map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  rfl

theorem Plane_hol (h : DifferentiableAt ℂ f z) : dz f z = deriv f z ∧ dzBar f z = 0 :=
  dz_dzBar_eq_of_fderiv fun v => by rw [Plane_fderiv_hol h]; ring

theorem dz_eq_deriv_of_holomorphic (h : DifferentiableAt ℂ f z) : dz f z = deriv f z := (Plane_hol h).1
theorem dzBar_eq_zero_of_holomorphic (h : DifferentiableAt ℂ f z) : dzBar f z = 0 := (Plane_hol h).2
theorem holomorphic_of_dzBar_eq_zero (h : DifferentiableAt ℝ f z) (h0 : dzBar f z = 0) : DifferentiableAt ℂ f z := by
  refine (hasFDerivAt_of_restrictScalars ℝ (f' := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (dz f z))
    h.hasFDerivAt ?_).differentiableAt
  ext1 v
  rw [fderiv_eq_dz_add_dzBar, h0]
  simp [mul_comm]
theorem analyticAt_of_dzBar_eq_zero (h : ∀ᶠ u in 𝓝 z, DifferentiableAt ℝ f u ∧ dzBar f u = 0) : AnalyticAt ℂ f z := by
  refine DifferentiableOn.analyticAt (s := {u | DifferentiableAt ℝ f u ∧ dzBar f u = 0}) ?_ h
  intro u hu
  exact (holomorphic_of_dzBar_eq_zero hu.1 hu.2).differentiableWithinAt

theorem Plane_comp (hf : DifferentiableAt ℝ f (g z)) (hg : DifferentiableAt ℝ g z) :
    dz (fun u => f (g u)) z = dz f (g z) * dz g z + dzBar f (g z) * conj (dzBar g z) ∧
    dzBar (fun u => f (g u)) z = dz f (g z) * dzBar g z + dzBar f (g z) * conj (dz g z) := by
  apply dz_dzBar_eq_of_fderiv
  intro v
  rw [show (fun u => f (g u)) = f ∘ g from rfl, fderiv_comp z hf hg, ContinuousLinearMap.comp_apply,
    fderiv_eq_dz_add_dzBar (f := f), fderiv_eq_dz_add_dzBar (f := g)]
  simp only [map_add, map_mul, conj_conj]
  ring

theorem wirtingerDz_comp (hf : DifferentiableAt ℝ f (g z)) (hg : DifferentiableAt ℝ g z) :
    dz (fun u => f (g u)) z = dz f (g z) * dz g z + dzBar f (g z) * conj (dzBar g z) := (Plane_comp hf hg).1
theorem dzBar_comp (hf : DifferentiableAt ℝ f (g z)) (hg : DifferentiableAt ℝ g z) :
    dzBar (fun u => f (g u)) z = dz f (g z) * dzBar g z + dzBar f (g z) * conj (dz g z) := (Plane_comp hf hg).2
theorem dz_comp_holomorphic (hf : DifferentiableAt ℝ f (g z)) (hg : DifferentiableAt ℂ g z) :
    dz (fun u => f (g u)) z = dz f (g z) * deriv g z := by
  rw [wirtingerDz_comp hf (hg.restrictScalars ℝ), dz_eq_deriv_of_holomorphic hg, dzBar_eq_zero_of_holomorphic hg]; simp
theorem dzBar_comp_holomorphic (hf : DifferentiableAt ℝ f (g z)) (hg : DifferentiableAt ℂ g z) :
    dzBar (fun u => f (g u)) z = dzBar f (g z) * conj (deriv g z) := by
  rw [dzBar_comp hf (hg.restrictScalars ℝ), dz_eq_deriv_of_holomorphic hg, dzBar_eq_zero_of_holomorphic hg]; simp

theorem Plane_contDiffAt_apply {n : ℕ} (h : ContDiffAt ℝ (n + 1 : ℕ) f z) (v : ℂ) :
    ContDiffAt ℝ n (fun u => fderiv ℝ f u v) z :=
  (h.fderiv_right (m := n) (by push_cast; exact le_rfl)).clm_apply contDiffAt_const

theorem contDiffAt_wirtingerDz {n : ℕ} (h : ContDiffAt ℝ (n + 1 : ℕ) f z) : ContDiffAt ℝ n (dz f) z :=
  ((Plane_contDiffAt_apply h 1).sub (contDiffAt_const.mul (Plane_contDiffAt_apply h I))).div_const _
theorem contDiffAt_dzBar {n : ℕ} (h : ContDiffAt ℝ (n + 1 : ℕ) f z) : ContDiffAt ℝ n (dzBar f) z :=
  ((Plane_contDiffAt_apply h 1).add (contDiffAt_const.mul (Plane_contDiffAt_apply h I))).div_const _

end AbcNumberFields.Torelli
