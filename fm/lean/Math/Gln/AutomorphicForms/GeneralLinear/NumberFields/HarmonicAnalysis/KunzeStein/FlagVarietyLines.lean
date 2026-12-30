import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.Basic
open Filter RamanujanSelberg Matrix MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace GeneralLinearForms.KunzeStein
open GeneralLinearForms.SymmetricFunctions (Uni dg)
open GeneralLinearForms.Proofs₂.HarishChandraFunction_xi (nu SL LF)
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {τ : Measure K} {d n : ℕ} {Kp : ∀ n, Subgroup (GL (Fin n) K)}
local notation "𝔾" => GL (Fin (n + 1)) K
namespace cond

theorem ne (i : Fin n) : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
theorem R_one (i : Fin n) (f : 𝔾 → ℝ≥0∞) (g : 𝔾) : R τ d n i 1 f g = ∫⁻ t, f (g * gl n (transvection i.succ i.castSucc t)) ∂τ := by simp [R]
theorem R_line (L : LF τ d Kp) (i : Fin n) (s : ℝ) (f : 𝔾 → ℝ≥0∞) (g : 𝔾) (x : K) :
    R τ d n i s f (g * gl n (transvection i.succ i.castSucc x)) = R1 τ d s (fun t => f (g * gl n (transvection i.succ i.castSucc t))) x := by
  have := L.haar
  rw [R1, ← lintegral_add_left_eq_self _ x, R]
  simp only [gl_transvection_add (ne i), mul_assoc, add_sub_cancel_left]
theorem R_const (L : LF τ d Kp) (i : Fin n) (f : 𝔾 → ℝ≥0∞) (g : 𝔾) (x : K) :
    R τ d n i 1 f (g * gl n (transvection i.succ i.castSucc x)) = R τ d n i 1 f g := by
  rw [R_line L, R_one]; simp [R1]
theorem gam (L : LF τ d Kp) : ∃ γ : K → ℝ≥0∞, Measurable γ ∧ ∫⁻ t, γ t ∂τ = 1 ∧ ∀ t, γ t ≠ 0 := by
  have := L.haar
  have := sig L
  obtain ⟨g, h0, hm, hi⟩ := exists_pos_lintegral_lt_of_sigmaFinite τ one_ne_zero
  have hm' : Measurable fun t => (g t : ℝ≥0∞) := hm.coe_nnreal_ennreal
  have h1 : ∫⁻ t, (g t : ℝ≥0∞) ∂τ ≠ 0 := fun h => by
    obtain ⟨t, ht⟩ := ((lintegral_eq_zero_iff hm').1 h).exists
    exact (h0 t).ne' (by simpa using ht)
  refine ⟨fun t => (∫⁻ t, (g t : ℝ≥0∞) ∂τ)⁻¹ * g t, hm'.const_mul _, ?_, fun t => mul_ne_zero (ENNReal.inv_ne_zero.2 hi.ne_top) (by simpa using (h0 t).ne')⟩
  rw [lintegral_const_mul _ hm', ENNReal.inv_mul_cancel h1 hi.ne_top]
theorem mono (L : LF τ d Kp) (hu : St_uni τ d n) (i : Fin n) {f g : 𝔾 → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (C : ℝ≥0∞)
    (h : ∀ v, R τ d n i 1 f v ≤ C * R τ d n i 1 g v) : ∫⁻ v, f v ∂dv τ n ≤ C * ∫⁻ v, g v ∂dv τ n := by
  obtain ⟨γ, hm, h1, -⟩ := gam L
  rw [hu.2.2.2 i f γ hf hm h1, hu.2.2.2 i g γ hg hm h1, ← lintegral_const_mul _ ((hm.fun_comp (meas_ent _ _)).fun_mul (R_meas L i 1 hg))]
  refine lintegral_mono fun v => ?_
  rw [mul_left_comm]
  exact mul_le_mul_right (h v) _

theorem diagonalUnit_one₄ : (dg 1 : 𝔾) = 1 := Units.ext (by simp [dg])
theorem uni_one : Uni (1 : 𝔾) := fun a b _ => by simp [one_apply]
theorem isBorelEquivariant_mul_unipotent {e : Fin (n + 1) → ℝ} {f : 𝔾 → ℝ≥0∞} (h : IsBorelEquivariant d n e f) (g : 𝔾) {y : 𝔾} (hy : Uni y) : f (g * y) = f g := by
  simpa [diagonalUnit_one₄, modulus_one₂] using h.2 g y 1 hy
def lg (d : ℕ) (t : K) : ℝ := Real.log (‖t‖ ^ d)
theorem md_eq_ofReal_exp_lg {t : K} (h : t ≠ 0) : md d t = .ofReal (Real.exp (lg d t)) := by
  rw [md_eq_ofReal_norm_pow, lg, Real.exp_log (pow_pos (norm_pos_iff.2 h) _)]
theorem exp_rpow (x e : ℝ) : ENNReal.ofReal (Real.exp x) ^ e = .ofReal (Real.exp (e * x)) := by
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm]
theorem exp_add (x y : ℝ) : ENNReal.ofReal (Real.exp x) * ENNReal.ofReal (Real.exp y) = .ofReal (Real.exp (x + y)) := by
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
theorem exp_sum {ι : Type} [Fintype ι] (x : ι → ℝ) : ∏ i, ENNReal.ofReal (Real.exp (x i)) = .ofReal (Real.exp (∑ i, x i)) := by
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
theorem ch (e : Fin (n + 1) → ℝ) (t : Fin (n + 1) → Kˣ) : ∏ i, md d (t i).val ^ e i = .ofReal (Real.exp (∑ i, e i * lg d (t i).val)) := by
  simp only [fun i => md_eq_ofReal_exp_lg (d := d) (t i).ne_zero, exp_rpow, exp_sum]
theorem isBorelEquivariant_mul_diagonal {e : Fin (n + 1) → ℝ} {f : 𝔾 → ℝ≥0∞} (h : IsBorelEquivariant d n e f) (g : 𝔾) (t : Fin (n + 1) → Kˣ) :
    f (g * dg t) = .ofReal (Real.exp (∑ i, (-rho n i - e i) * lg d (t i).val)) * f g := by
  rw [← ch]; simpa using h.2 g 1 t uni_one
theorem isBorelEquivariant_rpow {μ : 𝔾 → ℝ≥0∞} (h : IsBorelEquivariant d n (rho n) μ) {θ : ℝ} (h0 : 0 ≤ θ) : IsBorelEquivariant d n ((2 * θ - 1) • rho n) fun g => μ g ^ θ := by
  refine ⟨h.1.pow_const _, fun g y t hy => ?_⟩
  simp only [h.2 g y t hy, ENNReal.mul_rpow_of_nonneg _ _ h0, ch, exp_rpow, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  congr 4; funext i; ring
theorem isBorelEquivariant_geometricMean {μ ν : 𝔾 → ℝ≥0∞} (h : IsBorelEquivariant d n (rho n) μ) (h' : IsBorelEquivariant d n (rho n) ν) : IsBorelEquivariant d n (rho n) fun g => (μ g * ν g) ^ (1 / 2 : ℝ) := by
  refine ⟨(h.1.mul h'.1).pow_const _, fun g y t hy => ?_⟩
  simp only [h.2 g y t hy, h'.2 g y t hy, ch]
  rw [mul_mul_mul_comm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), exp_add, exp_rpow]
  congr 3; ring
theorem isBorelEquivariant_intertwiner_swap (hr : St_root τ d n) {μ : 𝔾 → ℝ≥0∞} (h : IsBorelEquivariant d n (rho n) μ) (i : Fin n) :
    IsBorelEquivariant d n (rho n ∘ Equiv.swap i.castSucc i.succ) (R τ d n i 1 μ) := by
  have := (hr i _ μ h).1
  rwa [show rho n i.castSucc - rho n i.succ = 1 by simp [rho]] at this
theorem ell_y (hr : St_root τ d n) {μ : 𝔾 → ℝ≥0∞} (h : IsBorelEquivariant d n (rho n) μ) (i : Fin n) (g : 𝔾) {y : 𝔾} (hy : Uni y) :
    ell τ d n μ i (g * y) = ell τ d n μ i g := by
  rw [ell, ell, isBorelEquivariant_mul_unipotent h g hy, isBorelEquivariant_mul_unipotent (isBorelEquivariant_intertwiner_swap hr h i) g hy]
theorem ell_meas (L : LF τ d Kp) {μ : 𝔾 → ℝ≥0∞} (h : Measurable μ) (i : Fin n) : Measurable (ell τ d n μ i) :=
  (h.div (R_meas L i 1 h)).ennreal_toReal.log
theorem measurable_DD {μ : 𝔾 → ℝ≥0∞} (h : Measurable μ) : Measurable (DD n μ) := h.mul (h.comp (measurable_mul_const _))
theorem DD_mul_dg {μ : 𝔾 → ℝ≥0∞} (h : IsBorelEquivariant d n (rho n) μ) (g : 𝔾) (t : Fin (n + 1) → Kˣ) : DD n μ (g * dg t) = DD n μ g := by
  have e : dg t * w0 n = w0 n * dg (fun i => t i.rev) := Units.ext (by
    ext a b
    simp only [w0, Units.val_mul, gl_perm, dg, diagonal_mul, mul_diagonal, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq, Fin.revPerm_apply]
    split_ifs with h
    · subst h; simp
    · simp)
  rw [DD, DD, mul_assoc g, e, ← mul_assoc g, isBorelEquivariant_mul_diagonal h, isBorelEquivariant_mul_diagonal h, mul_mul_mul_comm, exp_add, ← Equiv.sum_comp Fin.revPerm, ← Finset.sum_add_distrib,
    Finset.sum_eq_zero]
  · simp
  · intro i _
    have : rho n i.rev = -rho n i := by
      simp only [rho, Fin.val_rev, Nat.add_sub_add_right, Nat.cast_sub (Nat.le_of_lt_succ i.2)]; ring
    simp only [Fin.revPerm_apply, this]; ring
theorem lint_pi {X : Type} [MeasurableSpace X] (m : Measure X) [SigmaFinite m] (C : ℝ≥0∞) : ∀ (n : ℕ) (f : Fin n → X → ℝ≥0∞), (∀ i, Measurable (f i)) →
    (∀ i, ∫⁻ x, f i x ∂m ≤ C) → ∫⁻ x, ∏ i, f i (x i) ∂(Measure.pi fun _ => m) ≤ C ^ n
  | 0, f, _, _ => by simp
  | n + 1, f, hf, h => by
    have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => m) 0).lintegral_comp
      (f := fun p => f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)) (by fun_prop)
    rw [lintegral_prod_mul (f := f 0) (g := fun x : Fin n → X => ∏ i : Fin n, f i.succ (x i)) (hf 0).aemeasurable (Measurable.aemeasurable (by fun_prop))] at e
    simp only [Fin.prod_univ_succ]
    refine (le_of_eq e).trans ?_
    rw [pow_succ']
    exact mul_le_mul' (h 0) (lint_pi m C n _ (fun i => hf _) fun i => h _)
end cond
end GeneralLinearForms.KunzeStein
