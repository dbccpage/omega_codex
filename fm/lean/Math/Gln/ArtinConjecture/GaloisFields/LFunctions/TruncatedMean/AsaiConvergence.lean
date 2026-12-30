import Gln.ArtinConjecture.GaloisFields.LFunctions.TruncatedMean.LineShift
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.MeanCutContour
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.AsaiFamilyMasses

variable {B : Base}

structure Cv (W : TowerWithFamilies B) {m : ℕ} (π : Fin m → B.Form) (θ Kd : ℝ) : Prop where
  th : 0 < θ
  constantNonneg : 0 ≤ Kd
  nm1 : ∀ p : B.P, 1 ≤ nm p
  bar : ∀ p : B.P, nm (bar p) = nm p
  sm : Summable fun p : B.P => (nm p : ℝ) ^ (-(1 + θ / 2))
  dat : ∀ a p, ‖B.dat (π a) p‖ ≤ Kd * (nm p : ℝ) ^ (-θ)

variable (W : TowerWithFamilies B)

def S1 {m : ℕ} (π : Fin m → B.Form) (a : Fin m) (z : ℂ) : ℂ :=
  ∑' p, mu p * sh (W.dat (π a)) z p / (Real.sqrt (deg p) : ℂ)

def S2 {m : ℕ} (π : Fin m → B.Form) (a b : Fin m) (z : ℂ) : ℂ :=
  ∑' p, W.dat (π a) p * W.dat (π b) (bar p) * (nm p : ℂ) ^ (-z)

variable {W} {m : ℕ} {π : Fin m → B.Form} {θ Kd : ℝ}

theorem Cv.primeNorm_cast_ne_zero_of_convergence (h : Cv W π θ Kd) (p : B.P) : (nm p : ℂ) ≠ 0 := by
  have := h.nm1 p
  exact_mod_cast (show nm p ≠ 0 by omega)

theorem Cv.const_mul_primeNorm_rpow_nonneg (h : Cv W π θ Kd) (c : ℝ) (p : B.P) : 0 ≤ Kd * (nm p : ℝ) ^ c :=
  mul_nonneg h.constantNonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem t1_le (h : Cv W π θ Kd) (a : Fin m) (p : B.P) (z : ℂ) (hz : 1 - θ / 2 ≤ z.re) :
    ‖mu p * sh (W.dat (π a)) z p / (Real.sqrt (deg p) : ℂ)‖ ≤ Kd * (nm p : ℝ) ^ (-(1 + θ / 2)) := by
  have hs := sh_le p (h.nm1 p) ((dat_le W (π a) p).trans (h.dat a p)) z hz
  rw [show θ + (1 - θ / 2) = 1 + θ / 2 by ring] at hs
  have hm : ‖(mu p : ℂ)‖ ≤ 1 := by unfold mu; split_ifs <;> simp
  have hd : (1 : ℝ) ≤ ‖(Real.sqrt (deg p) : ℂ)‖ := by
    rw [norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.one_le_sqrt]
    exact_mod_cast (p.1.2.2).pos
  rw [norm_div, norm_mul, div_le_iff₀ (by linarith)]
  calc ‖(mu p : ℂ)‖ * ‖sh (W.dat (π a)) z p‖ ≤ 1 * (Kd * (nm p : ℝ) ^ (-(1 + θ / 2))) :=
        mul_le_mul hm hs (norm_nonneg _) zero_le_one
    _ ≤ _ := by rw [one_mul]; exact le_mul_of_one_le_right (h.const_mul_primeNorm_rpow_nonneg _ p) hd

theorem t2_le (h : Cv W π θ Kd) (a b : Fin m) (p : B.P) (z : ℂ) (hz : 2 - θ ≤ z.re) :
    ‖W.dat (π a) p * W.dat (π b) (bar p) * (nm p : ℂ) ^ (-z)‖ ≤ Kd ^ 2 * (nm p : ℝ) ^ (-(1 + θ / 2)) := by
  have hpos : (0 : ℝ) < nm p := by have := h.nm1 p; exact_mod_cast (show 0 < nm p by omega)
  have h1 : (1 : ℝ) ≤ nm p := by exact_mod_cast h.nm1 p
  have ha := (dat_le W (π a) p).trans (h.dat a p)
  have hb := (dat_le W (π b) (bar p)).trans (h.dat b (bar p))
  rw [h.bar p] at hb
  rw [norm_mul, norm_mul, norm_natCast_cpow_of_pos (by exact_mod_cast hpos), neg_re]
  have hz' : (nm p : ℝ) ^ (-z.re) ≤ (nm p : ℝ) ^ (-(2 - θ)) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have e : (nm p : ℝ) ^ (-θ) * (nm p : ℝ) ^ (-θ) * (nm p : ℝ) ^ (-(2 - θ)) = (nm p : ℝ) ^ (-(2 + θ)) := by
    rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]; ring_nf
  have e2 : (nm p : ℝ) ^ (-(2 + θ)) ≤ (nm p : ℝ) ^ (-(1 + θ / 2)) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith [h.th])
  calc ‖W.dat (π a) p‖ * ‖W.dat (π b) (bar p)‖ * (nm p : ℝ) ^ (-z.re)
      ≤ (Kd * (nm p : ℝ) ^ (-θ)) * (Kd * (nm p : ℝ) ^ (-θ)) * (nm p : ℝ) ^ (-(2 - θ)) := by
        exact mul_le_mul (mul_le_mul ha hb (norm_nonneg _) (h.const_mul_primeNorm_rpow_nonneg _ p)) hz' (by positivity)
          (mul_nonneg (h.const_mul_primeNorm_rpow_nonneg _ p) (h.const_mul_primeNorm_rpow_nonneg _ p))
    _ = Kd ^ 2 * ((nm p : ℝ) ^ (-θ) * (nm p : ℝ) ^ (-θ) * (nm p : ℝ) ^ (-(2 - θ))) := by ring
    _ ≤ Kd ^ 2 * (nm p : ℝ) ^ (-(1 + θ / 2)) := by
        rw [e]; exact mul_le_mul_of_nonneg_left e2 (sq_nonneg _)

theorem S1_diff (h : Cv W π θ Kd) (a : Fin m) : DifferentiableOn ℂ (S1 W π a) {z | 1 - θ / 2 < z.re} := by
  refine differentiableOn_tsum_of_summable_norm (h.sm.mul_left Kd) (fun p => ?_)
    (isOpen_lt continuous_const continuous_re) (fun p z hz => t1_le h a p z (le_of_lt hz))
  intro z _
  simp only [sh]
  exact ((((differentiableAt_id.neg.const_cpow (Or.inl (h.primeNorm_cast_ne_zero_of_convergence p))).const_mul
    (W.dat (π a) p)).const_mul (mu p)).div_const _).differentiableWithinAt

theorem S2_diff (h : Cv W π θ Kd) (a b : Fin m) : DifferentiableOn ℂ (S2 W π a b) {z | 2 - θ < z.re} := by
  refine differentiableOn_tsum_of_summable_norm (h.sm.mul_left (Kd ^ 2)) (fun p => ?_)
    (isOpen_lt continuous_const continuous_re) (fun p z hz => t2_le h a b p z (le_of_lt hz))
  intro z _
  exact ((differentiableAt_id.neg.const_cpow (Or.inl (h.primeNorm_cast_ne_zero_of_convergence p))).const_mul _).differentiableWithinAt

theorem S1_le (h : Cv W π θ Kd) (a : Fin m) (z : ℂ) (hz : 1 - θ / 2 ≤ z.re) :
    ‖S1 W π a z‖ ≤ ∑' p : B.P, Kd * (nm p : ℝ) ^ (-(1 + θ / 2)) :=
  tsum_of_norm_bounded (h.sm.mul_left Kd).hasSum fun p => t1_le h a p z hz

theorem S2_le (h : Cv W π θ Kd) (a b : Fin m) (z : ℂ) (hz : 2 - θ ≤ z.re) :
    ‖S2 W π a b z‖ ≤ ∑' p : B.P, Kd ^ 2 * (nm p : ℝ) ^ (-(1 + θ / 2)) :=
  tsum_of_norm_bounded (h.sm.mul_left (Kd ^ 2)).hasSum fun p => t2_le h a b p z hz

theorem asaiProduct_sum_shift_eq_exp (h : Cv W π θ Kd) (u : Fin m → ℂ) (hu : ∀ a, 1 - θ / 2 ≤ (u a).re) :
    Apm 1 (∑ a, sh (W.dat (π a)) (u a)) =
      exp (∑ a, S1 W π a (u a) + (∑ a, ∑ b, S2 W π a b (u a + u b)) / 2) := by
  have hs1 : ∀ a, Summable fun p => mu p * sh (W.dat (π a)) (u a) p / (Real.sqrt (deg p) : ℂ) := fun a =>
    Summable.of_norm_bounded (h.sm.mul_left Kd) fun p => t1_le h a p (u a) (hu a)
  have hs2 : ∀ a b, Summable fun p => W.dat (π a) p * W.dat (π b) (bar p) * (nm p : ℂ) ^ (-(u a + u b)) :=
    fun a b => Summable.of_norm_bounded (h.sm.mul_left (Kd ^ 2)) fun p =>
      t2_le h a b p _ (by simp only [add_re]; linarith [hu a, hu b])
  have e1 : ∑ a, S1 W π a (u a) = ∑' p, ∑ a, mu p * sh (W.dat (π a)) (u a) p / (Real.sqrt (deg p) : ℂ) := by
    rw [Summable.tsum_finsetSum fun a _ => hs1 a]; rfl
  have e2 : ∑ a, ∑ b, S2 W π a b (u a + u b) =
      ∑' p, ∑ a, ∑ b, W.dat (π a) p * W.dat (π b) (bar p) * (nm p : ℂ) ^ (-(u a + u b)) := by
    rw [Summable.tsum_finsetSum fun a _ => summable_sum fun b _ => hs2 a b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Summable.tsum_finsetSum fun b _ => hs2 a b]; rfl
  rw [e1, e2]
  unfold Apm pr
  congr 1
  rw [Units.val_one, Int.cast_one, one_mul]
  congr 2
  · funext p
    rw [Finset.sum_apply, Finset.mul_sum, Finset.sum_div]
  · congr 1
    funext p
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [sh, h.bar p, neg_add, cpow_add _ _ (h.primeNorm_cast_ne_zero_of_convergence p)]
    ring

theorem differentiableOn_asaiProduct_sum_shift (h : Cv W π θ Kd) :
    DifferentiableOn ℂ (fun u : Fin m → ℂ => Apm 1 (∑ a, sh (W.dat (π a)) (u a))) {u | ∀ a, 1 - θ / 2 < (u a).re} := by
  have heq : Set.EqOn (fun u : Fin m → ℂ => Apm 1 (∑ a, sh (W.dat (π a)) (u a)))
      (fun u => exp (∑ a, S1 W π a (u a) + (∑ a, ∑ b, S2 W π a b (u a + u b)) / 2))
      {u | ∀ a, 1 - θ / 2 < (u a).re} := by
    intro u hu
    exact asaiProduct_sum_shift_eq_exp h u fun a => le_of_lt (hu a)
  refine DifferentiableOn.congr ?_ heq
  have h1 : DifferentiableOn ℂ (fun u : Fin m → ℂ => ∑ a, S1 W π a (u a)) {u | ∀ a, 1 - θ / 2 < (u a).re} :=
    DifferentiableOn.fun_sum fun a _ => (S1_diff h a).comp (differentiable_apply a).differentiableOn
      fun u hu => hu a
  have h2 : DifferentiableOn ℂ (fun u : Fin m → ℂ => ∑ a, ∑ b, S2 W π a b (u a + u b))
      {u | ∀ a, 1 - θ / 2 < (u a).re} :=
    DifferentiableOn.fun_sum fun a _ => DifferentiableOn.fun_sum fun b _ => (S2_diff h a b).comp
      ((differentiable_apply a).add (differentiable_apply b)).differentiableOn fun u hu => by
        simp only [Set.mem_setOf_eq, add_re]; linarith [hu a, hu b]
  have h3 : DifferentiableOn ℂ (fun u : Fin m → ℂ => (∑ a, ∑ b, S2 W π a b (u a + u b)) / 2)
      {u | ∀ a, 1 - θ / 2 < (u a).re} := by
    simpa only [div_eq_mul_inv] using h2.mul_const (2⁻¹ : ℂ)
  exact (h1.add h3).cexp

theorem norm_asaiProduct_sum_shift_le_exp (h : Cv W π θ Kd) (u : Fin m → ℂ) (hu : ∀ a, 1 - θ / 2 ≤ (u a).re) :
    ‖Apm 1 (∑ a, sh (W.dat (π a)) (u a))‖ ≤
      Real.exp (m * ∑' p : B.P, Kd * (nm p : ℝ) ^ (-(1 + θ / 2)) +
        m * m * (∑' p : B.P, Kd ^ 2 * (nm p : ℝ) ^ (-(1 + θ / 2))) / 2) := by
  rw [asaiProduct_sum_shift_eq_exp h u hu, norm_exp]
  refine Real.exp_le_exp.mpr ((re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => S1_le h a (u a) (hu a)).trans ?_)
    simp
  · rw [norm_div, Complex.norm_two]
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    set S := ∑' p : B.P, Kd ^ 2 * (nm p : ℝ) ^ (-(1 + θ / 2))
    have hb : ∀ a b, ‖S2 W π a b (u a + u b)‖ ≤ S := fun a b =>
      S2_le h a b _ (by simp only [add_re]; linarith [hu a, hu b])
    calc ‖∑ a, ∑ b, S2 W π a b (u a + u b)‖ ≤ ∑ a, ∑ b, ‖S2 W π a b (u a + u b)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
      _ ≤ ∑ _a : Fin m, ∑ _b : Fin m, S := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hb a b
      _ = m * m * S := by simp [mul_assoc]

end ArtinGaloisProofs.MeanCutContour
