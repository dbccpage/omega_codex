import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.ClassicalProperties
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.EntireFunctions.PeriodicFourierDecay

open Complex Matrix MeasureTheory
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.J
variable {d : ℕ}
attribute [local instance] unitAddCircle_measureSpace unitAddCircle_isAddHaarMeasure unitAddCircle_isProbabilityMeasure

def SmoothPeriodicFunctions (d : ℕ) : Subalgebra ℂ ((Fin d → ℝ) → ℂ) where
  carrier := {F | ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ m x, F (x + zr m) = F x}
  mul_mem' a b := ⟨a.1.mul b.1, fun m x => by rw [Pi.mul_apply, a.2, b.2]; rfl⟩
  add_mem' a b := ⟨a.1.add b.1, fun m x => by rw [Pi.add_apply, a.2, b.2]; rfl⟩
  algebraMap_mem' _ := ⟨contDiff_const, fun _ _ => rfl⟩
theorem apply_surjInv_unitTorusProjection (F : SmoothPeriodicFunctions d) (x) : F.1 (Function.surjInv isOpenQuotientMap_unitTorusProjection.surjective (unitTorusProjection x)) = F.1 x := by
  have e := Function.surjInv_eq isOpenQuotientMap_unitTorusProjection.surjective (unitTorusProjection x)
  have : ∀ i, ∃ l : ℤ, Function.surjInv isOpenQuotientMap_unitTorusProjection.surjective (unitTorusProjection x) i = x i + l := fun i => by
    obtain ⟨l, hl⟩ := QuotientAddGroup.eq.1 (congrFun e i).symm
    refine ⟨l, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hl
    linarith
  choose l hl using this
  rw [← F.2.2 l x]
  exact congrArg _ (funext hl)
def ds : SmoothPeriodicFunctions d →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ) where
  toFun F := ⟨fun y => F.1 (Function.surjInv isOpenQuotientMap_unitTorusProjection.surjective y),
    isOpenQuotientMap_unitTorusProjection.isQuotientMap.continuous_iff.2 (F.2.1.continuous.congr fun x => (apply_surjInv_unitTorusProjection F x).symm)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem descend_unitTorusProjection (F : SmoothPeriodicFunctions d) (x) : ds F (unitTorusProjection x) = F.1 x := apply_surjInv_unitTorusProjection F x
theorem norm_apply_le_norm_descend (F : SmoothPeriodicFunctions d) (x) : ‖F.1 x‖ ≤ ‖ds F‖ := descend_unitTorusProjection F x ▸ (ds F).norm_coe_le_norm _
def mn : SmoothPeriodicFunctions d →ₗ[ℂ] ℂ where
  toFun F := ∫ y, ds F y
  map_add' F G := by
    have i : ∀ f : C(UnitAddTorus (Fin d), ℂ), Integrable f := fun f =>
      Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖ (.of_forall f.norm_coe_le_norm)
    rw [map_add]; exact integral_add (i _) (i _)
  map_smul' c F := by rw [map_smul]; exact integral_smul c _
theorem meanValue_one : mn (1 : SmoothPeriodicFunctions d) = 1 := by
  change ∫ _ : UnitAddTorus (Fin d), (1 : ℂ) = 1
  simp
theorem SmoothPeriodicFunctions.diff (F : SmoothPeriodicFunctions d) : Differentiable ℝ F.1 := F.2.1.differentiable (by simp)
def dd (u : Fin d → ℝ) (F : SmoothPeriodicFunctions d) : SmoothPeriodicFunctions d := ⟨fun x => fderiv ℝ F.1 x u,
  (F.2.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const, fun m x => by
    beta_reduce
    rw [← fderiv_comp_add_right, funext (F.2.2 m)]⟩
theorem mean_directionalDeriv_eq_zero (u : Fin d → ℝ) (F : SmoothPeriodicFunctions d) : mn (dd u F) = 0 := by
  have e : dd u F = ∑ i, (u i : ℂ) • dd (zr (Pi.single i 1)) F := by
    ext x
    have : u = ∑ i, u i • zr (Pi.single i 1) := by ext j; simp [zr, Pi.single_apply]
    simp only [dd, AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply]
    conv_lhs => rw [this]
    simp
  rw [e, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, smul_eq_zero]
  refine .inr (norm_le_zero_iff.1 (norm_integral_le_of_line_integral_le _ (zr (Pi.single i 1)) fun x => ?_))
  generalize (Pi.single i 1 : Fin d → ℤ) = m
  have h : ∀ t : ℝ, HasDerivAt (fun t : ℝ => F.1 (x + t • zr m)) ((dd (zr m) F).1 (x + t • zr m)) t := fun t => by
    have := (SmoothPeriodicFunctions.diff F (x + t • zr m)).hasFDerivAt.comp_hasDerivAt t (((hasDerivAt_id t).smul_const (zr m)).const_add x)
    rwa [one_smul] at this
  have c : Continuous fun t : ℝ => (dd (zr m) F).1 (x + t • zr m) := (dd (zr m) F).2.1.continuous.comp (by fun_prop)
  simp only [descend_unitTorusProjection]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (c.intervalIntegrable _ _)]
  simp [F.2.2]
def lam (m : Fin d → ℤ) : (Fin d → ℝ) →L[ℝ] ℂ := ∑ i, (2 * Real.pi * I * m i : ℂ) • ofRealCLM.comp (ContinuousLinearMap.proj i)
theorem lam_ap (m : Fin d → ℤ) (x) : lam m x = 2 * Real.pi * I * ∑ i, (m i : ℂ) * x i := by
  simp [lam, Finset.mul_sum, mul_assoc]
def chi (m : Fin d → ℤ) : SmoothPeriodicFunctions d := ⟨fun x => exp (lam m x), (lam m).contDiff.cexp, fun l x => by
  have : lam m (zr l) = (∑ i, m i * l i : ℤ) * (2 * Real.pi * I) := by rw [lam_ap]; simp [zr, mul_comm]
  simp only [map_add, Complex.exp_add, this, exp_int_mul_two_pi_mul_I, mul_one]⟩
theorem descend_character_eq_mFourier (m : Fin d → ℤ) (y) : ds (chi m) y = UnitAddTorus.mFourier m y := by
  obtain ⟨x, rfl⟩ := isOpenQuotientMap_unitTorusProjection.surjective y
  rw [descend_unitTorusProjection, mFourier_unitTorusProjection, ← lam_ap]; rfl
theorem chi_has (m : Fin d → ℤ) (x) : HasFDerivAt (chi m).1 ((chi m).1 x • lam m) x := (lam m).hasFDerivAt.cexp
theorem chi_norm (m : Fin d → ℤ) (x) : ‖(chi m).1 x‖ = 1 := by
  change ‖exp _‖ = 1
  rw [lam_ap, norm_exp]; simp
def co (m : Fin d → ℤ) : SmoothPeriodicFunctions d →ₗ[ℂ] ℂ := mn.comp (LinearMap.mulLeft ℂ (chi (-m)))
theorem co_eq (m) (F : SmoothPeriodicFunctions d) : co m F = UnitAddTorus.mFourierCoeff (ds F) m :=
  integral_congr_ae (.of_forall fun y => by beta_reduce; rw [← descend_character_eq_mFourier]; rfl)
theorem fourierCoeff_directionalDeriv (m u) (F : SmoothPeriodicFunctions d) : co m (dd u F) = lam m u * co m F := by
  have e : dd u (chi (-m) * F) = chi (-m) * dd u F - lam m u • (chi (-m) * F) := by
    ext x
    have := congrArg (· u) ((chi_has (-m) x).mul (SmoothPeriodicFunctions.diff F x).hasFDerivAt).fderiv
    refine this.trans ?_
    simp [dd, lam_ap]
    ring
  have := mean_directionalDeriv_eq_zero u (chi (-m) * F)
  rw [e, map_sub, map_smul] at this
  exact sub_eq_zero.1 this
theorem co_le (m) (F : SmoothPeriodicFunctions d) : ‖co m F‖ ≤ ‖ds F‖ := by
  have := norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus (Fin d)))) (f := ds (chi (-m) * F)) (C := ‖ds F‖)
    (.of_forall fun y => by
      obtain ⟨x, rfl⟩ := isOpenQuotientMap_unitTorusProjection.surjective y
      rw [descend_unitTorusProjection, Subalgebra.coe_mul, Pi.mul_apply, norm_mul, chi_norm, one_mul]; exact norm_apply_le_norm_descend F x)
  exact this.trans (by simp)

def wt (m : Fin d → ℤ) : ℝ := ∏ i, (1 + (m i : ℝ) ^ 2)
def Rap (a : (Fin d → ℤ) → ℂ) : Prop := ∀ N : ℕ, ∃ C, ∀ m, wt m ^ N * ‖a m‖ ≤ C
theorem wt_pos (m : Fin d → ℤ) : 0 < wt m := Finset.prod_pos fun _ _ => by positivity
theorem le_wt (m : Fin d → ℤ) (i) : |(m i : ℝ)| ≤ wt m := by
  rw [wt, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le)
    le_rfl fun _ _ => le_add_of_nonneg_right (sq_nonneg _)))
  nlinarith [sq_abs (m i : ℝ), sq_nonneg (|(m i : ℝ)| - 1)]
theorem fourierCoeff_rapidDecay (F : SmoothPeriodicFunctions d) : Rap (co · F) := fun N => by
  let p : ((Fin d → ℤ) → ℂ) → Prop := fun a => ∀ F : SmoothPeriodicFunctions d, ∃ G, ∀ m, co m G = a m * co m F
  have mul : ∀ a b, p a → p b → p (a * b) := fun a b u v F => by
    obtain ⟨G, hG⟩ := v F
    obtain ⟨H, hH⟩ := u G
    exact ⟨H, fun m => by rw [hH, hG, Pi.mul_apply, mul_assoc]⟩
  have one : p 1 := fun F => ⟨F, fun m => (one_mul _).symm⟩
  have w := Finset.prod_induction (s := Finset.univ) (fun i (m : Fin d → ℤ) => 1 + (m i : ℂ) ^ 2) p mul one fun i _ F =>
    ⟨F + ((2 * Real.pi * I) ^ 2 : ℂ)⁻¹ • dd (Pi.single i 1) (dd (Pi.single i 1) F), fun m => by
      have : lam m (Pi.single i 1) = 2 * Real.pi * I * m i := by rw [lam_ap]; simp [Pi.single_apply, apply_ite]
      have := two_pi_I_ne_zero
      simp only [map_add, map_smul, fourierCoeff_directionalDeriv, smul_eq_mul, *]
      generalize (2 * Real.pi * I : ℂ) = c at *
      field_simp⟩
  obtain ⟨G, hG⟩ := Finset.prod_induction (s := Finset.range N) (fun _ => _) p mul one (fun _ _ => w) F
  refine ⟨_, fun m => (le_of_eq ?_).trans (co_le m G)⟩
  have : (wt m : ℂ) = ∏ i, (1 + (m i : ℂ) ^ 2) := by simp [wt]
  rw [hG, Finset.prod_const, Finset.card_range, Pi.pow_apply, Finset.prod_apply, ← this, norm_mul, norm_pow, norm_real,
    Real.norm_of_nonneg (wt_pos m).le]

end MumfordTateTateForms.LG.LevelRing.J
