import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.Defs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

section
open MeasureTheory

noncomputable local instance unitAddCircle_measureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance unitAddCircle_isAddHaarMeasure : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance unitAddCircle_isProbabilityMeasure : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def unitTorusProjection (x : Fin n → ℝ) : UnitAddTorus (Fin n) := fun i => (x i : UnitAddCircle)

theorem isOpenQuotientMap_unitTorusProjection : IsOpenQuotientMap (unitTorusProjection (n := n)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

theorem norm_integral_le_of_line_integral_le (f : C(UnitAddTorus (Fin n), ℂ)) (s : Fin n → ℝ) {C : ℝ}
    (h : ∀ x : Fin n → ℝ, ‖∫ t in (0 : ℝ)..1, f (unitTorusProjection (x + t • s))‖ ≤ C) : ‖∫ y, f y‖ ≤ C := by
  have hc : Continuous (Function.uncurry fun (y : UnitAddTorus (Fin n)) (t : ℝ) =>
      f (y + unitTorusProjection (t • s))) :=
    f.continuous.comp (continuous_fst.add (isOpenQuotientMap_unitTorusProjection.continuous.comp
      (continuous_snd.smul continuous_const)))
  have hi : Integrable (Function.uncurry fun (y : UnitAddTorus (Fin n)) (t : ℝ) =>
      f (y + unitTorusProjection (t • s))) (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
    Integrable.of_bound hc.aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall fun p => f.norm_coe_le_norm _)
  have e : ∫ y, f y = ∫ y, ∫ t in Set.Ioc (0 : ℝ) 1, f (y + unitTorusProjection (t • s)) := by
    rw [integral_integral_swap hi]
    simp only [integral_add_right_eq_self (fun y => f y)]
    simp
  rw [e]
  have := norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus (Fin n))))
    (f := fun y => ∫ t in Set.Ioc (0 : ℝ) 1, f (y + unitTorusProjection (t • s))) (C := C)
    (Filter.Eventually.of_forall fun y => by
      obtain ⟨x, rfl⟩ := isOpenQuotientMap_unitTorusProjection.surjective y
      have := h x
      rw [intervalIntegral.integral_of_le zero_le_one] at this
      exact this)
  simpa using this

theorem norm_integral_le_of_periodic_contour_shift {h : ℂ → ℂ} (hd : Differentiable ℂ h) (hp : ∀ w, h (1 + w) = h w) {C : ℝ}
    (hb : ∀ t : ℝ, ‖h (t - I)‖ ≤ C) : ‖∫ t in (0 : ℝ)..1, h t‖ ≤ C := by
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h 0 (1 - I)
    hd.differentiableOn
  simp [hp, ← sub_eq_add_neg, sub_eq_zero] at this
  rw [this]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun t : ℝ => h (t - I)) (C := C) fun t _ => hb t

theorem summable_prod_coordinates {u : ℤ → ℝ} (h0 : ∀ a, 0 ≤ u a) (hu : Summable u) (n : ℕ) :
    Summable fun m : Fin n → ℤ => ∏ i, u (m i) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℤ).summable_iff]
    refine (hu.mul_of_nonneg ih h0 fun m => Finset.prod_nonneg fun i _ => h0 _).congr fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

theorem mFourier_unitTorusProjection (m : Fin n → ℤ) (x : Fin n → ℝ) :
    UnitAddTorus.mFourier m (unitTorusProjection x) = exp (2 * Real.pi * I * ∑ i, (m i : ℂ) * x i) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, unitTorusProjection, fourier_coe_apply]
  rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  push_cast
  ring

theorem four_of_entire (n : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (F : (Fin n → ℂ) → ℂ) (B : ℝ),
    Differentiable ℂ F → (∀ x (l : Fin n → ℤ), F (x + zc l) = F x) →
    (∀ x, (∀ i, |(x i).im| ≤ 1) → ‖F x‖ ≤ B) → Four B c fun x => F (rc x) := by
  refine ⟨2 * Real.pi, by positivity, fun F B hF hp hB => ?_⟩
  have hrc : Continuous (rc (n := n)) := continuous_pi fun i => by unfold rc; fun_prop
  let f₀ : UnitAddTorus (Fin n) → ℂ := fun y => F (rc (Function.surjInv isOpenQuotientMap_unitTorusProjection.surjective y))
  have hf₀ : ∀ x, f₀ (unitTorusProjection x) = F (rc x) := by
    intro x
    have e := Function.surjInv_eq isOpenQuotientMap_unitTorusProjection.surjective (unitTorusProjection x)
    have : ∀ i, ∃ l : ℤ, Function.surjInv isOpenQuotientMap_unitTorusProjection.surjective (unitTorusProjection x) i = x i + l := by
      intro i
      obtain ⟨l, hl⟩ := QuotientAddGroup.eq.1 (congrFun e i).symm
      refine ⟨l, ?_⟩
      simp only [zsmul_eq_mul, mul_one] at hl
      linarith
    choose l hl using this
    rw [← hp (rc x) l]
    simp only [f₀]
    congr 1
    ext i
    simp [rc, zc, hl]
  let f : C(UnitAddTorus (Fin n), ℂ) := ⟨f₀, isOpenQuotientMap_unitTorusProjection.isQuotientMap.continuous_iff.2
    ((hF.continuous.comp hrc).congr fun x => (hf₀ x).symm)⟩
  have hf : ∀ x, f (unitTorusProjection x) = F (rc x) := hf₀
  have bd : ∀ m, ‖UnitAddTorus.mFourierCoeff f m‖
      ≤ B * Real.exp (-(2 * Real.pi) * ∑ i, |(m i : ℝ)|) := by
    intro m
    refine norm_integral_le_of_line_integral_le (UnitAddTorus.mFourier (-m) * f) (fun i => ((m i).sign : ℝ)) fun x => ?_
    let s : Fin n → ℤ := fun i => (m i).sign
    have hs : ∀ i, (m i : ℝ) * (s i : ℝ) = |(m i : ℝ)| := fun i => by
      have : m i * (m i).sign = |m i| := by rw [Int.mul_sign_self, Int.natCast_natAbs]
      simp only [s]
      exact_mod_cast this
    let M : ℤ := ∑ i, |m i|
    have hM : (M : ℝ) = ∑ i, |(m i : ℝ)| := by simp [M]
    let a : ℝ := ∑ i, (m i : ℝ) * x i
    have := norm_integral_le_of_periodic_contour_shift (h := fun w => exp (-(2 * Real.pi * I * (a + M * w))) * F (rc x + w • zc s))
      (by fun_prop) (fun w => by
        have e1 : rc x + (1 + w) • zc s = rc x + w • zc s + zc s := by
          rw [add_smul, one_smul]; abel
        have e2 : -(2 * Real.pi * I * (a + M * (1 + w)))
            = -(2 * Real.pi * I * (a + M * w)) + ((-M : ℤ) : ℂ) * (2 * Real.pi * I) := by
          push_cast; ring
        simp only [e1, hp, e2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one])
      (C := B * Real.exp (-(2 * Real.pi) * ∑ i, |(m i : ℝ)|)) (fun t => by
        rw [norm_mul, mul_comm, Complex.norm_exp, ← hM]
        have e : (-(2 * Real.pi * I * (a + M * (t - I))) : ℂ).re = -(2 * Real.pi) * M := by
          simp
        rw [e]
        refine mul_le_mul_of_nonneg_right (hB _ fun i => ?_) (Real.exp_pos _).le
        have : |s i| ≤ 1 := by
          rcases Int.sign_trichotomy (m i) with h | h | h <;> simp [s, h]
        simp [rc, zc]
        exact_mod_cast this)
    convert this using 2
    congr 1
    ext t
    rw [ContinuousMap.mul_apply, hf, mFourier_unitTorusProjection]
    congr 2
    · have e : ∑ i, (((-m) i : ℤ) : ℝ) * (x + t • fun i => ((m i).sign : ℝ)) i = -(a + M * t) := by
        rw [hM, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hs]
        simp [s]
        ring
      have e' := congrArg (fun r : ℝ => (r : ℂ)) e
      simp only [ofReal_sum, ofReal_mul, ofReal_intCast, ofReal_neg, ofReal_add] at e'
      rw [e']
      ring
    · ext i
      simp [rc, zc, s]
  refine ⟨UnitAddTorus.mFourierCoeff f, bd, fun x => ?_⟩
  have hu : Summable fun a : ℤ => Real.exp (-(2 * Real.pi) * |(a : ℝ)|) := by
    have : Summable fun a : ℕ => Real.exp (-(2 * Real.pi) * (a : ℝ)) := by
      have := Real.summable_exp_nat_mul_iff.2 (show -(2 * Real.pi) < 0 by
        have := Real.pi_pos; linarith)
      simpa only [mul_comm] using this
    exact Summable.of_nat_of_neg (by simpa using this) (by simpa using this)
  have sm : Summable (UnitAddTorus.mFourierCoeff f) := by
    refine Summable.of_norm_bounded
      ((summable_prod_coordinates (fun a => (Real.exp_pos _).le) hu n).mul_left B) fun m => ?_
    have := bd m
    rwa [Finset.mul_sum, Real.exp_sum] at this
  have := UnitAddTorus.hasSum_mFourier_series_apply_of_summable sm (unitTorusProjection x)
  rw [hf] at this
  simp only [mFourier_unitTorusProjection, smul_eq_mul] at this
  simpa [ee] using this

end

end MumfordTateTateForms
