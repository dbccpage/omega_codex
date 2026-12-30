import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.BlockBound
set_option autoImplicit false
open MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open ArtinGalois.AW ArtinGalois.AW.Places

set_option maxHeartbeats 800000 in
theorem hi_summable {B : Base} (hB : B.toPlaces.HasBoundedNormMultiplicity) (θ : ℝ) (hθ : 0 < θ) (M : ℕ) (hM : 2 < θ * (M + 1)) :
    Summable (fun p : B.P => if M < deg p then ((nm p : ℕ) : ℝ) ^ (-θ) else 0) := by
  set x := θ * (M + 1) / 2 with hxdef
  have hx : 1 < x := by rw [hxdef]; linarith
  have hmono := (ArtinGalois.MeanValueTheory.basicEstimates_holds).1.1 B.toPlaces hB
  have hS := hmono.2.2.1 x hx
  let e1 : B.V → B.P := fun v => ⟨(v, false, 1), fun h => absurd h Bool.false_ne_true⟩
  have he1 : Function.Injective e1 := fun v w h => by
    have := congrArg (fun p : B.P => p.1.1) h
    exact this
  have hg : Summable fun v : B.V => ((B.q v : ℕ) : ℝ) ^ (-x) := by
    have := hS.comp_injective he1
    refine this.congr fun v => ?_
    simp only [Function.comp, e1, nm, pl, deg, PNat.one_coe, pow_one]
  have hr : (2 : ℝ) ^ (-(θ / 2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(θ / 2)) := Real.rpow_nonneg (by norm_num) _
  have hh : Summable fun m : ℕ+ => ((2 : ℝ) ^ (-(θ / 2))) ^ (m : ℕ) :=
    (summable_geometric_of_lt_one hr0 hr).comp_injective PNat.coe_injective
  have hh2 : Summable fun y : Bool × ℕ+ => (1 : ℝ) * ((2 : ℝ) ^ (-(θ / 2))) ^ (y.2 : ℕ) :=
    (Summable.of_finite : Summable fun _ : Bool => (1 : ℝ)).mul_of_nonneg hh
      (fun _ => zero_le_one) (fun _ => by positivity)
  have hprod : Summable fun y : B.V × (Bool × ℕ+) =>
      ((B.q y.1 : ℕ) : ℝ) ^ (-x) * ((1 : ℝ) * ((2 : ℝ) ^ (-(θ / 2))) ^ (y.2.2 : ℕ)) :=
    hg.mul_of_nonneg hh2 (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity) (fun p => ?_)
    (hprod.comp_injective Subtype.val_injective)
  simp only [Function.comp, one_mul]
  split_ifs with hm
  · have hq2 : (2 : ℝ) ≤ ((B.q p.1.1 : ℕ) : ℝ) := by exact_mod_cast hB.1 p.1.1
    have hq0 : (0 : ℝ) < ((B.q p.1.1 : ℕ) : ℝ) := by linarith
    set m : ℕ := (p.1.2.2 : ℕ) with hmdef
    have hmM : (M : ℝ) + 1 ≤ m := by exact_mod_cast hm
    have hnm : ((nm p : ℕ) : ℝ) = ((B.q p.1.1 : ℕ) : ℝ) ^ m := by
      simp only [nm, pl, deg]; push_cast; rfl
    set q : ℝ := ((B.q p.1.1 : ℕ) : ℝ) with hqdef
    have hxm : x ≤ θ * m / 2 := by rw [hxdef]; nlinarith
    have hL : (q ^ m) ^ (-θ) = q ^ (-x) * q ^ (-(θ * m - x)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]; congr 1; ring
    have h1 : q ^ (-(θ * m - x)) ≤ q ^ (-(θ * m / 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : q ^ (-(θ * m / 2)) ≤ (2 : ℝ) ^ (-(θ * m / 2)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hq2 (by have : (0:ℝ) ≤ m := by positivity
                                                        nlinarith)
    have h3 : ((2 : ℝ) ^ (-(θ / 2))) ^ m = (2 : ℝ) ^ (-(θ * m / 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [hnm, hL, h3]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_nonneg hq0.le _)
  · positivity


theorem cs_weighted {ι : Type} (s : Finset ι) (g : ι → ℂ) (w : ι → ℝ) (hw : ∀ j ∈ s, 0 < w j) :
    ‖∑ j ∈ s, g j‖ ^ 2 ≤ (∑ j ∈ s, 1 / w j) * ∑ j ∈ s, w j * ‖g j‖ ^ 2 := by
  have h1 : ‖∑ j ∈ s, g j‖ ≤ ∑ j ∈ s, (1 / Real.sqrt (w j)) * (Real.sqrt (w j) * ‖g j‖) := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_))
    have : 0 < Real.sqrt (w j) := Real.sqrt_pos.2 (hw j hj)
    field_simp
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => 1 / Real.sqrt (w j)) (fun j => Real.sqrt (w j) * ‖g j‖)
  have e1 : ∀ j ∈ s, (1 / Real.sqrt (w j)) ^ 2 = 1 / w j := fun j hj => by
    rw [div_pow, one_pow, Real.sq_sqrt (hw j hj).le]
  have e2 : ∀ j ∈ s, (Real.sqrt (w j) * ‖g j‖) ^ 2 = w j * ‖g j‖ ^ 2 := fun j hj => by
    rw [mul_pow, Real.sq_sqrt (hw j hj).le]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2] at h2
  have h0 : 0 ≤ ‖∑ j ∈ s, g j‖ := norm_nonneg _
  calc ‖∑ j ∈ s, g j‖ ^ 2 ≤ (∑ j ∈ s, (1 / Real.sqrt (w j)) * (Real.sqrt (w j) * ‖g j‖)) ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := h2

theorem sq_add_le (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have := norm_add_le x y
  nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (x + y), sq_nonneg (‖x‖ - ‖y‖)]

theorem geom_bound (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (J : ℕ) : ∑ j ∈ Finset.range J, r ^ j ≤ 1 / (1 - r) := by
  rw [one_div, ← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ (fun _ _ => pow_nonneg h0 _)

end ArtinGaloisProofs.TraceWeightEstimate
