import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.LatticePushforward
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.OrbitSums.LatticeOrbitBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.HomomorphismsFromGenerators

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def dv (n : ℕ) (a : ℤ_[p]) : ℤ_[p] := by
  classical
  exact if h : ‖a‖ ≤ (p : ℝ) ^ (-(n : ℤ)) then
    Classical.choose (Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow a n).mp h))
  else 0

theorem eq_pow_mul_dv_of_norm_le {n : ℕ} {a : ℤ_[p]} (h : ‖a‖ ≤ (p : ℝ) ^ (-(n : ℤ))) :
    a = (p : ℤ_[p]) ^ n * dv p n a := by
  unfold dv
  rw [dif_pos h]
  exact Classical.choose_spec
    (Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow a n).mp h))

theorem prime_pow_mul_left_cancel {n : ℕ} {b b' : ℤ_[p]} (h : (p : ℤ_[p]) ^ n * b = (p : ℤ_[p]) ^ n * b') :
    b = b' := by
  have hp : (p : ℤ_[p]) ^ n ≠ 0 :=
    pow_ne_zero n (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  exact mul_left_cancel₀ hp h

theorem dv_eq_of_eq_pow_mul {n : ℕ} {a b : ℤ_[p]} (h : a = (p : ℤ_[p]) ^ n * b) : dv p n a = b := by
  have ha : ‖a‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    rw [h, norm_mul, PadicInt.norm_p_pow]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
  exact prime_pow_mul_left_cancel p ((eq_pow_mul_dv_of_norm_le p ha).symm.trans h)

theorem norm_dv_sub_dv {n : ℕ} {a b : ℤ_[p]} (ha : ‖a‖ ≤ (p : ℝ) ^ (-(n : ℤ)))
    (hb : ‖b‖ ≤ (p : ℝ) ^ (-(n : ℤ))) : ‖dv p n a - dv p n b‖ = (p : ℝ) ^ n * ‖a - b‖ := by
  have h1 : a - b = (p : ℤ_[p]) ^ n * (dv p n a - dv p n b) := by
    rw [mul_sub, ← eq_pow_mul_dv_of_norm_le p ha, ← eq_pow_mul_dv_of_norm_le p hb]
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [h1, norm_mul, PadicInt.norm_p_pow, ← mul_assoc, zpow_neg, zpow_natCast,
    mul_inv_cancel₀ (pow_pos hp n).ne', one_mul]

theorem continuousOn_dv (n : ℕ) :
    ContinuousOn (dv p n) {a : ℤ_[p] | ‖a‖ ≤ (p : ℝ) ^ (-(n : ℤ))} := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨ε / (p : ℝ) ^ n, div_pos hε (pow_pos hp n), fun a ha hab => ?_⟩
  rw [dist_eq_norm] at hab ⊢
  rw [norm_dv_sub_dv p ha hb]
  have hpn : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp n
  calc (p : ℝ) ^ n * ‖a - b‖ < (p : ℝ) ^ n * (ε / (p : ℝ) ^ n) :=
        mul_lt_mul_of_pos_left hab hpn
    _ = ε := by field_simp

theorem mass_eq_zero_of_level_one_cells {ι : Type} [Fintype ι] (μ : Dist p (Lat p ι))
    (g0 : LocallyConstant (Lat p ι) ℂ_[p]) (S : Set (Lat p ι)) (hg0 : IsInd p g0 S)
    (h : ∀ x g, IsInd p g (S ∩ cell p 1 x) → μ g = 0) : μ g0 = 0 := by
  classical
  have := orb_neZero p 1
  let ind : (ι → ZMod (p ^ 1)) → LocallyConstant (Lat p ι) ℂ_[p] := fun a =>
    LocallyConstant.charFn ℂ_[p] (orb_cell_clopen p 1 (orb_lift p 1 a))
  have hind : ∀ a, IsInd p (ind a) (cell p 1 (orb_lift p 1 a)) := fun a y => by
    simp only [ind, LocallyConstant.coe_charFn, Set.indicator_apply]
    constructor
    · intro hy; rw [if_pos hy]; rfl
    · intro hy; rw [if_neg hy]
  have hdec : g0 = ∑ a, g0 * ind a := by
    have hcoe : ((∑ a, g0 * ind a : LocallyConstant (Lat p ι) ℂ_[p]) : Lat p ι → ℂ_[p]) =
        ∑ a, ((g0 * ind a : LocallyConstant (Lat p ι) ℂ_[p]) : Lat p ι → ℂ_[p]) :=
      map_sum (LocallyConstant.coeFnAddMonoidHom (X := Lat p ι) (Y := ℂ_[p])) _ _
    ext y
    rw [hcoe, Finset.sum_apply]
    simp only [LocallyConstant.coe_mul, Pi.mul_apply]
    rw [← Finset.mul_sum]
    have : ∑ a, ind a y = 1 := by
      rw [Finset.sum_eq_single (orb_red p 1 y)]
      · rw [orb_ind_val p 1 _ _ (hind _), if_pos rfl]
      · intro a _ ha
        rw [orb_ind_val p 1 _ _ (hind _), if_neg (Ne.symm ha)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [this, mul_one]
  rw [hdec, map_sum]
  refine Finset.sum_eq_zero fun a _ => h (orb_lift p 1 a) _ fun y => ?_
  simp only [LocallyConstant.coe_mul, Pi.mul_apply]
  constructor
  · rintro ⟨h1, h2⟩; rw [(hg0 y).1 h1, (hind a y).1 h2, mul_one]
  · intro hy
    by_cases h1 : y ∈ S
    · rw [(hind a y).2 (fun h2 => hy ⟨h1, h2⟩), mul_zero]
    · rw [(hg0 y).2 h1, zero_mul]

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
