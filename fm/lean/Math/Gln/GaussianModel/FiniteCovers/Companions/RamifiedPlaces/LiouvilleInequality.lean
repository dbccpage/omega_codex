import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Crossing.Main

namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Ramified
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter MeasureTheory Set Real
open GaussianFoundations.Integers (placesOver locDist)

variable {L : Lin} [World L] {y z : L.SubspaceFlag} {B s H Δ : ℝ}

theorem d2_le_dist (b : 1 ≤ B) (p : 0 < s) (hy : y.MomentLE B) (hz : z.MomentLE B) : d2 y z ≤ 3 * s + B / s ^ 2 * dist y z := by
  have pR : 0 < B / s := by positivity
  have tail {y : L.SubspaceFlag} (h : y.MomentLE B) : d2 (RampLaws.clip y (B / s)) y ≤ s := (RampLaws.l2Dist_truncation_le _ pR).trans <| sqrt_le_iff.2 ⟨p.le,
    Boxes.sqTail_le (le_trans h (ENNReal.ofReal_le_ofReal (by field_simp; exact b))) (by positivity) (sq_nonneg s)⟩
  have mid : d2 (RampLaws.clip y (B / s)) (RampLaws.clip z (B / s)) ≤ s + B / s ^ 2 * dist y z := le_of_sq_le_sq (by
    grw [d2_sq_le_dist (RampLaws.lawSupportedIn_clip₂ _ pR) (RampLaws.lawSupportedIn_clip₂ _ pR), sub_neg_eq_add, RampLaws.dist_truncation_le₃, ← four_mul_le_sq_add]
    field_simp; linarith [dist_nonneg (x := y) (y := z)]) (by positivity)
  linarith [tail hy, tail hz, d2_triangle y (RampLaws.clip y (B / s)) z, d2_triangle (RampLaws.clip y (B / s)) (RampLaws.clip z (B / s)) z, d2_comm y (RampLaws.clip y (B / s))]

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

theorem integral_loss_le (p) (d : 0 < Δ) (n : 0 ≤ H) (hy : y.height ≤ .ofReal H) (hz : z.height ≤ .ofReal H) :
    ∫ v, dist y z - flagDist v (Δ * D.ord p v) y z ∂placesOver D p ≤ 4 * H / Δ := by
  let g (v : L.Place) (t : ℝ) := dist (y t) (z t) - locDist v (Δ * D.ord p v) (y t) (z t)
  have pos (v t) : 0 ≤ g v t := sub_nonneg.2 (Integers.locDist_le ..)
  have m : Measurable fun x : L.Place × ℝ => locDist x.1 (Δ * D.ord p x.1) (y x.2) (z x.2) := measurable_locDist_step y z measurable_fst (by fun_prop) measurable_snd
  have e (v) : ENNReal.ofReal (dist y z - flagDist v (Δ * D.ord p v) y z) = ∫⁻ t, .ofReal (g v t) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (f := g v) ((integrates_dist y z).1.sub (integrable_locDist_step ..)) (.of_forall (pos v)),
      integral_sub (integrates_dist y z).1 (integrable_locDist_step ..), (integrates_dist y z).2]; rfl
  have one (t) : ∫⁻ v, .ofReal (g v t) ∂placesOver D p ≤ .ofReal (2 / Δ) * (extendedHeight (y t) + extendedHeight (z t)) := by
    by_cases f : extendedHeight (y t) + extendedHeight (z t) = ⊤
    · rw [f, ENNReal.mul_top (by positivity)]; exact le_top
    obtain ⟨a, b⟩ := (ENNReal.add_ne_top.1 f).imp eheight_ne_top.1 eheight_ne_top.1
    rw [← ofReal_integral_eq_lintegral_ofReal (f := (g · t)) (.of_bound (measurable_const.sub (m.comp measurable_prodMk_right)).aestronglyMeasurable (dist (y t) (z t))
      (.of_forall fun v => (abs_of_nonneg (pos v t)).trans_le (sub_le_self _ (Integers.locDist_nonneg ..)))) (.of_forall (pos · t)), eht_eq_ofReal_of_finiteHeight a, eht_eq_ofReal_of_finiteHeight b,
      ← ENNReal.ofReal_add (ht_nonneg a) (ht_nonneg b), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (((cost_lengthBound_locDist a b).integral_le D p d).trans_eq (by ring))
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sub_nonneg.2 (flagDist_le_dist ..)) (Measurable.aestronglyMeasurable (by fun_prop))]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [lintegral_congr e, lintegral_lintegral_swap ((integrates_dist y z).1.aemeasurable.comp_snd.sub m.aemeasurable).ennreal_ofReal]
  refine (lintegral_mono one).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (measurable_extendedHeight _)]
  refine (mul_le_mul_right (add_le_add hy hz) _).trans_eq ?_
  rw [← ENNReal.ofReal_add n n, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

theorem height_avg_le [Averaging L] {Z : Flow} (T : Frobenius D Z) {m : Z → L.SubspaceFlag} {ρ} (h : IsMarking B ρ m) (b : 2 ≤ B) (r : 0 ≤ ρ) (t z) :
    (T.avg m t z).height ≤ .ofReal (exp (Z.pos z - t) * (B * (8 * ρ + 4)) ^ 2 / 4) := by
  have small (ζ) : ‖m ζ‖ ≤ B := le_of_sq_le_sq ((Averages.sq_norm_le (h.moment ζ)).trans (by rw [max_eq_left (by positivity)]; nlinarith)) (by positivity)
  have := (Flag.norm_nonneg _).trans (T.norm_avg_le h.marked t z)
  grw [T.height_avg_le h.marked, T.total_le (B := B) (fun ζ => (abs_of_nonneg (Flag.norm_nonneg _)).trans_le (small ζ)) r
    fun ζ n => h.support fun e => n (by simp [e])]

end FiniteCoverTheory.FrobeniusIntegralMatrices.Ramified
