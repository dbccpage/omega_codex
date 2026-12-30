import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiSeriesBounds.Exponent
set_option autoImplicit false
open Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s3a
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

section ser2
variable {B : Base} (hq : ∀ v, 2 ≤ B.q v)
include hq

theorem series_right {a : B.P → ℂ} {K θ : ℝ} (M : ℕ)
    (hM : ∀ m, {p : B.P | nm p = m}.Finite ∧ {p : B.P | nm p = m}.ncard ≤ M) (hθ : 0 < θ) (_hK0 : 0 ≤ K)
    (ha : ∀ p, ‖a p‖ ≤ K * (nm p : ℝ) ^ (-θ)) (c : ℤˣ) :
    DifferentiableOn ℂ (hh c a) {w | 1 - θ / 2 < w.re} ∧
      ∀ w : ℂ, 1 - θ / 2 ≤ w.re → ‖hh c a w‖ ≤ (K + K ^ 2) * ∑' p : B.P, (nm p : ℝ) ^ (-(1 + θ / 2)) := by
  have hZ : Summable (fun p : B.P => (nm p : ℝ) ^ (-(1 + θ / 2))) := summable_primeNorm_rpow_neg_of_ncard_le B.toPlaces M hM _ (by linarith)
  have e1 : θ + (1 - θ / 2) = 1 + θ / 2 := by ring
  have b1 : ∀ w : ℂ, 1 - θ / 2 ≤ w.re → ∀ p, ‖T1 a w p‖ ≤ K * (nm p : ℝ) ^ (-(1 + θ / 2)) := by
    intro w hw p; have := bd_T1 hq ha hw p; rwa [e1] at this
  have b2 : ∀ w : ℂ, 1 - θ / 2 ≤ w.re → ∀ p, ‖T2 a w p‖ ≤ K ^ 2 * (nm p : ℝ) ^ (-(1 + θ / 2)) := by
    intro w hw p; have := bd_T2 hq ha hw (by linarith) p; rwa [e1] at this
  have hU : IsOpen {w : ℂ | 1 - θ / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have d1 : DifferentiableOn ℂ (fun w => ∑' p, T1 a w p) {w : ℂ | 1 - θ / 2 < w.re} :=
    differentiableOn_tsum_of_summable_norm (hZ.mul_left K) (fun p => (diff_T1 hq a p).differentiableOn) hU
      (fun p w hw => b1 w (le_of_lt hw) p)
  have d2 : DifferentiableOn ℂ (fun w => ∑' p, T2 a w p) {w : ℂ | 1 - θ / 2 < w.re} :=
    differentiableOn_tsum_of_summable_norm (hZ.mul_left (K ^ 2)) (fun p => (diff_T2 hq a p).differentiableOn) hU
      (fun p w hw => b2 w (le_of_lt hw) p)
  refine ⟨(d1.const_mul _).add (d2.div_const 2), fun w hw => ?_⟩
  have n1 : ‖∑' p, T1 a w p‖ ≤ K * ∑' p : B.P, (nm p : ℝ) ^ (-(1 + θ / 2)) := by
    rw [← tsum_mul_left]; exact tsum_of_norm_bounded (hZ.mul_left K).hasSum (b1 w hw)
  have n2 : ‖∑' p, T2 a w p‖ ≤ K ^ 2 * ∑' p : B.P, (nm p : ℝ) ^ (-(1 + θ / 2)) := by
    rw [← tsum_mul_left]; exact tsum_of_norm_bounded (hZ.mul_left (K ^ 2)).hasSum (b2 w hw)
  have hS : 0 ≤ ∑' p : B.P, (nm p : ℝ) ^ (-(1 + θ / 2)) := tsum_nonneg (fun p => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  set S := ∑' p : B.P, (nm p : ℝ) ^ (-(1 + θ / 2)) with hSdef
  unfold hh
  calc ‖((c : ℤ) : ℂ) * ∑' p, T1 a w p + (∑' p, T2 a w p) / 2‖
      ≤ ‖((c : ℤ) : ℂ)‖ * ‖∑' p, T1 a w p‖ + ‖∑' p, T2 a w p‖ / 2 := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_div]; simp
    _ ≤ 1 * (K * S) + K ^ 2 * S / 2 := by
        rw [units_norm]
        have h2 := div_le_div_of_nonneg_right n2 (show (0 : ℝ) ≤ 2 by norm_num)
        linarith
    _ ≤ (K + K ^ 2) * S := by
        have h3 := mul_nonneg (sq_nonneg K) hS
        nlinarith

theorem series_fin {a b : B.P → ℂ} {K θ : ℝ} (hθ : 0 < θ) (_hK0 : 0 ≤ K)
    (ha : ∀ p, ‖a p‖ ≤ K * (nm p : ℝ) ^ (-θ)) (hb : ∀ p, ‖b p‖ ≤ K * (nm p : ℝ) ^ (-θ))
    (F : Finset B.V) (c c' : ℤˣ) :
    DifferentiableOn ℂ (FinitePlacesExponent F c c' a b) {w | -(3 * θ / 4) < w.re} ∧
      ∀ w : ℂ, -(3 * θ / 4) ≤ w.re → ‖FinitePlacesExponent F c c' a b w‖ ≤
        2 * (K + K ^ 2) * ∑' p : B.P, (if pl p ∈ F then (nm p : ℝ) ^ (-(θ / 4)) else 0) := by
  have hZ := sum_fin B.toPlaces hq F (θ / 4) (by linarith)
  have e1 : θ + -(3 * θ / 4) = θ / 4 := by ring
  have bt : ∀ w : ℂ, -(3 * θ / 4) ≤ w.re → ∀ p,
      ‖if pl p ∈ F then ((c : ℤ) : ℂ) * T1 a w p + T2 a w p / 2 - (((c' : ℤ) : ℂ) * T1 b w p + T2 b w p / 2) else 0‖
        ≤ 2 * (K + K ^ 2) * (if pl p ∈ F then (nm p : ℝ) ^ (-(θ / 4)) else 0) := by
    intro w hw p
    split_ifs with h
    · have a1 := bd_T1 hq ha hw p; have a2 := bd_T2 hq ha hw (by linarith) p
      have b1 := bd_T1 hq hb hw p; have b2 := bd_T2 hq hb hw (by linarith) p
      rw [e1] at a1 a2 b1 b2
      have hx : 0 ≤ (nm p : ℝ) ^ (-(θ / 4)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      calc _ ≤ ‖((c : ℤ) : ℂ) * T1 a w p‖ + ‖T2 a w p / 2‖ + (‖((c' : ℤ) : ℂ) * T1 b w p‖ + ‖T2 b w p / 2‖) := by
            refine (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
        _ = ‖T1 a w p‖ + ‖T2 a w p‖ / 2 + (‖T1 b w p‖ + ‖T2 b w p‖ / 2) := by
            rw [norm_mul, norm_mul, units_norm, units_norm, norm_div, norm_div]; simp
        _ ≤ 2 * (K + K ^ 2) * (nm p : ℝ) ^ (-(θ / 4)) := by nlinarith [sq_nonneg K]
    · simp
  have hU : IsOpen {w : ℂ | -(3 * θ / 4) < w.re} := isOpen_lt continuous_const Complex.continuous_re
  refine ⟨?_, fun w hw => ?_⟩
  · apply differentiableOn_tsum_of_summable_norm (hZ.mul_left _) _ hU (fun p w hw => bt w (le_of_lt hw) p)
    intro p
    split_ifs
    · exact ((((differentiable_const _).mul (diff_T1 hq a p)).add ((diff_T2 hq a p).div_const 2)).sub
        (((differentiable_const _).mul (diff_T1 hq b p)).add ((diff_T2 hq b p).div_const 2))).differentiableOn
    · exact differentiableOn_const 0
  · unfold FinitePlacesExponent
    rw [← tsum_mul_left]
    exact tsum_of_norm_bounded (hZ.mul_left _).hasSum (bt w hw)

theorem series_split {a b : B.P → ℂ} {K θ : ℝ} (M : ℕ)
    (hM : ∀ m, {p : B.P | nm p = m}.Finite ∧ {p : B.P | nm p = m}.ncard ≤ M) (hθ : 0 < θ) (_hK0 : 0 ≤ K)
    (ha : ∀ p, ‖a p‖ ≤ K * (nm p : ℝ) ^ (-θ)) (hb : ∀ p, ‖b p‖ ≤ K * (nm p : ℝ) ^ (-θ))
    (F : Finset B.V) (c c' : ℤˣ)
    (hrel : ∀ p, pl p ∉ F → ((c : ℤ) : ℂ) * mu p * a p = ((c' : ℤ) : ℂ) * mu p * b p ∧
      a p * a (bar p) = b p * b (bar p)) :
    ∀ w : ℂ, 1 < w.re → hh c a w = hh c' b w + FinitePlacesExponent F c c' a b w := by
  intro w hw
  have hZ : Summable (fun p : B.P => (nm p : ℝ) ^ (-(θ + 1))) := summable_primeNorm_rpow_neg_of_ncard_le B.toPlaces M hM _ (by linarith)
  have s1a : Summable (fun p => T1 a w p) := Summable.of_norm_bounded (hZ.mul_left K) (bd_T1 hq ha hw.le)
  have s2a : Summable (fun p => T2 a w p) := Summable.of_norm_bounded (hZ.mul_left (K ^ 2)) (bd_T2 hq ha hw.le (by linarith))
  have s1b : Summable (fun p => T1 b w p) := Summable.of_norm_bounded (hZ.mul_left K) (bd_T1 hq hb hw.le)
  have s2b : Summable (fun p => T2 b w p) := Summable.of_norm_bounded (hZ.mul_left (K ^ 2)) (bd_T2 hq hb hw.le (by linarith))
  have sX : Summable (fun p => ((c : ℤ) : ℂ) * T1 a w p + T2 a w p / 2) := (s1a.mul_left _).add (s2a.div_const 2)
  have sY : Summable (fun p => ((c' : ℤ) : ℂ) * T1 b w p + T2 b w p / 2) := (s1b.mul_left _).add (s2b.div_const 2)
  have hX : ∑' p, (((c : ℤ) : ℂ) * T1 a w p + T2 a w p / 2) = hh c a w := by
    rw [Summable.tsum_add (s1a.mul_left _) (s2a.div_const 2), tsum_mul_left, tsum_div_const]; rfl
  have hY : ∑' p, (((c' : ℤ) : ℂ) * T1 b w p + T2 b w p / 2) = hh c' b w := by
    rw [Summable.tsum_add (s1b.mul_left _) (s2b.div_const 2), tsum_mul_left, tsum_div_const]; rfl
  have hE : FinitePlacesExponent F c c' a b w = ∑' p, ((((c : ℤ) : ℂ) * T1 a w p + T2 a w p / 2) -
      (((c' : ℤ) : ℂ) * T1 b w p + T2 b w p / 2)) := by
    unfold FinitePlacesExponent
    apply tsum_congr
    intro p
    split_ifs with h
    · rfl
    · obtain ⟨r1, r2⟩ := hrel p h
      unfold T1 T2 sh
      rw [norm_conj_eq]
      linear_combination (-(((nm p : ℂ) ^ (-w)) / (Real.sqrt (deg p) : ℂ))) * r1 -
        ((nm p : ℂ) ^ (-w) * (nm p : ℂ) ^ (-w) / 2) * r2
  rw [hE, Summable.tsum_sub sX sY, hX, hY]; ring

end ser2
end ArtinGaloisProofs.a12_s3a
