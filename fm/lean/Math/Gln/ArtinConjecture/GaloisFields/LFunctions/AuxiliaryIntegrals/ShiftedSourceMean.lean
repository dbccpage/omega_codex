import Gln.ArtinConjecture.GaloisFields.LFunctions.AuxiliaryIntegrals.IntegrandBounds
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Aux
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {c : Consts} {W : TowerWithFamilies B}

section
variable (hMo : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) (i : W.Fam) (hι : 0 < W.ι i) (hιϑ : W.ι i ≤ c.ϑ / 2)
  {Θ : B.P → ℂ} {M : ℝ} (hΘ : ∀ p, ‖Θ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2))
  (hΘs : Summable fun p => ‖sh Θ (3 * W.ι i / 2 : ℝ) p‖ ^ 2)
  {Cb : ℝ} (hCb0 : 0 ≤ Cb) (hCb : ∀ p, PoolNormSum ax i p ≤ Cb * (nm p : ℝ) ^ (-c.ϑ))
include hMo ax hι

theorem th_pt {cf : List (Ptc B)} (hcf : OnC W c i cf) {n : ℕ} (hn : cf.length ≤ n) {u : ℂ}
    (hu : u.re = 4 * W.ι i) (p : B.P) :
    ‖sh (Θ + sh (W.J cf) u) (3 * W.ι i / 2 : ℝ) p‖ ≤
      ‖sh Θ (3 * W.ι i / 2 : ℝ) p‖ + n * (PoolNormSum ax i p * (nm p : ℝ) ^ (-W.ι i)) := by
  have h1 := one_le_nm_cast hMo ax p
  have hn0 : (0 : ℝ) < nm p := by linarith
  have hJ := J2 hMo ax i hι hcf hn (u := u + (3 * W.ι i / 2 : ℝ)) (by simp [hu]; linarith) p
  have e : ‖sh (W.J cf) u p‖ * (nm p : ℝ) ^ (-(3 * W.ι i / 2)) = ‖sh (W.J cf) (u + (3 * W.ι i / 2 : ℝ)) p‖ := by
    rw [sh_norm hMo ax, sh_norm hMo ax, mul_assoc, ← Real.rpow_add hn0]
    congr 2
    simp
    ring
  rw [sh_norm hMo ax, sh_norm hMo ax, Pi.add_apply, Complex.ofReal_re]
  calc ‖Θ p + sh (W.J cf) u p‖ * (nm p : ℝ) ^ (-(3 * W.ι i / 2))
      ≤ (‖Θ p‖ + ‖sh (W.J cf) u p‖) * (nm p : ℝ) ^ (-(3 * W.ι i / 2)) :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)
    _ = ‖Θ p‖ * (nm p : ℝ) ^ (-(3 * W.ι i / 2)) + ‖sh (W.J cf) (u + (3 * W.ι i / 2 : ℝ)) p‖ := by rw [← e]; ring
    _ ≤ _ := by linarith

include hΘs in
theorem th_sq (n : ℕ) : Summable fun p =>
    (‖sh Θ (3 * W.ι i / 2 : ℝ) p‖ + n * (PoolNormSum ax i p * (nm p : ℝ) ^ (-W.ι i))) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_)
    ((hΘs.mul_left 2).add ((summable_contourMajorant_sq hMo ax i hι).mul_left (2 * (n : ℝ) ^ 2)))
  nlinarith [sq_nonneg (‖sh Θ (3 * W.ι i / 2 : ℝ) p‖ - n * (PoolNormSum ax i p * (nm p : ℝ) ^ (-W.ι i)))]

include hΘs in
theorem summable_shiftedSource_norm_sq {cf : List (Ptc B)} (hcf : OnC W c i cf) {n : ℕ} (hn : cf.length ≤ n) {u : ℂ}
    (hu : u.re = 4 * W.ι i) : Summable fun p => ‖sh (Θ + sh (W.J cf) u) (3 * W.ι i / 2 : ℝ) p‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun p => pow_le_pow_left₀ (norm_nonneg _) (th_pt hMo ax i hι hcf hn hu p) 2) (th_sq hMo ax i hι hΘs n)

include hιϑ hΘ hCb0 hCb in
theorem th_ball {cf : List (Ptc B)} (hcf : OnC W c i cf) {n : ℕ} (hn : cf.length ≤ n) {u : ℂ}
    (hu : 0 ≤ u.re) (p : B.P) : ‖(Θ + sh (W.J cf) u) p‖ ≤ (M + n * Cb) * (nm p : ℝ) ^ (-c.ϑ / 2) := by
  have := norm_shift_J_le_rpow hMo ax i hι hιϑ hCb0 hCb hcf hn hu p
  rw [Pi.add_apply, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hΘ p) this)

include hιϑ hΘ hΘs hCb0 hCb in
theorem mean_bd (n : ℕ) {l : ℝ} (hl : 1 ≤ l) {g : W.K → ℂ} (hg : g ∈ W.LenK i l) :
    ∃ Cm : ℝ, ∀ cf, OnC W c i cf → cf.length ≤ n → ∀ u : ℂ, u.re = 4 * W.ι i →
      ‖W.placewiseMean i g (Θ + sh (W.J cf) u)‖ ≤ Cm := by
  obtain ⟨K, hK⟩ := ax.a3.l32 (M + n * Cb)
  obtain ⟨-, hKl⟩ := hK i
  refine ⟨|K| * W.integralLpNorm 2 g * l ^ (3 * W.ι i / 2) * Real.exp ((∑' p,
    (‖sh Θ (3 * W.ι i / 2 : ℝ) p‖ + n * (PoolNormSum ax i p * (nm p : ℝ) ^ (-W.ι i))) ^ 2) / 2), fun cf hcf hn u hu => ?_⟩
  have hs := summable_shiftedSource_norm_sq hMo ax i hι hΘs hcf hn hu
  have hnsq : nsq (sh (Θ + sh (W.J cf) u) (3 * W.ι i / 2 : ℝ)) ≤ ∑' p,
      (‖sh Θ (3 * W.ι i / 2 : ℝ) p‖ + n * (PoolNormSum ax i p * (nm p : ℝ) ^ (-W.ι i))) ^ 2 :=
    Summable.tsum_le_tsum (fun p => pow_le_pow_left₀ (norm_nonneg _) (th_pt hMo ax i hι hcf hn hu p) 2) hs
      (th_sq hMo ax i hι hΘs n)
  have h := (hKl l hl g hg).2 (Θ + sh (W.J cf) u) (th_ball hMo ax i hι hιϑ hΘ hCb0 hCb hcf hn (by linarith) )
    (3 * W.ι i / 2) (by positivity) hs
  have hN : 0 ≤ W.integralLpNorm 2 g := by
    unfold TowerWithFamilies.integralLpNorm
    exact Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  have hl' : 0 ≤ l ^ (3 * W.ι i / 2) := by positivity
  refine h.trans ?_
  calc K * W.integralLpNorm 2 g * l ^ (3 * W.ι i / 2) * Real.exp (nsq (sh (Θ + sh (W.J cf) u) (3 * W.ι i / 2 : ℝ)) / 2)
      ≤ |K| * W.integralLpNorm 2 g * l ^ (3 * W.ι i / 2) * Real.exp (nsq (sh (Θ + sh (W.J cf) u) (3 * W.ι i / 2 : ℝ)) / 2) := by
        gcongr
        exact le_abs_self K
    _ ≤ _ := by gcongr

end

end ArtinGaloisProofs.A6Aux
