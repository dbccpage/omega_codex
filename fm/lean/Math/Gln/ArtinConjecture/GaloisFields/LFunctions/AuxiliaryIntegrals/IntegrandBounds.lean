import Gln.ArtinConjecture.GaloisFields.LFunctions.AuxiliaryIntegrals.ContourBounds
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Aux
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {c : Consts} {W : TowerWithFamilies B}

def lineConfiguration₂ (W : TowerWithFamilies B) (i : W.Fam) {k : ℕ} (π : Fin k → B.Form) (t : Fin k → ℝ) : List (Ptc B) :=
  List.ofFn fun a => (π a, (W.ι i : ℂ) + t a * I)

theorem onC_cfl (i : W.Fam) {k : ℕ} (π : Fin k → B.Form) (hπ : ∀ a, W.Pool c i (π a)) (t : Fin k → ℝ) :
    OnC W c i (lineConfiguration₂ W i π t) := by
  intro ξ hξ
  obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).1 hξ
  exact ⟨hπ a, by simp⟩

theorem length_cfl (i : W.Fam) {k : ℕ} (π : Fin k → B.Form) (t : Fin k → ℝ) : (lineConfiguration₂ W i π t).length = k :=
  List.length_ofFn

section
variable (hMo : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) (i : W.Fam) (hι : 0 < W.ι i) (hιϑ : W.ι i ≤ c.ϑ / 2)
include hMo ax hι

theorem J2 {cf : List (Ptc B)} (hcf : OnC W c i cf) {n : ℕ} (hn : cf.length ≤ n) {u : ℂ} (hu : 2 * W.ι i ≤ u.re)
    (p : B.P) : ‖sh (W.J cf) u p‖ ≤ n * (PoolNormSum ax i p * (nm p : ℝ) ^ (-W.ι i)) := by
  refine (Jsh_bd hMo ax i hι.le u p cf hcf).trans ?_
  have h1 := one_le_nm_cast hMo ax p
  refine mul_le_mul (by exact_mod_cast hn) (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (contourMajorant_nonneg ax i p)) (by
      have := contourMajorant_nonneg ax i p; positivity) (by positivity)

include hιϑ in
theorem norm_shift_J_le_rpow {Cb : ℝ} (hCb0 : 0 ≤ Cb) (hCb : ∀ p, PoolNormSum ax i p ≤ Cb * (nm p : ℝ) ^ (-c.ϑ))
    {cf : List (Ptc B)} (hcf : OnC W c i cf) {n : ℕ} (hn : cf.length ≤ n) {u : ℂ} (hu : 0 ≤ u.re) (p : B.P) :
    ‖sh (W.J cf) u p‖ ≤ n * Cb * (nm p : ℝ) ^ (-c.ϑ / 2) := by
  refine (Jsh_bd hMo ax i hι.le u p cf hcf).trans ?_
  have h1 := one_le_nm_cast hMo ax p
  have hn0 : (0 : ℝ) < nm p := by linarith
  have e1 : (nm p : ℝ) ^ (W.ι i - u.re) ≤ (nm p : ℝ) ^ (W.ι i) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have e2 : (nm p : ℝ) ^ (-c.ϑ) * (nm p : ℝ) ^ (W.ι i) ≤ (nm p : ℝ) ^ (-c.ϑ / 2) := by
    rw [← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have e3 : PoolNormSum ax i p * (nm p : ℝ) ^ (W.ι i - u.re) ≤ Cb * (nm p : ℝ) ^ (-c.ϑ / 2) :=
    calc PoolNormSum ax i p * (nm p : ℝ) ^ (W.ι i - u.re) ≤ (Cb * (nm p : ℝ) ^ (-c.ϑ)) * (nm p : ℝ) ^ (W.ι i) :=
          mul_le_mul (hCb p) e1 (by positivity) (by positivity)
      _ ≤ Cb * (nm p : ℝ) ^ (-c.ϑ / 2) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left e2 hCb0
  calc (cf.length : ℝ) * (PoolNormSum ax i p * (nm p : ℝ) ^ (W.ι i - u.re)) ≤ n * (Cb * (nm p : ℝ) ^ (-c.ϑ / 2)) :=
        mul_le_mul (by exact_mod_cast hn) e3 (by have := contourMajorant_nonneg ax i p; positivity) (by positivity)
    _ = _ := by ring

theorem norm_shift_J_mul_le {cf : List (Ptc B)} (hcf : OnC W c i cf) {n : ℕ} (hn : cf.length ≤ n) {u : ℂ}
    (hu : u.re = 4 * W.ι i) (Θ : B.P → ℂ) (p : B.P) :
    ‖sh (W.J cf) u p * Θ (bar p)‖ ≤
      n * (PoolNormSum ax i p * (nm p : ℝ) ^ (-W.ι i)) * ‖sh Θ (3 * W.ι i / 2 : ℝ) (bar p)‖ := by
  have h1 := one_le_nm_cast hMo ax p
  have hn0 : (0 : ℝ) < nm p := by linarith
  have hb : nm (bar p) = nm p := ((hMo B.toPlaces ax.pl).1 p).2.1
  have hJ := J2 hMo ax i hι hcf hn (u := u - (3 * W.ι i / 2 : ℝ)) (by simp [hu]; linarith) p
  have e : ‖sh (W.J cf) u p * Θ (bar p)‖ =
      ‖sh (W.J cf) (u - (3 * W.ι i / 2 : ℝ)) p‖ * ‖sh Θ (3 * W.ι i / 2 : ℝ) (bar p)‖ := by
    rw [norm_mul, sh_norm hMo ax, sh_norm hMo ax, sh_norm hMo ax, hb]
    have : (nm p : ℝ) ^ (-u.re) = (nm p : ℝ) ^ (-(u - (3 * W.ι i / 2 : ℝ)).re) * (nm p : ℝ) ^ (-(3 * W.ι i / 2 : ℝ)) := by
      rw [← Real.rpow_add hn0]; congr 1; simp; ring
    rw [Complex.ofReal_re, this]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hJ (norm_nonneg _)

theorem summable_poolNormSum_mul_norm_shift (Θ : B.P → ℂ) (hΘs : Summable fun p => ‖sh Θ (3 * W.ι i / 2 : ℝ) p‖ ^ 2) (n : ℕ) :
    Summable fun p => n * (PoolNormSum ax i p * (nm p : ℝ) ^ (-W.ι i)) * ‖sh Θ (3 * W.ι i / 2 : ℝ) (bar p)‖ := by
  have h := ((hMo B.toPlaces ax.pl).2.2.2.2.2.2.1 (fun p => ((PoolNormSum ax i p * (nm p : ℝ) ^ (-W.ι i) : ℝ) : ℂ))
    (sh Θ (3 * W.ι i / 2 : ℝ)) ?_ hΘs).1
  · refine (h.mul_left (n : ℝ)).congr fun p => ?_
    have h0 : 0 ≤ PoolNormSum ax i p * (nm p : ℝ) ^ (-W.ι i) := by have := contourMajorant_nonneg ax i p; positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    ring
  · refine (summable_contourMajorant_sq hMo ax i hι).congr fun p => ?_
    have h0 : 0 ≤ PoolNormSum ax i p * (nm p : ℝ) ^ (-W.ι i) := by have := contourMajorant_nonneg ax i p; positivity
    rw [Complex.norm_real, Real.norm_of_nonneg h0]

theorem norm_pr_shift_le {cf : List (Ptc B)} (hcf : OnC W c i cf) {n : ℕ} (hn : cf.length ≤ n) {u : ℂ}
    (hu : u.re = 4 * W.ι i) (Θ : B.P → ℂ) (hΘs : Summable fun p => ‖sh Θ (3 * W.ι i / 2 : ℝ) p‖ ^ 2) :
    ‖pr (sh (W.J cf) u) Θ‖ ≤
      ∑' p, n * (PoolNormSum ax i p * (nm p : ℝ) ^ (-W.ι i)) * ‖sh Θ (3 * W.ι i / 2 : ℝ) (bar p)‖ := by
  have hs := summable_poolNormSum_mul_norm_shift hMo ax i hι Θ hΘs n
  have hb := norm_shift_J_mul_le hMo ax i hι hcf hn hu Θ
  have hn : Summable fun p => ‖sh (W.J cf) u p * Θ (bar p)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs
  exact (norm_tsum_le_tsum_norm hn).trans (Summable.tsum_le_tsum hb hn hs)

theorem D_bd {cf : List (Ptc B)} (hcf : OnC W c i cf) {n : ℕ} (hn : cf.length ≤ n) {u : ℂ}
    (hu : u.re = 4 * W.ι i) (Θ : B.P → ℂ) (hΘs : Summable fun p => ‖sh Θ (3 * W.ι i / 2 : ℝ) p‖ ^ 2) :
    ‖D (sh (W.J cf) u) Θ‖ ≤
      Real.exp (∑' p, n * (PoolNormSum ax i p * (nm p : ℝ) ^ (-W.ι i)) * ‖sh Θ (3 * W.ι i / 2 : ℝ) (bar p)‖) := by
  rw [D, Complex.norm_exp]
  exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (norm_pr_shift_le hMo ax i hι hcf hn hu Θ hΘs))

end

end ArtinGaloisProofs.A6Aux
