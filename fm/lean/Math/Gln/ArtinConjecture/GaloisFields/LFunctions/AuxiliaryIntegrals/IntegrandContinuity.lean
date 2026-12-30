import Gln.ArtinConjecture.GaloisFields.LFunctions.AuxiliaryIntegrals.ShiftedSourceMean
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Aux
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {c : Consts} {W : TowerWithFamilies B}

abbrev u4 (W : TowerWithFamilies B) (i : W.Fam) (t : ℝ) : ℂ := ((4 * W.ι i : ℝ) : ℂ) + t * I

theorem u4_re (i : W.Fam) (t : ℝ) : (u4 W i t).re = 4 * W.ι i := by simp

theorem pr_eq_sum_of_finite_support (a : B.P → ℂ) (ha : (Function.support a).Finite) (b : B.P → ℂ) :
    pr a b = ∑ p ∈ ha.toFinset, a p * b (bar p) := by
  rw [pr, tsum_eq_sum (s := ha.toFinset)]
  intro p hp
  simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hp
  simp [hp]


section
variable (hMo : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) (i : W.Fam) (hι : 0 < W.ι i) (hιϑ : W.ι i ≤ c.ϑ / 2)
  {Θ : B.P → ℂ} {M : ℝ} (hΘ : ∀ p, ‖Θ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2))
  (hΘs : Summable fun p => ‖sh Θ (3 * W.ι i / 2 : ℝ) p‖ ^ 2)
  {Cb : ℝ} (hCb0 : 0 ≤ Cb) (hCb : ∀ p, PoolNormSum ax i p ≤ Cb * (nm p : ℝ) ^ (-c.ϑ))
include hMo ax hι

theorem cont_term {k : ℕ} (π : Fin k → B.Form) (hπ : ∀ a, W.Pool c i (π a)) (p : B.P) :
    Continuous fun z : ℝ × (Fin k → ℝ) => W.J (lineConfiguration₂ W i π z.2) p * (nm p : ℂ) ^ (-(u4 W i z.1)) := by
  have hnm : (nm p : ℂ) ≠ 0 := by exact_mod_cast (ArtinGaloisProofs.A6Wick.placeNorm_pos₇ hMo ax.pl p).ne'
  have h1 : Continuous fun z : ℝ × (Fin k → ℝ) => W.J (lineConfiguration₂ W i π z.2) p :=
    (ArtinGaloisProofs.BiasLengthSymmetrySize.J_line hMo ax i (W.ι i) p k π hπ).comp continuous_snd
  have h2 : Continuous fun z : ℝ × (Fin k → ℝ) => -(u4 W i z.1) := by fun_prop
  exact h1.mul (h2.const_cpow (Or.inl hnm))

theorem continuous_auxiliary (a : B.P → ℂ) (ha : (Function.support a).Finite) {k : ℕ} (π : Fin k → B.Form)
    (hπ : ∀ a, W.Pool c i (π a)) : Continuous fun z : ℝ × (Fin k → ℝ) => pr a (W.J (lineConfiguration₂ W i π z.2)) := by
  simp only [pr_eq_sum_of_finite_support a ha]
  exact continuous_finsetSum _ fun p _ =>
    continuous_const.mul ((ArtinGaloisProofs.BiasLengthSymmetrySize.J_line hMo ax i (W.ι i) (bar p) k π hπ).comp continuous_snd)

include hΘs in
theorem cont_D {k : ℕ} (π : Fin k → B.Form) (hπ : ∀ a, W.Pool c i (π a)) :
    Continuous fun z : ℝ × (Fin k → ℝ) => D (sh (W.J (lineConfiguration₂ W i π z.2)) (u4 W i z.1)) Θ := by
  have hT : Continuous fun z : ℝ × (Fin k → ℝ) => ∑' p, sh (W.J (lineConfiguration₂ W i π z.2)) (u4 W i z.1) p * Θ (bar p) := by
    refine continuous_tsum (fun p => ?_) (summable_poolNormSum_mul_norm_shift hMo ax i hι Θ hΘs k) fun p z =>
      norm_shift_J_mul_le hMo ax i hι (onC_cfl i π hπ z.2) (length_cfl i π z.2).le (u4_re i z.1) Θ p
    exact (cont_term hMo ax i hι π hπ p).mul continuous_const
  unfold D pr
  exact hT.cexp

include hιϑ hΘ hCb0 hCb in
theorem cont_M (hMe : ArtinGalois.MeanValueSeriesProperties.Mean) {l : ℝ} (hl : 1 ≤ l) {g : W.K → ℂ} (hg : g ∈ W.LenK i l) {k : ℕ}
    (π : Fin k → B.Form) (hπ : ∀ a, W.Pool c i (π a)) :
    Continuous fun z : ℝ × (Fin k → ℝ) => W.placewiseMean i g (Θ + sh (W.J (lineConfiguration₂ W i π z.2)) (u4 W i z.1)) := by
  refine continuousOn_univ.1 (((hMe B c W ax.pl ax.a3).2 i l hl g hg).2.2.2.1 _ Set.univ
    (fun z : ℝ × (Fin k → ℝ) => Θ + sh (W.J (lineConfiguration₂ W i π z.2)) (u4 W i z.1)) (M + k * Cb) (fun p => ?_) ?_)
  · exact Continuous.continuousOn (continuous_const.add (cont_term hMo ax i hι π hπ p))
  · intro z _ p
    exact th_ball hMo ax i hι hιϑ hΘ hCb0 hCb (onC_cfl i π hπ z.2) (length_cfl i π z.2).le
      (by rw [u4_re i]; linarith) p

end

end ArtinGaloisProofs.A6Aux
