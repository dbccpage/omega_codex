import Gln.ArtinConjecture.GaloisFields.LFunctions.Insertion.SquareSummability
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LegInsertion
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.A6Poly

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)
variable (hM : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity)
include hM hB

lemma cont_sh (b : B.P → ℂ) (p : B.P) (σ : ℝ) : Continuous fun t : ℝ => sh b ((σ : ℂ) + t * I) p := by
  have h0 : (nm p : ℂ) ≠ 0 := by exact_mod_cast (ArtinGaloisProofs.A6Wick.placeNorm_pos₇ hM hB p).ne'
  simp only [sh]
  exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl h0))

omit hM hB in
lemma tsum_fin {f : B.P → ℂ} {F : Finset B.P} (h : ∀ p ∉ F, f p = 0) : ∑' p, f p = ∑ p ∈ F, f p :=
  tsum_eq_sum h

lemma measurable_lf_shift {b : B.P → ℂ} (hb : (Function.support b).Finite) (σ : ℝ) :
    Measurable fun x : ℝ × W.K => AuxiliaryFactorMean.lf W i (sh b ((σ : ℂ) + x.1 * I)) x.2 := by
  have e : (fun x : ℝ × W.K => AuxiliaryFactorMean.lf W i (sh b ((σ : ℂ) + x.1 * I)) x.2) =
      fun x => ∑ p ∈ hb.toFinset, sh b ((σ : ℂ) + x.1 * I) p * W.x i p x.2 := by
    funext x
    refine tsum_fin fun p hp => ?_
    have : b p = 0 := by simpa using hp
    simp [sh, this]
  rw [e]
  exact Finset.measurable_sum _ fun p _ =>
    ((cont_sh hM hB b p σ).measurable.comp measurable_fst).mul ((meas_x W i p).comp measurable_snd)

lemma norm_lf_shift_le {b : B.P → ℂ} (hb : (Function.support b).Finite) {u : ℂ} (hu : 0 ≤ u.re) (g : W.K) :
    ‖AuxiliaryFactorMean.lf W i (sh b u) g‖ ≤ (∑ p ∈ hb.toFinset, ‖b p‖) * (W.N + 1) := by
  unfold AuxiliaryFactorMean.lf
  rw [tsum_fin (F := hb.toFinset) fun p hp => by
    have : b p = 0 := by simpa using hp
    simp [sh, this], Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (sh_le hM hB b hu p) (x_norm W i p g) (norm_nonneg _) (norm_nonneg _)

lemma measurable_pairing_shift_shift {b : B.P → ℂ} (hb : (Function.support b).Finite) (σ : ℝ) :
    Measurable fun t : ℝ => pr (sh b ((σ : ℂ) + t * I)) (sh b ((σ : ℂ) + t * I)) := by
  have e : (fun t : ℝ => pr (sh b ((σ : ℂ) + t * I)) (sh b ((σ : ℂ) + t * I))) =
      fun t : ℝ => ∑ p ∈ hb.toFinset, sh b ((σ : ℂ) + t * I) p * sh b ((σ : ℂ) + t * I) (bar p) := by
    funext t
    refine tsum_fin fun p hp => ?_
    have : b p = 0 := by simpa using hp
    simp [sh, this]
  rw [e]
  exact Finset.measurable_sum _ fun p _ =>
    ((cont_sh hM hB b p σ).mul (cont_sh hM hB b (bar p) σ)).measurable

lemma norm_pairing_shift_shift_le {b : B.P → ℂ} (hb : (Function.support b).Finite) {u : ℂ} (hu : 0 ≤ u.re) :
    ‖pr (sh b u) (sh b u)‖ ≤ ∑ p ∈ hb.toFinset, ‖b p‖ * ‖b (bar p)‖ := by
  unfold pr
  rw [tsum_fin (F := hb.toFinset) fun p hp => by
    have : b p = 0 := by simpa using hp
    simp [sh, this]]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (sh_le hM hB b hu p) (sh_le hM hB b hu _) (norm_nonneg _) (norm_nonneg _)

lemma meas_bias {e₂ : ℝ} {b : B.P → ℂ} (hb : (Function.support b).Finite) (σ : ℝ) (o : W.Ω i)
    (hβ : ∀ p, Measurable fun g => β W c i e₂ p (o, g)) :
    Measurable fun x : ℝ × W.K => bias W c i e₂ (sh b ((σ : ℂ) + x.1 * I)) (o, x.2) := by
  have e : (fun x : ℝ × W.K => bias W c i e₂ (sh b ((σ : ℂ) + x.1 * I)) (o, x.2)) =
      fun x => ∑ p ∈ hb.toFinset, sh b ((σ : ℂ) + x.1 * I) p * β W c i e₂ p (o, x.2) := by
    funext x
    refine tsum_fin fun p hp => ?_
    have : b p = 0 := by simpa using hp
    simp [sh, this]
  rw [e]
  exact Finset.measurable_sum _ fun p _ =>
    ((cont_sh hM hB b p σ).measurable.comp measurable_fst).mul ((hβ p).comp measurable_snd)

lemma bias_bd {e₂ : ℝ} {b : B.P → ℂ} (hb : (Function.support b).Finite) {u : ℂ} (hu : 0 ≤ u.re)
    (z : W.Pt i) (Mb : B.P → ℝ) (hβ : ∀ p, ‖β W c i e₂ p z‖ ≤ Mb p) :
    ‖bias W c i e₂ (sh b u) z‖ ≤ ∑ p ∈ hb.toFinset, ‖b p‖ * Mb p := by
  unfold bias
  rw [tsum_fin (F := hb.toFinset) fun p hp => by
    have : b p = 0 := by simpa using hp
    simp [sh, this]]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (sh_le hM hB b hu p) (hβ p) (norm_nonneg _) (norm_nonneg _)

end ArtinGaloisProofs.LegInsertion
