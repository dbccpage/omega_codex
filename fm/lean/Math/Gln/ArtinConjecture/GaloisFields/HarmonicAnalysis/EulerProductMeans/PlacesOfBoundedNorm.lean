import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.EulerProductMeans.Factorisation
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.EulerProductMeans.UniformProducts
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.BoundedMeasurableNorms
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.FactorizationOverPlaces
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

variable {B : Base} (W : TowerWithFamilies B)

theorem eulerProduct_zero₂ (i : W.Fam) (g : W.K) : W.NormalizedExponentialFunction i 0 g = 1 := by
  simp [TowerWithFamilies.NormalizedExponentialFunction, pr]

theorem q_place_le_norm (p : B.P) : B.q (pl p) ≤ nm p := by
  unfold nm
  exact Nat.le_self_pow (by have := p.1.2.2.pos; unfold deg; omega) _

theorem finite_setOf_norm_le (hAx : B.toPlaces.HasBoundedNormMultiplicity) (t : ℝ) : {p : B.P | (nm p : ℝ) ≤ t}.Finite := by
  obtain ⟨-, M, hM⟩ := hAx
  refine ((Finset.range (⌊t⌋₊ + 1)).finite_toSet.biUnion fun m _ => (hM m).1).subset fun p hp => ?_
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.coe_range, Set.mem_Iio]
  refine ⟨nm p, ?_, rfl⟩
  have h0 : (0 : ℝ) ≤ t := le_trans (Nat.cast_nonneg _) hp
  have := Nat.le_floor (show ((nm p : ℕ) : ℝ) ≤ t from hp)
  omega

def PlacesOfNormLe₂ (hAx : B.toPlaces.HasBoundedNormMultiplicity) (t : ℝ) : Finset B.V :=
  ((finite_setOf_norm_le hAx t).image fun p => pl p).toFinset

theorem place_mem_boundedPlaces_of_norm_le (hAx : B.toPlaces.HasBoundedNormMultiplicity) (t : ℝ) (p : B.P) (hp : (nm p : ℝ) ≤ t) : pl p ∈ PlacesOfNormLe₂ hAx t := by
  simp only [PlacesOfNormLe₂, Set.Finite.mem_toFinset, Set.mem_image, Set.mem_setOf_eq]
  exact ⟨p, hp, rfl⟩

theorem part_supp (a : B.P → ℂ) (t : ℝ) (p : B.P) (h : part 0 t a p ≠ 0) : (nm p : ℝ) ≤ t := by
  by_contra hc
  apply h
  simp only [part]
  rw [if_neg]
  exact fun hh => hc hh.2

theorem part_finite (hAx : B.toPlaces.HasBoundedNormMultiplicity) (a : B.P → ℂ) (t : ℝ) : (Function.support (part 0 t a)).Finite :=
  (finite_setOf_norm_le hAx t).subset fun p hp => part_supp a t p hp

theorem x_meas' (i : W.Fam) (p : B.P) : Measurable fun g => W.x i p g := by
  unfold TowerWithFamilies.x
  exact ((ArtinGaloisProofs.A6Poly.measurable_trp W i p).sub_const _).div_const _

theorem measurable_eulerProduct₂ (i : W.Fam) (c : B.P → ℂ) (hc : (Function.support c).Finite) : Measurable (W.NormalizedExponentialFunction i c) := by
  have e : W.NormalizedExponentialFunction i c = fun g => exp (∑ p ∈ hc.toFinset, c p * W.x i p g - pr c c / 2) := by
    funext g
    unfold TowerWithFamilies.NormalizedExponentialFunction
    rw [tsum_eq_sum (s := hc.toFinset) fun p hp => by
      simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hp; simp [hp]]
  rw [e]
  exact Complex.measurable_exp.comp ((Finset.measurable_sum _ fun p _ => (x_meas' W i p).const_mul _).sub_const _)

theorem localGroupFactor_meas (i : W.Fam) (v : B.V) (b : B.P → ℂ) (hb : (Function.support b).Finite) :
    Measurable (LocalGroupFactor W i v b) := by
  unfold LocalGroupFactor associatedPoint
  refine (measurable_eulerProduct₂ W i _ (hb.subset fun p hp => ?_)).comp (measurable_update _)
  intro h0; apply hp; simp [loc, h0]

theorem meanTr_one [∀ v, IsProbabilityMeasure (W.hμ v)] (hAx : B.toPlaces.HasBoundedNormMultiplicity) (i : W.Fam) (t : ℕ)
    (a : B.P → ℂ) :
    W.meanTr i 1 t a = ∏ v ∈ PlacesOfNormLe₂ hAx t, ∫ h, LocalGroupFactor W i v (part 0 t a) h ∂W.hμ v := by
  unfold TowerWithFamilies.meanTr
  simp only [Pi.one_apply, one_mul]
  rw [← integral_prod_places W (PlacesOfNormLe₂ hAx t) _ fun v => localGroupFactor_meas W i v _ (part_finite hAx a t)]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  exact eulerProduct_eq_prod_localGroupFactor W i _ (part_finite hAx a t) _ (fun p hp => place_mem_boundedPlaces_of_norm_le hAx t p (part_supp a t p hp)) g

theorem loc_part_zero (v : B.V) (a : B.P → ℂ) (t : ℝ) (hv : t < B.q v) : loc v (part 0 t a) = 0 := by
  funext p
  simp only [loc, Pi.zero_apply]
  split_ifs with h
  · by_contra h0
    have h1 := part_supp a t p h0
    have h2 : (B.q v : ℝ) ≤ nm p := by rw [← h]; exact_mod_cast q_place_le_norm p
    linarith
  · rfl

theorem localGroupFactor_far [∀ v, IsProbabilityMeasure (W.hμ v)] (i : W.Fam) (v : B.V) (a : B.P → ℂ) (t : ℝ)
    (hv : t < B.q v) : ∫ h, LocalGroupFactor W i v (part 0 t a) h ∂W.hμ v = 1 := by
  simp [LocalGroupFactor, loc_part_zero v a t hv, eulerProduct_zero₂]

end ArtinGaloisProofs.FactorizationOverPlaces
