import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.EulerProductMeans.MeanConvergence
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.FactorizationOverPlaces
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

variable {B : Base} (W : TowerWithFamilies B)

def fv (i : W.Fam) (μ : B.P →₀ ℕ) (v : B.V) (h : grp W.n (B.split v)) : ℂ :=
  ∏ p ∈ μ.support.filter (fun p => pl p = v), W.x i p (associatedPoint W v h) ^ μ p

def s0 (μ : B.P →₀ ℕ) : Finset B.V := μ.support.image pl

theorem fv_eq_one_of_not_mem (i : W.Fam) (μ : B.P →₀ ℕ) (v : B.V) (hv : v ∉ s0 μ) (h : grp W.n (B.split v)) :
    fv W i μ v h = 1 := by
  unfold fv
  rw [Finset.prod_eq_one]
  intro p hp
  exfalso
  obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
  exact hv (Finset.mem_image.2 ⟨p, hp1, hp2⟩)

theorem mono_prod (i : W.Fam) (μ : B.P →₀ ℕ) (G : Finset B.V) (hG : s0 μ ⊆ G) (g : W.K) :
    mono (fun p => W.x i p g) μ = ∏ v ∈ G, fv W i μ v (g v) := by
  unfold mono Finsupp.prod fv
  rw [← Finset.prod_fiberwise_of_maps_to (g := pl) (t := G)
    (fun p hp => hG (Finset.mem_image.2 ⟨p, hp, rfl⟩))]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun p hp => ?_
  have hv : pl p = v := (Finset.mem_filter.1 hp).2
  subst hv
  show W.x i p g ^ μ p = _
  rw [x_congr W i p (g := g) (g' := associatedPoint W (pl p) (g (pl p))) (by simp [associatedPoint])]

theorem measurable_fv (i : W.Fam) (μ : B.P →₀ ℕ) (v : B.V) : Measurable (fv W i μ v) := by
  unfold fv
  exact Finset.measurable_prod _ fun p _ => ((x_meas' W i p).comp (measurable_update _)).pow_const _

theorem norm_fv_le_prod (i : W.Fam) (μ : B.P →₀ ℕ) (v : B.V) (h : grp W.n (B.split v)) :
    ‖fv W i μ v h‖ ≤ ∏ p ∈ μ.support, ((W.N : ℝ) + 1) ^ μ p := by
  unfold fv
  rw [norm_prod]
  have h1 : ∀ p, (1 : ℝ) ≤ ((W.N : ℝ) + 1) ^ μ p := fun p => one_le_pow₀ (by linarith [(Nat.cast_nonneg W.N : (0 : ℝ) ≤ W.N)])
  calc ∏ p ∈ μ.support.filter (fun p => pl p = v), ‖W.x i p (associatedPoint W v h) ^ μ p‖
      ≤ ∏ p ∈ μ.support.filter (fun p => pl p = v), ((W.N : ℝ) + 1) ^ μ p := by
        refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) fun p _ => ?_
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (ArtinGaloisProofs.A6Poly.x_norm W i p _) _
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _)
        (fun p _ => (zero_le_one).trans (h1 p)) fun p _ _ => h1 p

theorem meanTr_mono [∀ v, IsProbabilityMeasure (W.hμ v)] (hAx : B.toPlaces.HasBoundedNormMultiplicity) (i : W.Fam) (μ : B.P →₀ ℕ)
    (t : ℕ) (a : B.P → ℂ) :
    W.meanTr i (fun g => mono (fun p => W.x i p g) μ) t a =
      ∏ v ∈ PlacesOfNormLe₂ hAx t ∪ s0 μ, ∫ h, fv W i μ v h * LocalGroupFactor W i v (part 0 t a) h ∂W.hμ v := by
  unfold TowerWithFamilies.meanTr
  rw [← integral_prod_places W _ (fun v h => fv W i μ v h * LocalGroupFactor W i v (part 0 t a) h)
    fun v => (measurable_fv W i μ v).mul (localGroupFactor_meas W i v _ (part_finite hAx a t))]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only
  rw [mono_prod W i μ (PlacesOfNormLe₂ hAx t ∪ s0 μ) Finset.subset_union_right g,
    eulerProduct_eq_prod_localGroupFactor W i _ (part_finite hAx a t) (PlacesOfNormLe₂ hAx t ∪ s0 μ)
      (fun p hp => Finset.mem_union_left _ (place_mem_boundedPlaces_of_norm_le hAx t p (part_supp a t p hp))) g,
    ← Finset.prod_mul_distrib]

end ArtinGaloisProofs.FactorizationOverPlaces
