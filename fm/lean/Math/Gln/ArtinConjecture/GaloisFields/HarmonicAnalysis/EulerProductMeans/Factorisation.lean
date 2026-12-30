import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.AbstractAxioms
import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianMoments.Defs
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.FactorizationOverPlaces
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

variable {B : Base} (W : TowerWithFamilies B)

theorem integral_prod_places [hP : ∀ v, IsProbabilityMeasure (W.hμ v)] (s : Finset B.V)
    (F : ∀ v, grp W.n (B.split v) → ℂ) (hF : ∀ v, Measurable (F v)) :
    ∫ g, ∏ v ∈ s, F v (g v) ∂W.μK = ∏ v ∈ s, ∫ h, F v h ∂W.hμ v := by
  have key : (fun g : W.K => ∏ v ∈ s, F v (g v)) =
      fun g => (fun y : (i : s) → grp W.n (B.split i) => ∏ i : s, F i (y i)) (s.restrict g) := by
    funext g
    rw [← Finset.prod_coe_sort]
    rfl
  rw [key, TowerWithFamilies.μK]
  refine (integral_restrict_infinitePi (μ := W.hμ) (s := s)
    (f := fun y : (i : s) → grp W.n (B.split i) => ∏ i : s, F i (y i)) ?_).trans ?_
  · exact (Finset.measurable_prod (Finset.univ : Finset s) fun i _ =>
      (hF i).comp (measurable_pi_apply (X := fun i : s => grp W.n (B.split i)) i)).aestronglyMeasurable
  · rw [integral_fintype_prod_eq_prod (fun i : s => F i), Finset.prod_coe_sort s (fun v => ∫ h, F v h ∂W.hμ v)]

theorem place_bar₆ (p : B.P) : pl (bar p) = pl p := by
  unfold bar pl; by_cases h : B.split p.1.1 <;> simp [h]

theorem x_congr (i : W.Fam) (p : B.P) {g g' : W.K} (h : g (pl p) = g' (pl p)) : W.x i p g = W.x i p g' := by
  simp only [TowerWithFamilies.x, TowerWithFamilies.tracePowerAtPrime, h]

theorem Vf_eq_of_eq_on_support (i : W.Fam) (a : B.P → ℂ) {g g' : W.K} (h : ∀ p, a p ≠ 0 → g (pl p) = g' (pl p)) :
    W.NormalizedExponentialFunction i a g = W.NormalizedExponentialFunction i a g' := by
  have e : ∑' p, a p * W.x i p g = ∑' p, a p * W.x i p g' := by
    refine tsum_congr fun p => ?_
    by_cases hp : a p = 0
    · simp [hp]
    · rw [x_congr W i p (h p hp)]
  unfold TowerWithFamilies.NormalizedExponentialFunction
  rw [e]

theorem localGroupFactor_eq (i : W.Fam) (v : B.V) (a : B.P → ℂ) (g : W.K) : LocalGroupFactor W i v a (g v) = W.NormalizedExponentialFunction i (loc v a) g := by
  unfold LocalGroupFactor
  refine Vf_eq_of_eq_on_support W i _ fun p hp => ?_
  have hv : pl p = v := by
    by_contra h; exact hp (by simp [loc, h])
  subst hv
  simp [associatedPoint]

theorem loc_sum (s : Finset B.V) (a : B.P → ℂ) (hs : ∀ p, a p ≠ 0 → pl p ∈ s) (p : B.P) :
    a p = ∑ v ∈ s, loc v a p := by
  by_cases hp : a p = 0
  · simp [loc, hp]
  · rw [Finset.sum_eq_single (pl p)]
    · simp [loc]
    · intro b _ hb; simp [loc, Ne.symm hb]
    · intro h; exact absurd (hs p hp) h

theorem eulerProduct_eq_prod_localGroupFactor (i : W.Fam) (a : B.P → ℂ) (hfin : (Function.support a).Finite) (s : Finset B.V)
    (hs : ∀ p, a p ≠ 0 → pl p ∈ s) (g : W.K) :
    W.NormalizedExponentialFunction i a g = ∏ v ∈ s, LocalGroupFactor W i v a (g v) := by
  simp_rw [localGroupFactor_eq]
  unfold TowerWithFamilies.NormalizedExponentialFunction
  rw [← Complex.exp_sum]
  congr 1
  have hsum : ∀ v, Summable fun p => loc v a p * W.x i p g := fun v =>
    summable_of_finite_support (hfin.subset fun p hp => by
      intro h0; apply hp; simp [loc, h0])
  have hsum2 : ∀ v, Summable fun p => loc v a p * loc v a (bar p) := fun v =>
    summable_of_finite_support (hfin.subset fun p hp => by
      intro h0; apply hp; simp [loc, h0])
  have e1 : ∑' p, a p * W.x i p g = ∑ v ∈ s, ∑' p, loc v a p * W.x i p g := by
    rw [← Summable.tsum_finsetSum fun v _ => hsum v]
    refine tsum_congr fun p => ?_
    rw [loc_sum s a hs p, Finset.sum_mul]
  have e2 : pr a a = ∑ v ∈ s, pr (loc v a) (loc v a) := by
    unfold pr
    rw [← Summable.tsum_finsetSum fun v _ => hsum2 v]
    refine tsum_congr fun p => ?_
    by_cases hp : a p = 0
    · simp [loc, hp]
    · rw [Finset.sum_eq_single (pl p)]
      · simp [loc, place_bar₆]
      · intro b _ hb; simp [loc, Ne.symm hb]
      · intro h; exact absurd (hs p hp) h
  rw [e1, e2, Finset.sum_sub_distrib, Finset.sum_div]

end ArtinGaloisProofs.FactorizationOverPlaces
