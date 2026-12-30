import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CauchySchwarzBound.TracePowerBound
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.hCS
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

variable {B : Base} (W : TowerWithFamilies B)

theorem place_conj₄ (p : B.P) : pl (bar p) = pl p := by
  by_cases h : B.split p.1.1
  · have e : bar p = ⟨(p.1.1, !p.1.2.1, p.1.2.2), fun _ => h⟩ := dif_pos h
    rw [e]; rfl
  · have e : bar p = p := dif_neg h
    rw [e]

theorem primeNorm_conj (p : B.P) : nm (bar p) = nm p := by
  by_cases h : B.split p.1.1
  · have e : bar p = ⟨(p.1.1, !p.1.2.1, p.1.2.2), fun _ => h⟩ := dif_pos h
    rw [e]; rfl
  · have e : bar p = p := dif_neg h
    rw [e]

theorem x_gpt_pl_eq (i : W.Fam) (p : B.P) (g : W.K) : W.x i p (associatedPoint W (pl p) (g (pl p))) = W.x i p g := by
  simp [TowerWithFamilies.x, TowerWithFamilies.tracePowerAtPrime, associatedPoint]

theorem x_gpt_eq_of_pl_eq (i : W.Fam) (v : B.V) (p : B.P) (hp : pl p = v) (g : W.K) : W.x i p (associatedPoint W v (g v)) = W.x i p g := by
  subst hp; exact x_gpt_pl_eq W i p g

theorem Vf_eq_exp_sum_of_finite_support (i : W.Fam) (b : B.P → ℂ) (Ps : Finset B.P) (hb : ∀ p ∉ Ps, b p = 0) (g : W.K) :
    W.NormalizedExponentialFunction i b g = exp (∑ p ∈ Ps, b p * W.x i p g - (∑ p ∈ Ps, b p * b (bar p)) / 2) := by
  unfold TowerWithFamilies.NormalizedExponentialFunction pr
  rw [tsum_eq_sum (s := Ps) (fun p hp => by rw [hb p hp, zero_mul]),
    tsum_eq_sum (s := Ps) (fun p hp => by rw [hb p hp, zero_mul])]

theorem localGroupFactor_fin (i : W.Fam) (v : B.V) (b : B.P → ℂ) (Ps : Finset B.P) (hb : ∀ p ∉ Ps, b p = 0) (g : W.K) :
    LocalGroupFactor W i v b (g v) = exp (∑ p ∈ Ps.filter (fun p => pl p = v), b p * W.x i p g -
      (∑ p ∈ Ps.filter (fun p => pl p = v), b p * b (bar p)) / 2) := by
  unfold LocalGroupFactor
  rw [Vf_eq_exp_sum_of_finite_support W i (loc v b) (Ps.filter fun p => pl p = v) (fun p hp => ?_)]
  · congr 2
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hpv := (Finset.mem_filter.mp hp).2
      rw [x_gpt_eq_of_pl_eq W i v p hpv g]; simp [loc, hpv]
    · congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpv := (Finset.mem_filter.mp hp).2
      simp [loc, hpv, place_conj₄]
  · unfold loc
    by_cases hpv : pl p = v
    · rw [if_pos hpv]; exact hb p fun h => hp (Finset.mem_filter.mpr ⟨h, hpv⟩)
    · rw [if_neg hpv]

theorem Vf_eq_prod_localGroupFactor (i : W.Fam) (b : B.P → ℂ) (Vs : Finset B.V) (Ps : Finset B.P) (hb : ∀ p ∉ Ps, b p = 0)
    (hPs : ∀ p ∈ Ps, pl p ∈ Vs) (g : W.K) : W.NormalizedExponentialFunction i b g = ∏ v ∈ Vs, LocalGroupFactor W i v b (g v) := by
  simp_rw [localGroupFactor_fin W i _ b Ps hb g]
  rw [Vf_eq_exp_sum_of_finite_support W i b Ps hb g, ← Complex.exp_sum]
  congr 1
  rw [Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_fiberwise_of_maps_to hPs, Finset.sum_fiberwise_of_maps_to hPs]

end ArtinGaloisProofs.hCS
