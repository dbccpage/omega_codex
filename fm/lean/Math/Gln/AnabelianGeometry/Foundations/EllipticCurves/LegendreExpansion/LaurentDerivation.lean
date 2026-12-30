import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreExpansion.FixedPointSeries
noncomputable section
open Classical PowerSeries HahnSeries
namespace PadicSections.G.LocalCurveModels

section G0L
variable {R : Type} [CommRing R]

theorem coeff_ofPowerSeries_of_neg (P : R⟦X⟧) {n : ℤ} (hn : n < 0) : (ofPowerSeries ℤ R P).coeff n = 0 := by
  rw [ofPowerSeries_apply, embDomain_of_notMem_range]
  rintro ⟨m, hm⟩
  simp at hm
  omega

theorem coeff_ofPowerSeries_natCast (P : R⟦X⟧) (m : ℕ) : (ofPowerSeries ℤ R P).coeff (m : ℤ) = PowerSeries.coeff m P :=
  ofPowerSeries_apply_coeff P m

theorem laurent_coeff_single_mul (b : ℤ) (r : R) (f : LaurentSeries R) (n : ℤ) :
    (single b r * f).coeff n = r * f.coeff (n - b) := coeff_single_mul

theorem finite_support_weighted_convolution (f g : LaurentSeries R) (m : ℤ) (k : ℤ → R) :
    (Function.support fun i => f.coeff i * k i * g.coeff (m - i)).Finite := by
  refine (Set.finite_Icc f.order (m - g.order)).subset fun i hi => ?_
  simp only [Function.mem_support] at hi
  simp only [Set.mem_Icc]
  constructor
  · by_contra h
    rw [coeff_eq_zero_of_lt_order (lt_of_not_ge h)] at hi; simp at hi
  · by_contra h
    rw [coeff_eq_zero_of_lt_order (x := g) (by omega)] at hi; simp at hi

theorem laurent_coeff_mul_eq_finsum (f g : LaurentSeries R) (n : ℤ) :
    (f * g).coeff n = ∑ᶠ i : ℤ, f.coeff i * g.coeff (n - i) := by
  rw [HahnSeries.coeff_mul]
  rw [finsum_eq_sum_of_support_subset (s := (Finset.antidiagonal f.isPWO_support g.isPWO_support n).image Prod.fst)]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun ij hij => ?_
      rw [Finset.mem_antidiagonal] at hij
      rw [show n - ij.1 = ij.2 by rw [← hij.2.2]; ring]
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_antidiagonal] at ha hb
      exact Prod.ext hab (by have := ha.2.2; have := hb.2.2; rw [hab] at *; omega)
  · intro i hi
    simp only [Function.mem_support] at hi
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    refine ⟨(i, n - i), ?_, rfl⟩
    rw [Finset.mem_antidiagonal]
    refine ⟨fun h => hi (by rw [h, zero_mul]), fun h => hi (by rw [h, mul_zero]), by ring⟩

theorem laurent_coeff_derivative₂ (f : LaurentSeries R) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = (n + 1) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp

theorem leibniz_laurent_derivative_mul₂ (f g : LaurentSeries R) :
    LaurentSeries.derivative R (f * g) =
      f * LaurentSeries.derivative R g + g * LaurentSeries.derivative R f := by
  ext n
  rw [coeff_add, laurent_coeff_derivative₂, laurent_coeff_mul_eq_finsum, laurent_coeff_mul_eq_finsum, laurent_coeff_mul_eq_finsum]
  simp only [laurent_coeff_derivative₂]
  have e2 : ∑ᶠ i : ℤ, g.coeff i * (((n - i : ℤ) : R) + 1) * f.coeff (n - i + 1) =
      ∑ᶠ i : ℤ, f.coeff i * (i : R) * g.coeff (n + 1 - i) := by
    rw [← finsum_comp_equiv (Equiv.subLeft (n + 1))]
    refine finsum_congr fun i => ?_
    simp only [Equiv.subLeft_apply]
    rw [show n - (n + 1 - i) + 1 = i by ring, show ((n - (n + 1 - i) : ℤ) : R) + 1 = (i : R) by push_cast; ring]
    ring
  have e1 : ∑ᶠ i : ℤ, f.coeff i * ((((n - i : ℤ) : R) + 1) * g.coeff (n - i + 1)) =
      ∑ᶠ i : ℤ, f.coeff i * (((n + 1 : ℤ) : R) - i) * g.coeff (n + 1 - i) := by
    refine finsum_congr fun i => ?_
    rw [show n - i + 1 = n + 1 - i by ring]; push_cast; ring
  have e2' : ∑ᶠ i : ℤ, g.coeff i * ((((n - i : ℤ) : R) + 1) * f.coeff (n - i + 1)) =
      ∑ᶠ i : ℤ, g.coeff i * (((n - i : ℤ) : R) + 1) * f.coeff (n - i + 1) :=
    finsum_congr fun i => by ring
  have hfin : (Function.support fun i => f.coeff i * g.coeff (n + 1 - i)).Finite := by
    simpa using finite_support_weighted_convolution f g (n + 1) (fun _ => 1)
  rw [e1, e2', e2, ← finsum_add_distrib (finite_support_weighted_convolution f g (n + 1) _) (finite_support_weighted_convolution f g (n + 1) _),
    mul_finsum' _ _ hfin]
  refine finsum_congr fun i => ?_
  push_cast; ring

theorem laurent_derivative_C (r : R) : LaurentSeries.derivative R (HahnSeries.C r : LaurentSeries R) = 0 := by
  ext n
  rw [laurent_coeff_derivative₂, HahnSeries.coeff_zero]
  change (n + 1 : R) * (HahnSeries.single 0 r).coeff (n + 1) = 0
  rw [HahnSeries.coeff_single]
  split_ifs with h
  · rw [show (n : R) + 1 = ((n + 1 : ℤ) : R) by push_cast; ring, h]; simp
  · rw [mul_zero]

theorem laurent_algebraMap_eq_C (r : R) : algebraMap R (LaurentSeries R) r = HahnSeries.C r := by
  show HahnSeries.ofPowerSeries ℤ R (PowerSeries.C r) = _
  exact HahnSeries.ofPowerSeries_C r

theorem laurent_C_eq_single (r : R) : (HahnSeries.C r : LaurentSeries R) = HahnSeries.single 0 r := rfl

def LaurentSeriesDerivation : Derivation R (LaurentSeries R) (LaurentSeries R) where
  toFun f := LaurentSeries.derivative R f
  map_add' f g := map_add _ f g
  map_smul' r f := by
    simp only [RingHom.id_apply, Algebra.smul_def]
    rw [leibniz_laurent_derivative_mul₂, laurent_algebraMap_eq_C, laurent_derivative_C, mul_zero, add_zero]
    ext n
    rw [laurent_C_eq_single, laurent_coeff_single_mul, sub_zero]
    simp
  map_one_eq_zero' := by
    change LaurentSeries.derivative R 1 = 0
    rw [← HahnSeries.C_one]; exact laurent_derivative_C 1
  leibniz' a b := by
    change LaurentSeries.derivative R (a * b) = a • LaurentSeries.derivative R b + b • LaurentSeries.derivative R a
    rw [leibniz_laurent_derivative_mul₂]; simp only [smul_eq_mul]

theorem laurentSeriesDerivation_apply (f : LaurentSeries R) : LaurentSeriesDerivation f = LaurentSeries.derivative R f := rfl

theorem residue_laurentSeriesDerivation (f : LaurentSeries R) : (LaurentSeriesDerivation f).coeff (-1) = 0 := by
  rw [laurentSeriesDerivation_apply, laurent_coeff_derivative₂]; simp

end G0L
end PadicSections.G.LocalCurveModels
