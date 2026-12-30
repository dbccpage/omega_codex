import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.Main
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.ValuationRestriction
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.AlgebraicResidueField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.PerfectResidueField

noncomputable section

universe u

namespace PadicSections
namespace V

open Polynomial

theorem exists_monic_valuation_eval_lt_one_univ {K : Type*} {K' : Type*} [Field K] [Field K'] [Algebra K K']
    (halg : Algebra.IsAlgebraic K K') (O : ValuationSubring K') (c : O) :
    ∃ p : Polynomial (O.comap (algebraMap K K')), p.Monic ∧
      O.valuation (p.eval₂ ((algebraMap K K').comp
        (algebraMap (O.comap (algebraMap K K')) K)) (c : K')) < 1 := by
  set v := O.valuation with hv
  set w : K → _ := fun a => v (algebraMap K K' a) with hw
  set q := minpoly K (c : K') with hq
  have hint : IsIntegral K (c : K') := (halg.isAlgebraic _).isIntegral
  have hq0 : q ≠ 0 := minpoly.ne_zero hint
  have hqc : q.eval₂ (algebraMap K K') (c : K') = 0 := minpoly.aeval K (c : K')
  obtain ⟨j, hjs, hjmax⟩ := q.support.exists_max_image (fun i => w (q.coeff i))
    (Polynomial.nonempty_support_iff.2 hq0)
  have hj0 : q.coeff j ≠ 0 := Polynomial.mem_support_iff.1 hjs
  set r := q * C (q.coeff j)⁻¹ with hr
  have hrc : ∀ i, r.coeff i = q.coeff i * (q.coeff j)⁻¹ := fun i => by
    rw [hr, Polynomial.coeff_mul_C]
  have hwj : w (q.coeff j) ≠ 0 := by
    show v (algebraMap K K' (q.coeff j)) ≠ 0
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero (algebraMap K K')).2 hj0
  have hr1 : ∀ i, w (r.coeff i) ≤ 1 := fun i => by
    rw [hrc]
    by_cases hi : i ∈ q.support
    · simp only [hw, map_mul, map_inv₀]
      rw [mul_inv_le_iff₀ (zero_lt_iff.2 hwj), one_mul]
      exact hjmax i hi
    · rw [Polynomial.notMem_support_iff.1 hi, zero_mul]
      simp [hw]
  have hrj : w (r.coeff j) = 1 := by
    rw [hrc, mul_inv_cancel₀ hj0]
    simp [hw]
  have hjN : j ≤ r.natDegree := Polynomial.le_natDegree_of_ne_zero (by
    intro h; rw [h] at hrj; simp [hw] at hrj)
  set S := (Finset.range (r.natDegree + 1)).filter (fun i => w (r.coeff i) = 1) with hS
  have hSne : S.Nonempty :=
    ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hjN), hrj⟩⟩
  set d := S.max' hSne with hd
  have hdS : d ∈ S := S.max'_mem hSne
  have hdN : d ≤ r.natDegree :=
    Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_filter.1 hdS).1)
  have hwd : v (algebraMap K K' (r.coeff d)) = 1 := (Finset.mem_filter.1 hdS).2
  have hd0 : r.coeff d ≠ 0 := fun h => by rw [h] at hwd; simp at hwd
  have hlt : ∀ i, d < i → v (algebraMap K K' (r.coeff i)) < 1 := by
    intro i hi
    rcases le_or_gt i r.natDegree with h | h
    · refine lt_of_le_of_ne (hr1 i) (fun he => ?_)
      have : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le h), he⟩
      exact absurd (S.le_max' i this) (not_le.2 hi)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]; simp
  have hmem : ∀ i, r.coeff i * (r.coeff d)⁻¹ ∈ O.comap (algebraMap K K') := by
    intro i
    rw [ValuationSubring.mem_comap]
    refine (O.valuation_le_one_iff _).1 ?_
    have h1 : v (algebraMap K K' (r.coeff i)) ≤ 1 := hr1 i
    rw [map_mul, map_inv₀]
    change v (algebraMap K K' (r.coeff i)) * v ((algebraMap K K' (r.coeff d))⁻¹) ≤ 1
    rw [map_inv₀, hwd, inv_one, mul_one]
    exact h1
  let a : ℕ → O.comap (algebraMap K K') := fun i => ⟨r.coeff i * (r.coeff d)⁻¹, hmem i⟩
  let p : Polynomial (O.comap (algebraMap K K')) :=
    ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (a i)
  have hpc : ∀ n, p.coeff n = if n ∈ Finset.range (d + 1) then a n else 0 := by
    intro n
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hpm : p.Monic := by
    apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one d
    · exact Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i hi =>
        (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.1 hi)))
    · rw [hpc, if_pos (Finset.mem_range.2 (Nat.lt_succ_self d))]
      exact Subtype.ext (mul_inv_cancel₀ hd0)
  refine ⟨p, hpm, ?_⟩
  have he : p.eval₂ ((algebraMap K K').comp (algebraMap (O.comap (algebraMap K K')) K)) (c : K')
      = (algebraMap K K' (r.coeff d))⁻¹ *
        ∑ i ∈ Finset.range (d + 1), algebraMap K K' (r.coeff i) * (c : K') ^ i := by
    simp only [p, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change algebraMap K K' (r.coeff i * (r.coeff d)⁻¹) * (c : K') ^ i = _
    rw [map_mul, map_inv₀]
    ring
  have hr0 : r.eval₂ (algebraMap K K') (c : K') = 0 := by
    rw [hr, Polynomial.eval₂_mul, hqc, zero_mul]
  rw [Polynomial.eval₂_eq_sum_range, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hdN)]
    at hr0
  rw [he, eq_neg_of_add_eq_zero_left hr0, map_mul, map_inv₀, hwd, inv_one, one_mul,
    Valuation.map_neg]
  refine Valuation.map_sum_lt _ one_ne_zero (fun i hi => ?_)
  have hi' : d < i := Nat.lt_of_succ_le (Finset.mem_Ico.1 hi).1
  rw [map_mul, map_pow]
  calc v (algebraMap K K' (r.coeff i)) * v (c : K') ^ i ≤ v (algebraMap K K' (r.coeff i)) :=
        mul_le_of_le_one_right' (pow_le_one' (O.valuation_le_one c) i)
    _ < 1 := hlt i hi'



def ValuationComapInclusion {K : Type*} {K' : Type*} [Field K] [Field K'] [Algebra K K']
    (O : ValuationSubring K') : O.comap (algebraMap K K') →+* O :=
  (algebraMap K K').restrict (O.comap (algebraMap K K')) O fun _ hx =>
    ValuationSubring.mem_comap.1 hx

instance isLocalHom_valuationComapInclusion {K : Type*} {K' : Type*} [Field K] [Field K'] [Algebra K K']
    (O : ValuationSubring K') : IsLocalHom (ValuationComapInclusion (K := K) O) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨w, hw⟩ := hx
  have h1 : ((w : O) : K') * ((w⁻¹ : Oˣ) : O) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv]
    rfl
  have hw' : ((w : O) : K') = algebraMap K K' (x : K) := by rw [hw]; rfl
  have h0 : (x : K) ≠ 0 := fun h => by
    rw [hw', h, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  have hi : (x : K)⁻¹ ∈ O.comap (algebraMap K K') := by
    rw [ValuationSubring.mem_comap, map_inv₀, ← hw', inv_eq_of_mul_eq_one_right h1]
    exact (w⁻¹ : Oˣ).1.2
  exact ⟨⟨x, ⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩

theorem perfectField_residueField_numberField {L : Type*} [Field L] [NumberField L] (R : ValuationSubring L) :
    PerfectField (IsLocalRing.ResidueField R) := by
  have : PerfectField (IsLocalRing.ResidueField (R.comap (algebraMap ℚ L))) :=
    perfectField_residueField_rat _
  let _ : Algebra (IsLocalRing.ResidueField (R.comap (algebraMap ℚ L)))
      (IsLocalRing.ResidueField R) :=
    (IsLocalRing.ResidueField.map (ValuationComapInclusion (K := ℚ) R)).toAlgebra
  have : Algebra.IsAlgebraic (IsLocalRing.ResidueField (R.comap (algebraMap ℚ L)))
      (IsLocalRing.ResidueField R) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨p, hpm, hpv⟩ := exists_monic_valuation_eval_lt_one_univ (K := ℚ) (K' := L) inferInstance R c
    refine ⟨p.map (IsLocalRing.residue _), (hpm.map _).ne_zero, ?_⟩
    have hcomp : (algebraMap (IsLocalRing.ResidueField (R.comap (algebraMap ℚ L)))
        (IsLocalRing.ResidueField R)).comp (IsLocalRing.residue _) =
        (IsLocalRing.residue R).comp (ValuationComapInclusion (K := ℚ) R) := by
      ext y
      exact IsLocalRing.ResidueField.map_residue _ y
    have hsub : R.subtype.comp (ValuationComapInclusion (K := ℚ) R) =
        (algebraMap ℚ L).comp (algebraMap (R.comap (algebraMap ℚ L)) ℚ) := RingHom.ext fun _ => rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂,
      IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    have := Polynomial.hom_eval₂ p (ValuationComapInclusion (K := ℚ) R) R.subtype c
    rw [hsub] at this
    change R.valuation (R.subtype _) < 1
    rw [this]
    exact hpv
  exact Algebra.IsAlgebraic.perfectField (IsLocalRing.ResidueField (R.comap (algebraMap ℚ L)))

theorem valuationComapNumberField_holds : ValuationComapNumberField.{u} := by
  intro L _ _ E _ _ halg O hO
  exact ⟨comap_ne_top_of_isAlgebraic₃ halg O hO, perfectField_residueField_numberField _, ringChar_residueField_comap O, exists_monic_valuation_eval_lt_one halg O⟩

end V
end PadicSections
