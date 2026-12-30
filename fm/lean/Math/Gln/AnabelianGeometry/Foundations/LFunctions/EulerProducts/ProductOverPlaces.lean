import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.RootStatements
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.PowerSeriesUniqueness
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.EffectiveDivisors

noncomputable section

open scoped Classical

open PowerSeries

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem sum_deg_mul_pow_eq_traceSum {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [CommRing R]
    (pi : B.HPlace ka K → Kˣ) (f : Finset (B.HPlace ka K)) (y : HE.GK K → R)
    (ch : Ide ka K →* Rˣ) (A : B.HPlace ka K → Multiset R) (hdeg : ∀ x : B.HPlace ka K, 1 ≤ x.deg)
    (hy : ∀ x, x ∉ f → ∀ k : ℕ, 1 ≤ k → y (frX x ^ k) = ps (A x) k) (m : ℕ) (hm : 1 ≤ m) :
    ∑ᶠ (x : {x : B.HPlace ka K // x ∉ f}) (_ : x.1.deg ∣ m), (x.1.deg : R) *
        (((A x.1).map fun a => a * (ch (piE pi (Finsupp.single x.1 1)) : R)).map
          fun a => a ^ (m / x.1.deg)).sum = tS pi f y ch m := by
  unfold tS
  have hbij : Set.BijOn (Subtype.val : {x : B.HPlace ka K // x ∉ f} → B.HPlace ka K)
      {x | x.1.deg ∣ m} {x | x ∉ f ∧ x.deg ∣ m} := by
    refine ⟨?_, Subtype.val_injective.injOn, ?_⟩
    · intro x hx; exact ⟨x.2, hx⟩
    · rintro v ⟨hv, hd⟩; exact ⟨⟨v, hv⟩, hd, rfl⟩
  have key := finsum_mem_eq_of_bijOn Subtype.val hbij
    (f := fun x : {x : B.HPlace ka K // x ∉ f} => (x.1.deg : R) *
        (((A x.1).map fun a => a * (ch (piE pi (Finsupp.single x.1 1)) : R)).map
          fun a => a ^ (m / x.1.deg)).sum)
    (g := fun x : B.HPlace ka K => (x.deg : R) * (ch (piE pi (Finsupp.single x 1)) : R) ^ (m / x.deg) *
        y (frX x ^ (m / x.deg))) (by
      intro x hx
      have hk : 1 ≤ m / x.1.deg := Nat.div_pos (Nat.le_of_dvd hm hx) (hdeg x.1)
      change (x.1.deg : R) * ps _ (m / x.1.deg) = _
      rw [multisetPowerSum_map_mul, hy x.1 x.2 _ hk]
      ring)
  simpa only [Set.mem_ofPred_eq] using key

theorem sum_zero_iff {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    (f : Finset (B.HPlace ka K)) (hdeg : ∀ x : B.HPlace ka K, 1 ≤ x.deg)
    (E : {x : B.HPlace ka K // x ∉ f} →₀ ℕ) : (E.sum fun x k => k * x.1.deg) = 0 ↔ E = 0 := by
  constructor
  · intro h
    ext x
    by_contra hx
    unfold Finsupp.sum at h
    have := Finset.sum_eq_zero_iff.1 h x (Finsupp.mem_support_iff.2 hx)
    rcases Nat.mul_eq_zero.1 this with h1 | h1
    · exact hx h1
    · have := hdeg x.1; omega
  · rintro rfl; simp

theorem eulerProduct_over_places_of_logDeriv (hE : Eul) : EulerProductCoefficientIdentity := by
  intro ka K _ _ _ _ _ hP l _ pi f la y ch A hla hy Bp Bm
  have hdeg := one_le_place_deg₂ hP
  obtain ⟨C0, hC0⟩ := hP.2.2
  have hfin : ∀ n, {x : {x : B.HPlace ka K // x ∉ f} | x.1.deg = n}.Finite := fun n =>
    (hC0 n).1.preimage Subtype.val_injective.injOn
  have hEul := hE (PadicAlgCl l) {x : B.HPlace ka K // x ∉ f} (fun x => x.1.deg)
    (fun x => hdeg x.1) hfin
    (fun x => (A x.1).map fun a => a * (ch (piE pi (Finsupp.single x.1 1)) : PadicAlgCl l))
  beta_reduce at hEul
  have hLe : (PowerSeries.mk fun n => ∑ᶠ (E : {x : B.HPlace ka K // x ∉ f} →₀ ℕ)
      (_ : (E.sum fun x k => k * x.1.deg) = n), E.prod fun x k =>
        hC ((A x.1).map fun a => a * (ch (piE pi (Finsupp.single x.1 1)) : PadicAlgCl l)) k) =
      PowerSeries.mk fun n : ℕ => cf pi la ch f (n : ℤ) := by
    ext n
    rw [coeff_mk, coeff_mk]
    exact finsum_prod_completeHomogeneous_eq_lSeriesCoeff pi f la ch A hla n
  have hSe : (PowerSeries.mk fun m => if m = 0 then 0 else
      ∑ᶠ (x : {x : B.HPlace ka K // x ∉ f}) (_ : x.1.deg ∣ m), (x.1.deg : PadicAlgCl l) *
        (((A x.1).map fun a => a * (ch (piE pi (Finsupp.single x.1 1)) : PadicAlgCl l)).map
          fun a => a ^ (m / x.1.deg)).sum) =
      PowerSeries.mk fun m => if m = 0 then 0 else tS pi f y ch m := by
    ext m
    rw [coeff_mk, coeff_mk]
    split_ifs with hm
    · rfl
    · exact sum_deg_mul_pow_eq_traceSum pi f y ch A hdeg hy m (by omega)
  rw [hLe, hSe] at hEul
  have hL0 : constantCoeff (PowerSeries.mk fun n : ℕ => cf pi la ch f (n : ℤ)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, ← finsum_prod_completeHomogeneous_eq_lSeriesCoeff pi f la ch A hla 0]
    simp only [finsum_eq_if]
    rw [finsum_eq_single _ 0 (fun E hE => if_neg (mt (sum_zero_iff f hdeg E).1 hE))]
    simp
  refine Iff.trans ?_ (powerSeries_eq_iff_logDeriv_eq _ _ hL0 hEul Bp Bm)
  constructor
  · intro h
    ext m
    simp only [coeff_mk, powerSumSeries, map_sub]
    split_ifs with hm
    · simp
    · exact h m (by omega)
  · intro h m hm
    have := congrArg (coeff m) h
    simp only [coeff_mk, powerSumSeries, map_sub, if_neg (show m ≠ 0 by omega)] at this
    exact this


end FunctionFieldLFunctionRoots
end G
end PadicSections
