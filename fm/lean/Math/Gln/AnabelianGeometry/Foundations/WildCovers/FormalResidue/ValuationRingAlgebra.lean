import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.DiscreteValuationStatements
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.ValuationRingStatements

universe u

namespace PadicSections
namespace Y

theorem smodEq_span_singleton_pow_iff_dvd {O : Type u} [CommRing O] (a x y : O) (n : ℕ) :
    x ≡ y [SMOD ((Ideal.span {a}) ^ n • ⊤ : Submodule O O)] ↔ a ^ n ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

end Y

theorem S8Sub0_proof : PadicSections.Y.ConstantCoeffSubst.{u} := by
  intro O _ H S hS
  have ha : PowerSeries.HasSubst S := PowerSeries.HasSubst.of_constantCoeff_zero' hS
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_subst' ha,
    finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hS, zero_pow hd, smul_zero]

theorem adicCompleteOfPowMem_holds : PadicSections.Y.AdicCompleteOfPowMem.{u} := by
  intro O _ π c hπ hc hk
  obtain ⟨k, hk⟩ := hk
  have hcπ : π ∣ c := Ideal.mem_span_singleton.1 hc
  have hkc : c ∣ π ^ k := Ideal.mem_span_singleton.1 hk
  have hH : IsHausdorff (Ideal.span {c}) O := by
    refine ⟨fun x hx => ?_⟩
    refine hπ.toIsHausdorff.haus' x (fun n => ?_)
    rw [Y.smodEq_span_singleton_pow_iff_dvd]
    exact (pow_dvd_pow_of_dvd hcπ n).trans ((Y.smodEq_span_singleton_pow_iff_dvd _ _ _ _).1 (hx n))
  have hP : IsPrecomplete (Ideal.span {c}) O := by
    refine ⟨fun f hf => ?_⟩
    obtain ⟨L, hL⟩ := hπ.toIsPrecomplete.prec' f (fun {m n} hmn => by
      rw [Y.smodEq_span_singleton_pow_iff_dvd]
      exact (pow_dvd_pow_of_dvd hcπ m).trans ((Y.smodEq_span_singleton_pow_iff_dvd _ _ _ _).1 (hf hmn)))
    refine ⟨L, fun n => ?_⟩
    rw [Y.smodEq_span_singleton_pow_iff_dvd]
    have h1 : c ^ n ∣ f n - f (n + k * n) :=
      (Y.smodEq_span_singleton_pow_iff_dvd _ _ _ _).1 (hf (Nat.le_add_right n (k * n)))
    have h2 : π ^ (n + k * n) ∣ f (n + k * n) - L := (Y.smodEq_span_singleton_pow_iff_dvd _ _ _ _).1 (hL _)
    have h3 : c ^ n ∣ π ^ (n + k * n) := by
      refine (pow_dvd_pow_of_dvd hkc n).trans ?_
      rw [← pow_mul, mul_comm k n]
      exact pow_dvd_pow π (Nat.le_add_left _ _)
    have h4 : f n - L = (f n - f (n + k * n)) + (f (n + k * n) - L) := by ring
    rw [h4]
    exact dvd_add h1 (h3.trans h2)
  exact { toIsHausdorff := hH, toIsPrecomplete := hP }

theorem S8Alg2_proof : PadicSections.Y.UnitCongruenceContradiction.{u} := by
  intro O _ _ _ _ π c h₀ H₀ eζ N hπ hN hc0 hc hh hH he
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hH
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hc
  have hH0 : H₀ = c * (h₀ + c * r) := by linear_combination -hr
  have hu : h₀ + c * r ≠ 0 := by
    intro h0
    apply hπ
    have h5 : IsUnit (c * (-r)) := by
      rw [show c * (-r) = h₀ by linear_combination -h0]
      exact hh
    have hcu : IsUnit c := isUnit_of_mul_isUnit_left h5
    rw [← ht] at hcu
    exact isUnit_of_mul_isUnit_right hcu
  have hH0ne : H₀ ≠ 0 := by
    rw [hH0]
    exact mul_ne_zero hc0 hu
  have hNne : (N : O) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have he' : eζ - 1 ≠ 0 := sub_ne_zero.2 he
  rw [show eζ * H₀ - H₀ = (eζ - 1) * H₀ by ring]
  exact mul_ne_zero hNne (mul_ne_zero he' hH0ne)

end PadicSections
