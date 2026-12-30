import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

universe u

open Polynomial

namespace PadicSections
namespace Z

open B

theorem isDivOf_root_of_isDivOf_nsmul {K L : Type u} [Field K] [Field L] [Algebra K L] {a b : L}
    {D : HDiv K L} {p : ℕ} (hp : p ≠ 0) (hb : b ^ p = a) (hD : IsDivOf K L a (p • D)) :
    IsDivOf K L b D := by
  intro V t ht
  apply pow_left_injective hp
  show V.1.valuation b ^ p = (V.1.valuation t ^ D V) ^ p
  rw [← map_pow, hb, hD V t ht, ← zpow_natCast (V.1.valuation t ^ D V), ← zpow_mul]
  congr 1
  simp [mul_comm]

theorem div_mem_place_of_isDivOf {K L : Type u} [Field K] [Field L] [Algebra K L] {a b : L}
    {D : HDiv K L} (hb0 : b ≠ 0) (ha : IsDivOf K L a D) (hb : IsDivOf K L b D)
    (V : HPlace K L) (hU : ∃ t : L, IsUnif V t) : a / b ∈ V.1 := by
  have hne : V.1.valuation b ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact hb0
  obtain ⟨t, ht⟩ := hU
  rw [← V.1.valuation_le_one_iff, map_div₀, ha V t ht, ← hb V t ht, div_self hne]

theorem irreducible_X_pow_sub_C_of_finrank_eq₂ {F F' : Type u} [Field F] [Field F'] [Algebra F F'] {N : ℕ}
    (hN : N ≠ 0) {y : F'} {f : F} (hy : y ^ N = algebraMap F F' f)
    (hgen : Algebra.adjoin F {y} = ⊤) (hdeg : Module.finrank F F' = N) :
    Irreducible (X ^ N - C f) := by
  have : Module.Finite F F' := Module.finite_of_finrank_pos (by omega)
  have hint : IsIntegral F y := IsIntegral.of_finite F y
  have h0 : aeval y (X ^ N - C f) = 0 := by
    simp [hy]
  have hdvd := minpoly.dvd F y h0
  have htop : IntermediateField.adjoin F {y} = ⊤ := by
    apply IntermediateField.toSubalgebra_injective
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hgen,
      IntermediateField.top_toSubalgebra]
  have hfr := IntermediateField.adjoin.finrank hint
  rw [htop, IntermediateField.finrank_top', hdeg] at hfr
  have heq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    (monic_X_pow_sub_C f hN) hdvd (by rw [natDegree_X_pow_sub_C, hfr])
  rw [heq]
  exact minpoly.irreducible hint

end Z
end PadicSections
