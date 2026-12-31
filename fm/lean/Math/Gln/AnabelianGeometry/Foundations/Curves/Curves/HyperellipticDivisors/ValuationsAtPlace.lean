import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace HyperellipticPrincipalDivisors

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem unif_val (V : B.HPlace K F) {t t' : F} (ht : B.IsUnif V t) (ht' : B.IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem val_eq_one (V : B.HPlace K F) {a : F} (ha : a ∈ V.1) (ha' : a⁻¹ ∈ V.1) (h0 : a ≠ 0) :
    V.1.valuation a = 1 := by
  have h1 := (V.1.valuation_le_one_iff a).2 ha
  have h2 := (V.1.valuation_le_one_iff _).2 ha'
  have e : V.1.valuation a * V.1.valuation a⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = V.1.valuation a * V.1.valuation a⁻¹ := e.symm
    _ ≤ V.1.valuation a := mul_le_of_le_one_right' h2

theorem const_val (V : B.HPlace K F) {c : K} (hc : c ≠ 0) :
    V.1.valuation (algebraMap K F c) = 1 := by
  refine val_eq_one V (V.2.1 c) ?_ (by simpa using hc)
  rw [← map_inv₀]; exact V.2.1 _

theorem aeval_mem (V : B.HPlace K F) {z : F} (hz : z ∈ V.1) (r : K[X]) : aeval z r ∈ V.1 := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact V.1.add_mem _ _ hp hq
  | monomial n c =>
    rw [aeval_monomial]; exact V.1.mul_mem _ _ (V.2.1 c) (V.1.pow_mem hz n)

theorem mem_of_sub (V : B.HPlace K F) {z : F} {a : K}
    (hz : V.1.valuation (z - algebraMap K F a) < 1) : z ∈ V.1 := by
  have e : z = (z - algebraMap K F a) + algebraMap K F a := by ring
  rw [e]
  exact V.1.add_mem _ _ ((V.1.valuation_le_one_iff _).1 hz.le) (V.2.1 a)

theorem val_aeval (V : B.HPlace K F) {z : F} {a : K}
    (hz : V.1.valuation (z - algebraMap K F a) < 1) {r : K[X]} (hr : r ≠ 0) :
    V.1.valuation (aeval z r) = V.1.valuation (z - algebraMap K F a) ^ rootMultiplicity a r := by
  obtain ⟨r1, hr1, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hr a
  have hzV := mem_of_sub V hz
  have h1 : V.1.valuation (aeval z r1) = 1 := by
    have hev : r1.eval a ≠ 0 := fun h => hnd (dvd_iff_isRoot.2 h)
    obtain ⟨q, hq⟩ : X - C a ∣ r1 - C (r1.eval a) := dvd_iff_isRoot.2 (by simp)
    have e : aeval z r1 - algebraMap K F (r1.eval a) = (z - algebraMap K F a) * aeval z q := by
      have := congrArg (aeval z) hq
      simpa [map_sub, map_mul] using this
    rw [← const_val V hev]
    apply Valuation.map_eq_of_sub_lt
    rw [e, map_mul, const_val V hev]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.1.valuation_le_one_iff _).2 (aeval_mem V hzV q))) hz
  have e2 : aeval z r = (z - algebraMap K F a) ^ rootMultiplicity a r * aeval z r1 := by
    conv_lhs => rw [hr1]
    simp
  rw [e2, map_mul, map_pow, h1, mul_one]

end HyperellipticPrincipalDivisors
end K
end PadicSections
