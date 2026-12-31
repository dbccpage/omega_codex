import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs

noncomputable section

open Polynomial


namespace PadicSections
namespace K

universe u

variable {Om F : Type u} [Field Om] [Field F] [Algebra Om F]

theorem S4Nrm1_cst (V : B.HPlace Om F) (c : Om) (h : V.1.valuation (algebraMap Om F c) < 1) :
    c = 0 := by
  by_contra hc
  have h1 : V.1.valuation (algebraMap Om F c⁻¹) ≤ 1 :=
    (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have h2 := mul_lt_one_of_lt_of_le h h1
  rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one] at h2
  exact lt_irrefl _ h2

theorem S4Nrm1_le1 (V : B.HPlace Om F) (z : F) (c : Om)
    (hz : V.1.valuation (z - algebraMap Om F c) < 1) : V.1.valuation z ≤ 1 := by
  have e : z = (z - algebraMap Om F c) + algebraMap Om F c := by ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le hz.le ?_)
  exact (V.1.valuation_le_one_iff _).2 (V.2.1 c)

theorem S4Nrm1_poly (V : B.HPlace Om F) (z : F) (c : Om)
    (hz : V.1.valuation (z - algebraMap Om F c) < 1) (p : Om[X]) :
    V.1.valuation (aeval z p - algebraMap Om F (p.eval c)) < 1 := by
  have hz1 := S4Nrm1_le1 V z c hz
  have hc : ∀ d : Om, V.1.valuation (algebraMap Om F d) ≤ 1 :=
    fun d => (V.1.valuation_le_one_iff _).2 (V.2.1 d)
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have e : aeval z (p + q) - algebraMap Om F ((p + q).eval c) =
        (aeval z p - algebraMap Om F (p.eval c)) + (aeval z q - algebraMap Om F (q.eval c)) := by
      simp only [map_add, eval_add]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hp hq)
  | monomial n a hp =>
    have e : aeval z (C a * X ^ (n + 1)) - algebraMap Om F ((C a * X ^ (n + 1)).eval c) =
        (aeval z (C a * X ^ n) - algebraMap Om F ((C a * X ^ n).eval c)) * z +
          algebraMap Om F ((C a * X ^ n).eval c) * (z - algebraMap Om F c) := by
      simp only [map_mul, map_pow, aeval_C, aeval_X, eval_mul, eval_C, eval_pow, eval_X, pow_succ]
      ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]; exact mul_lt_one_of_lt_of_le hp hz1
    · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hz (hc _)

theorem S4Nrm1_uniq (V : B.HPlace Om F) (z : F) (c c' : Om)
    (h : V.1.valuation (z - algebraMap Om F c) < 1)
    (h' : V.1.valuation (z - algebraMap Om F c') < 1) : c = c' := by
  have e : algebraMap Om F (c' - c) = (z - algebraMap Om F c) - (z - algebraMap Om F c') := by
    rw [map_sub]; ring
  have h2 : V.1.valuation (algebraMap Om F (c' - c)) < 1 := by
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h h')
  exact (sub_eq_zero.1 (S4Nrm1_cst V _ h2)).symm

end K
end PadicSections

end
