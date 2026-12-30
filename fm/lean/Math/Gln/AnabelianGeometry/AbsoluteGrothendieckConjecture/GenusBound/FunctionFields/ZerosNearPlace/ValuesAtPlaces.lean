import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.ResidueSum
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Values

namespace AbsoluteGrothendieck.W83.GenusFunctionFields
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology

section
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {F : Type} [Field F] [Algebra (RatFunc K) F]
  [FiniteDimensional (RatFunc K) F] [Algebra K F] [IsScalarTower K (RatFunc K) F]

theorem ne_uniq (Q : Place K F) {f : F} {c d : K} (hc : Q.1.valuation (f - algebraMap K F c) < 1)
    (hd : Q.1.valuation (f - algebraMap K F d) < 1) : c = d := by
  by_contra h
  have h1 : Q.1.valuation (algebraMap K F (d - c)) < 1 := by
    have e : algebraMap K F (d - c) = (f - algebraMap K F c) - (f - algebraMap K F d) := by
      rw [map_sub]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hc hd)
  have h2 := valuation_eq_one_of_sub_const_lt_one Q (a := algebraMap K F (d - c)) (c := d - c) (sub_ne_zero.mpr (Ne.symm h))
    (by simp)
  exact absurd h2 h1.ne

theorem ne_add (Q : Place K F) {f g : F} {c d : K} (hc : Q.1.valuation (f - algebraMap K F c) < 1)
    (hd : Q.1.valuation (g - algebraMap K F d) < 1) :
    Q.1.valuation (f + g - algebraMap K F (c + d)) < 1 := by
  have e : f + g - algebraMap K F (c + d) = (f - algebraMap K F c) + (g - algebraMap K F d) := by
    rw [map_add]; ring
  rw [e]
  exact Valuation.map_add_lt _ hc hd

theorem ne_neg (Q : Place K F) {f : F} {c : K} (hc : Q.1.valuation (f - algebraMap K F c) < 1) :
    Q.1.valuation (-f - algebraMap K F (-c)) < 1 := by
  have e : -f - algebraMap K F (-c) = -(f - algebraMap K F c) := by rw [map_neg]; ring
  rw [e, Valuation.map_neg]; exact hc

theorem ne_mul (Q : Place K F) {f g : F} {c d : K} (hc : Q.1.valuation (f - algebraMap K F c) < 1)
    (hd : Q.1.valuation (g - algebraMap K F d) < 1) :
    Q.1.valuation (f * g - algebraMap K F (c * d)) < 1 := by
  have e : f * g - algebraMap K F (c * d) =
      (f - algebraMap K F c) * g + algebraMap K F c * (g - algebraMap K F d) := by
    rw [map_mul]; ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_le_one_of_sub_const_lt_one Q hd)) hc
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((Q.1.valuation_le_one_iff _).2 (Q.2.1 c))) hd

theorem ne_inv (Q : Place K F) {f : F} {c : K} (hc0 : c ≠ 0) (hc : Q.1.valuation (f - algebraMap K F c) < 1) :
    Q.1.valuation (f⁻¹ - algebraMap K F c⁻¹) < 1 := by
  have hf1 : Q.1.valuation f = 1 := valuation_eq_one_of_sub_const_lt_one Q hc0 hc
  have hf0 : f ≠ 0 := by
    rintro rfl; rw [map_zero] at hf1; exact zero_ne_one hf1
  have hc1 : Q.1.valuation (algebraMap K F c) = 1 := valuation_eq_one_of_sub_const_lt_one Q hc0 (by simp)
  have hc0' : algebraMap K F c ≠ 0 := (map_ne_zero _).mpr hc0
  rw [map_inv₀, inv_sub_inv hf0 hc0', map_div₀, map_mul, hf1, hc1, mul_one, div_one,
    Valuation.map_sub_swap]
  exact hc

theorem ne_inv_zero (Q : Place K F) {f : F} (hf : f ∉ Q.1) :
    Q.1.valuation (f⁻¹ - algebraMap K F 0) < 1 := by
  rw [map_zero, sub_zero, map_inv₀]
  have h1 : 1 < Q.1.valuation f := by
    rw [← not_le, Q.1.valuation_le_one_iff]; exact hf
  exact inv_lt_one_of_one_lt₀ h1

end

end AbsoluteGrothendieck.W83.GenusFunctionFields
