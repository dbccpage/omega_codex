import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Density.SquareIntegrability
set_option autoImplicit false
open Filter Topology MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
namespace TorusDensity
variable {n : ℕ}
section
variable {D : BasedRingWithPoints n} (L : D.Lat n)
theorem J_T (d : BasedRingDeepChamberStatement) (e : L.DensityCondition) {f} (p : LaurentIntegrabilityCondition L.h f) : (J L.h (T L f)).re / Fintype.card L.W = (J L.h f).re := by
  rw [T_ap, (J_sum _ _ fun w => (J_ac (hw L d e w) p).1).2]
  simp only [fun w => (J_ac (hw L d e w) p).2]; simp
theorem bar_anti {g : WeightLaurentPolynomials n} {w : CoordinatePermutations n} (p : ac w g = (w.sign : ℤ) • g) : ac w (bar g) = (w.sign : ℤ) • bar g := by rw [ac_bar, p, map_zsmul]
theorem dvd_of {h g : WeightLaurentPolynomials n} (z : h ≠ 0) (p : LaurentIntegrabilityCondition h (g * bar g)) (k : WeightLattice n → ℤ) (e : ∀ a, (J h (tm a * (h * g))).re = k a) : h ∣ bar g := by
  have f : (Function.support k).Finite := (Filter.eventually_cofinite.1 (p.l2.2.abs.eventually_lt_const (by simp : |(0 : ℝ)| < 1))).subset fun a m x => m (by
    rw [e] at x; exact Int.abs_lt_one_iff.1 (by exact_mod_cast x))
  let q : WeightLaurentPolynomials n := ∑ a ∈ f.toFinset, k a • tm (-a)
  have c (x) : (J h (x * (h * g))).re = (q * x).coeff 0 := laurent_addHom_ext (f := .mk' (fun x => (J h (x * (h * g))).re) fun a b => by rw [add_mul, J_add (p.l2.1.mul a) (p.l2.1.mul b)]; rfl)
    (g := (Int.castAddHom ℝ).comp ((co 0).comp (.mulLeft q))) (fun a => (e a).trans (by
      show _ = (((q * tm a).coeff 0 : ℤ) : ℝ)
      simp only [coeff_mul_monomial_weight, q, co_sum, coeff_zsmul_laurent, coeff_monomial_weight]; by_cases y : k a = 0 <;> simp [y])) x
  have : g = q * bar h := eq_of_constantTerm_mul_monomial fun a => by
    have := c (bar h * tm a)
    rw [show bar h * tm a * (h * g) = h * bar h * (g * tm a) by ring, (J_H z _).2, ← mul_assoc] at this
    exact_mod_cast this
  exact ⟨bar q, by rw [this, map_mul, bar_bar, mul_comm]⟩
end
end TorusDensity
open TorusDensity in
theorem basedRingRhoStatement_of_deepChamber (d : BasedRingDeepChamberStatement) : BasedRingRhoStatement := fun n D L e => by
  obtain ⟨i, dm⟩ := dom L d e
  have c0 : (0 : ℝ) < Fintype.card L.W := by positivity
  have iu (w : L.W) : LaurentIntegrabilityCondition L.h ((w.1.sign : ℤ) • bar (ac w.1 L.h) * bar ((w.1.sign : ℤ) • bar (ac w.1 L.h))) := by
    rw [map_zsmul, smul_mul_assoc, mul_smul_comm, ss, bar_bar, ← ac_bar, ← map_mul, mul_comm, hw L d e]; simpa using (J_H L.h0 1).1
  have iv : LaurentIntegrabilityCondition L.h (bar (van n) * bar (bar (van n))) := by rwa [bar_bar, mul_comm]
  refine ⟨{
    ρ := .mk' (fun f => (J L.h (f * (van n * bar (van n)))).re / Fintype.card L.W) fun a b => by rw [add_mul, J_add (i.mul a) (i.mul b), Complex.add_re, add_div]
    dom r p := (div_le_iff₀' c0).2 (dm r p)
    sym f := ?_
    lb := ?_
    u w a := (J L.h (tm a * (L.h * (w.1.sign : ℤ) • bar (ac w.1 L.h)))).re
    u1 := ?_
    u0 w := (iu w).l2.2
    gram a c := ?_
    int k := ?_
    fin g z f := ?_
    hw w m := hw L d e ⟨w, m⟩ }⟩
  all_goals try simp only [AddMonoidHom.mk'_apply] at *
  · rw [← Complex.conj_re (J _ (f * _)), ← J_bar, map_mul, map_mul, bar_bar, mul_comm (bar (van n))]
  · obtain ⟨c, p, q⟩ := J_lb L.h0
    refine ⟨c / Fintype.card L.W, by positivity, fun f z => div_le_div_of_nonneg_right ?_ c0.le⟩
    have : f * bar f * (van n * bar (van n)) = f * van n * bar (f * van n) := by rw [map_mul]; ring
    exact this ▸ q _ (mul_ne_zero z gl_alt.2.1) (this ▸ i.mul _)
  · ext a
    rw [Subgroup.coe_one, ac_one, map_one, Units.val_one, one_smul, mul_comm, (J_H L.h0 _).2, coeff_monomial_weight, Pi.single_apply]; split_ifs <;> simp
  · have s := J_sum Finset.univ _ fun w : L.W => (iu w).l2.1.mul (tm (a - c ∘ w.1.symm))
    rw [show L.j (tm a) * bar (L.j (tm c)) * (van n * bar (van n)) = van n * L.j (tm a) * bar (van n * L.j (tm c)) by rw [map_mul]; ring,
      j_anti L fun w => bar_anti (alt_anti L _ w), ← Complex.re_sum, ← s.2, ← J_T L d e s.1, hj, map_sum bar, Finset.mul_sum]
    congr 4; refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_zsmul, map_mul, map_mul, permAct_monomial, bar_monomial₂, sub_eq_add_neg, monomial_add_weight, zsmul_eq_mul, zsmul_eq_mul]; ring
  · choose k k' using k
    simpa using dvd_of L.h0 iv k fun a => by
      rw [← k' a, ← J_T L d e (iv.l2.1.mul _), ← mul_assoc (L.j _), mul_comm (L.j _), j_anti L fun w => bar_anti (ac_van _), mul_left_comm, mul_assoc]
  · rw [Nat.card_eq_fintype_card, mul_div_cancel₀ _ c0.ne', show f * (van n * bar (van n)) = L.h * bar L.h * (g * bar g * f) by rw [z, map_mul]; ring, (J_H L.h0 _).2]; simp
end UnramifiedPlaces.BasedRingRigidity
