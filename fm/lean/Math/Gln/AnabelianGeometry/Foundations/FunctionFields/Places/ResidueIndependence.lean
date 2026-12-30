import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.IntegralVariable

noncomputable section

namespace PadicSections
namespace H

open B Polynomial

section
variable {E FE : Type} [Field E] [Field FE] [Algebra E FE] [Algebra (RatFunc E) FE]
  [IsScalarTower E (RatFunc E) FE] [FiniteDimensional (RatFunc E) FE]

omit [IsScalarTower E (RatFunc E) FE] in
theorem card_le_finrank_of_residue_independent (V : HPlace E FE) {p : E[X]} (hirr : Irreducible p) {s : ℕ} (b : Fin s → FE)
    (hb : ∀ q : Fin s → E[X], V.1.valuation (∑ j, PolynomialToFunField (q j) * b j) < 1 → ∀ j, p ∣ q j) :
    s ≤ Module.finrank (RatFunc E) FE := by
  classical
  have hli : LinearIndependent (RatFunc E) b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors E[X])
      (Finset.univ : Finset (Fin s)) g
    choose q₀ hq₀ using fun i => hd i (Finset.mem_univ i)
    have hd0 : (d : E[X]) ≠ 0 := nonZeroDivisors.coe_ne_zero d
    have hq₀' : ∀ i, PolynomialToFunField (FE := FE) (q₀ i) =
        algebraMap (RatFunc E) FE (algebraMap E[X] (RatFunc E) d) * algebraMap (RatFunc E) FE (g i) := by
      intro i
      simp only [PolynomialToFunField, RingHom.comp_apply, hq₀ i, Algebra.smul_def, map_mul]
    have hsum0 : ∑ j, PolynomialToFunField (FE := FE) (q₀ j) * b j = 0 := by
      simp only [hq₀', mul_assoc, ← Finset.mul_sum]
      simp only [Algebra.smul_def] at hg
      rw [hg, mul_zero]
    have hqi₀ : q₀ i₀ ≠ 0 := by
      intro h
      have h2 := hq₀ i₀
      rw [h, map_zero, Algebra.smul_def] at h2
      exact mul_ne_zero ((map_ne_zero_iff _ (RatFunc.algebraMap_injective E)).2 hd0) hi₀ h2.symm
    obtain ⟨M, a, ha, haeq⟩ := WfDvdMonoid.max_power_factor hqi₀ hirr
    set m := Nat.findGreatest (fun m => ∀ i, p ^ m ∣ q₀ i) M with hmdef
    have hm : ∀ i, p ^ m ∣ q₀ i := Nat.findGreatest_spec (P := fun m => ∀ i, p ^ m ∣ q₀ i)
      (Nat.zero_le M) (fun i => by simp)
    have hmle : m ≤ M := Nat.findGreatest_le M
    have hm1 : ¬ ∀ i, p ^ (m + 1) ∣ q₀ i := by
      by_cases h : m + 1 ≤ M
      · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) h
      · have hmM : m = M := by omega
        intro hP
        have h2 := hP i₀
        rw [hmM, haeq, pow_succ] at h2
        exact ha ((mul_dvd_mul_iff_left (pow_ne_zero _ hirr.ne_zero)).1 h2)
    choose q hq using hm
    have hp0 : PolynomialToFunField (FE := FE) p ^ m ≠ 0 :=
      pow_ne_zero _ ((map_ne_zero_iff _ polynomialToFunField_injective).2 hirr.ne_zero)
    have hsumq : ∑ j, PolynomialToFunField (FE := FE) (q j) * b j = 0 := by
      have h2 := hsum0
      simp only [hq, map_mul, map_pow, mul_assoc, ← Finset.mul_sum] at h2
      exact (mul_eq_zero.1 h2).resolve_left hp0
    have hall := hb q (by rw [hsumq, map_zero]; exact zero_lt_one)
    exact hm1 fun i => by rw [hq i, pow_succ]; exact mul_dvd_mul_left _ (hall i)
  have := hli.fintype_card_le_finrank
  simpa using this

end
end H
end PadicSections
