import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrimeDegreeFunction.PoleAtFixedPlace

namespace PadicSections
namespace G

open B Polynomial

section
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] {n : ℕ} {f : F}
  (C : KummerCover k F n f)

theorem exists_eigenfunction_of_prime_degree (hga : GenusUpperBoundTwoFunctions) (hE : IsFunField k C.E)
    (hdegE : ∀ W : HPlace k C.E, W.deg = 1) {m : ℕ} (hm : m.Prime) {g : ℤ} (hRR : HasRiemannRochGenus k C.E g)
    (hg : ((m : ℤ) - 1) ^ 2 < g) (hnk : (n : k) ≠ 0) (hnm : ¬ n ∣ m)
    (hfin : Module.finrank F C.E = n) (ta : C.E ≃ₐ[F] C.E) (hpow : ta ^ n = 1)
    (hfix : ∀ x, ta x = x → ∃ a : F, algebraMap F C.E a = x)
    (W0 : HPlace k C.E) (hfixW : ∀ x, x ∈ W0.1 ↔ ta x ∈ W0.1)
    {z : C.E} (hz : FunctionFieldElementDegree k C.E z = m) :
    ∃ (z2 : C.E) (a : k), FunctionFieldElementDegree k C.E z2 = m ∧ z2 ∉ W0.1 ∧ a ≠ 1 ∧
      ta z2 = algebraMap k C.E a * z2 := by
  classical
  have hEtr : ∃ x : C.E, Transcendental k x := by
    obtain ⟨x, hx, -⟩ := hE.2.1; exact ⟨x, hx⟩
  have hm0 : m ≠ 0 := hm.ne_zero
  obtain ⟨z1, hz1, hz1W⟩ : ∃ z1 : C.E, FunctionFieldElementDegree k C.E z1 = m ∧ z1 ∉ W0.1 := by
    by_cases hzW : z ∈ W0.1
    · obtain ⟨c, hc⟩ := exists_valuation_sub_const_lt_one_of_deg_one₂ W0 (hdegE W0) hzW
      have hzc : z - algebraMap k C.E c ≠ 0 := by
        intro h
        have htr := transcendental_of_functionDegree_ne_zero hEtr (show FunctionFieldElementDegree k C.E z ≠ 0 by rw [hz]; exact hm0)
        apply htr
        rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap c
      refine ⟨(z - algebraMap k C.E c)⁻¹, by rw [functionDegree_inv, functionDegree_sub_const, hz], ?_⟩
      exact (valuation_lt_one_iff_inv_notMem₁₀ _ hzc).1 hc
    · exact ⟨z, hz, hzW⟩
  have hz1transcendental : Transcendental k z1 := transcendental_of_functionDegree_ne_zero hEtr (by rw [hz1]; exact hm0)
  have hz10 : z1 ≠ 0 := fun h => hz1W (h ▸ W0.1.zero_mem)
  set w := ta z1 with hw_def
  have hw : FunctionFieldElementDegree k C.E w = m := by
    rw [hw_def, ← AlgEquiv.restrictScalars_apply k ta, functionDegree_algEquiv, hz1]
  have hK : IntermediateField.adjoin k ({z1, w} : Set C.E) ≠ ⊤ := by
    intro h
    have := hga k C.E hE m z1 w g hz1 hw h hRR
    linarith
  obtain ⟨hwz, hzw⟩ := mem_adjoin_of_prime_degree_of_adjoin_ne_top hz1 hw hm hK
  obtain ⟨p, q, hq0, hp1, hq1, hpq⟩ := exists_mobius_of_adjoin_eq hz1transcendental hwz hzw
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one hp1,
    Polynomial.eq_X_add_C_of_natDegree_le_one hq1] at hpq
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hpq
  have hwW : w ∉ W0.1 := fun h => hz1W ((hfixW z1).2 h)
  have hq1z : q.coeff 1 = 0 := by
    by_contra hq1'
    set u := z1⁻¹ with hu_def
    have hu : W0.1.valuation u < 1 := by
      rw [valuation_lt_one_iff_inv_notMem₁₀ _ (inv_ne_zero hz10), inv_inv]; exact hz1W
    have huW : u ∈ W0.1 := (W0.1.valuation_le_one_iff u).1 hu.le
    have hden := valuation_const_add_eq_one C W0 hq1' (u := algebraMap k C.E (q.coeff 0) * u) (by
      rw [Valuation.map_mul]
      calc _ ≤ 1 * W0.1.valuation u := by
            gcongr; exact (W0.1.valuation_le_one_iff _).2 (W0.2.1 _)
        _ < 1 := by rw [one_mul]; exact hu)
    set den := algebraMap k C.E (q.coeff 1) + algebraMap k C.E (q.coeff 0) * u with hden_def
    have hden0 : den ≠ 0 := by intro h; rw [h, map_zero] at hden; exact zero_ne_one hden
    have heq : w = (algebraMap k C.E (p.coeff 1) + algebraMap k C.E (p.coeff 0) * u) * den⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hden0]
      have h1 : w * den = (w * (algebraMap k C.E (q.coeff 1) * z1 + algebraMap k C.E (q.coeff 0)))
          * u := by
        rw [hden_def, hu_def]; field_simp
      rw [h1, hpq, hu_def]; field_simp
    apply hwW
    rw [heq]
    refine W0.1.mul_mem _ _ (W0.1.add_mem _ _ (W0.2.1 _) (W0.1.mul_mem _ _ (W0.2.1 _) huW)) ?_
    exact ((valuation_eq_one_iff_mem_and_inv_mem₁₉ _ hden0).1 hden).2
  have hq0' : q.coeff 0 ≠ 0 := by
    intro h; apply hq0
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hq1, hq1z, h]; simp
  rw [hq1z, map_zero, zero_mul, zero_add] at hpq
  set a := p.coeff 1 / q.coeff 0 with ha_def
  set b := p.coeff 0 / q.coeff 0 with hb_def
  have hq0E : algebraMap k C.E (q.coeff 0) ≠ 0 := (_root_.map_ne_zero _).2 hq0'
  have hwab : w = algebraMap k C.E a * z1 + algebraMap k C.E b := by
    have h1 : w = (algebraMap k C.E (p.coeff 1) * z1 + algebraMap k C.E (p.coeff 0)) /
        algebraMap k C.E (q.coeff 0) := by
      rw [← hpq]; field_simp
    rw [h1, ha_def, hb_def, map_div₀, map_div₀]; field_simp
  have ha1 : a ≠ 1 := by
    intro ha
    rw [ha, map_one, one_mul] at hwab
    have h1 := aut_pow_apply_of_eq_add_const C hwab n
    rw [hpow, AlgEquiv.one_apply] at h1
    have h2 : algebraMap k C.E (n * b) = 0 := by linear_combination h1.symm
    rw [map_eq_zero_iff _ (algebraMap k C.E).injective, mul_eq_zero] at h2
    have hb : b = 0 := h2.resolve_left hnk
    rw [hb, map_zero, add_zero] at hwab
    obtain ⟨a0, ha0⟩ := hfix z1 (by rw [← hw_def]; exact hwab)
    apply hnm
    have := finrank_dvd_functionDegree_algebraMap (k := k) (E := C.E) a0
    rw [ha0, hz1, hfin] at this
    exact this
  set c := b / (1 - a) with hc_def
  have h1a : (1 : k) - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha1)
  refine ⟨z1 - algebraMap k C.E c, a, by rw [functionDegree_sub_const, hz1], ?_, ha1, ?_⟩
  · intro h
    apply hz1W
    have := W0.1.add_mem _ _ h (W0.2.1 c)
    simpa using this
  · rw [map_sub, cyclicCover_aut_const, ← hw_def, hwab]
    have hc : b = c - a * c := by rw [hc_def]; field_simp
    rw [hc, map_sub, map_mul]; ring

end

end G
end PadicSections
