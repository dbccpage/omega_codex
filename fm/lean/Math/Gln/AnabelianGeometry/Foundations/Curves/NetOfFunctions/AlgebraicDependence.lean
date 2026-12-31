import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G
open MvPolynomial

theorem exists_eq_pow_char_of_pderiv_eq_zero {k : Type} [Field k] [IsAlgClosed k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (P : MvPolynomial (Fin 2) k) (h : ∀ i, pderiv i P = 0) : ∃ Q : MvPolynomial (Fin 2) k, P = Q ^ p := by
  have hdiv : ∀ m ∈ P.support, ∀ i, p ∣ m i := by
    intro m hm i
    by_contra hnd
    have hmi : 0 < m i := Nat.pos_of_ne_zero fun h0 => hnd (h0 ▸ dvd_zero p)
    set m' := m - Finsupp.single i 1
    have hm' : m' + Finsupp.single i 1 = m := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [m']; omega
      · simp [m', Ne.symm hj]
    have hc := CompatibilityTheory.MvPolynomial.coeff_pderiv (i := i) P m'
    rw [h i, CompatibilityTheory.MvPolynomial.coeff_zero, hm'] at hc
    have hmi' : (m' i : k) + 1 = (m i : k) := by
      rw [← hm']; simp
    rw [hmi'] at hc
    have h1 : coeff m P ≠ 0 := CompatibilityTheory.MvPolynomial.mem_support_iff.1 hm
    have h2 : (m i : k) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff k p]; exact hnd
    exact mul_ne_zero h1 h2 hc.symm
  let Q' : MvPolynomial (Fin 2) k := ∑ m ∈ P.support,
    monomial (Finsupp.mapRange (fun e => e / p) (Nat.zero_div p) m) (coeff m P)
  have hQ' : expand p Q' = P := by
    conv_rhs => rw [P.as_sum]
    simp only [Q', map_sum, expand_monomial]
    refine Finset.sum_congr rfl fun m hm => ?_
    have : p • Finsupp.mapRange (fun e => e / p) (Nat.zero_div p) m = m := by
      ext j; simp [Nat.mul_div_cancel' (hdiv m hm j)]
    rw [this]
  refine ⟨map (frobeniusEquiv k p).symm.toRingHom Q', ?_⟩
  rw [← map_frobenius_expand p, ← map_expand, map_map]
  have : (frobenius k p).comp (frobeniusEquiv k p).symm.toRingHom = RingHom.id k := by
    ext a; simp
  rw [this, map_id, hQ']

theorem totalDegree_pow_eq_mul {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) (hQ : Q ≠ 0) (n : ℕ) :
    (Q ^ n).totalDegree = n * Q.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero n hQ) hQ, ih]; ring

open IntermediateField.algebraAdjoinAdjoin in
theorem exists_aeval_eq_zero_of_isFunField {k F : Type} [Field k] [Field F] [Algebra k F] (hF : PadicSections.B.IsFunField k F)
    (x : Fin 2 → F) : ∃ P : MvPolynomial (Fin 2) k, P ≠ 0 ∧ aeval x P = 0 := by
  obtain ⟨-, ⟨z, hz, hza⟩, -⟩ := hF
  have hr : Set.range ![z] = {z} := by simp
  have hbx : IsTranscendenceBasis k ![z] := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_iff_transcendental.mpr hz, ?_⟩
    rw [hr]
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin k {z}) (IntermediateField.adjoin k {z}) F
  have htr : Algebra.trdeg k F = 1 := by
    have h := hbx.lift_cardinalMk_eq_trdeg
    simpa [eq_comm] using h
  by_contra hne
  have hind : AlgebraicIndependent k x := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra h0
    exact hne ⟨P, h0, hP⟩
  have h := hind.cardinalMk_le_trdeg
  rw [htr] at h
  simp at h

end G
end PadicSections
