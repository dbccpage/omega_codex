import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.LinesInfinite

namespace PadicSections
namespace G

theorem exists_zariski_dense_level_set {k : Type} [Field k] [Infinite k] {A' : Type} (t : (Fin 3 → k) → A')
    (q : MvPolynomial (Fin 3) k) (Sg : Set A') (hq : q ≠ 0) (hSg : Sg.Finite)
    (hts : ∀ s, MvPolynomial.eval s q ≠ 0 → t s ∈ Sg) :
    ∃ σ : A', ∀ P : MvPolynomial (Fin 3) k, P ≠ 0 → ∃ s, t s = σ ∧ MvPolynomial.eval s P ≠ 0 := by
  by_contra hne
  push Not at hne
  choose P hP0 hPv using hne
  have hQ : q * ∏ σ ∈ hSg.toFinset, P σ ≠ 0 :=
    mul_ne_zero hq (Finset.prod_ne_zero_iff.mpr fun σ _ => hP0 σ)
  apply hQ
  apply MvPolynomial.funext
  intro s
  rw [map_mul, map_prod, map_zero]
  by_cases hs : MvPolynomial.eval s q = 0
  · rw [hs, zero_mul]
  · rw [Finset.prod_eq_zero (i := t s) (hSg.mem_toFinset.mpr (hts s hs)) (hPv _ s rfl), mul_zero]

theorem vectorNetData_red_of_eval_denominator_ne_zero {k : Type} [Field k] (N : VectorNetData k) (s : Fin 3 → k)
    (hs : MvPolynomial.eval s N.De ≠ 0) : N.Red s := by
  obtain ⟨d, hd2, hd⟩ := N.Form_homogeneous_degree
  by_contra hr
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hs
    have h0 := homogeneousEvalSmul_holds k N.De d hd 0 0
    rw [smul_zero, zero_pow (by omega), zero_mul] at h0
    exact h0
  obtain ⟨x, c, rfl⟩ := N.nonred s hs0 hr
  apply hs
  rw [homogeneousEvalSmul_holds k N.De d hd c (N.sx x), N.Form_vanishes_at_point, mul_zero]

end G
end PadicSections
