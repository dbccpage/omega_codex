import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HeightsConstantTerms

open Polynomial

namespace GeneralLinearForms.GodementJacquet.EigenvectorExistence

theorem aux (V : Type) [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) (A : Set V) (hA : ∃ x ∈ A, x ≠ 0) :
    ∀ (n : ℕ) (P : Polynomial ℂ), P.natDegree = n → P ≠ 0 → (∀ x ∈ A, Polynomial.aeval T P x = 0) →
      ∃ (Q : Polynomial ℂ) (c : ℂ), (∃ x ∈ A, Polynomial.aeval T Q x ≠ 0) ∧
        ∀ x ∈ A, T (Polynomial.aeval T Q x) = c • Polynomial.aeval T Q x := by
  intro n
  induction n with
  | zero =>
    intro P hd hP h
    exfalso
    obtain ⟨x, hx, hx0⟩ := hA
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd] at h hP
    have h1 := h x hx
    rw [Polynomial.aeval_C, Module.algebraMap_end_apply] at h1
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact hP (by rw [h2, Polynomial.C_0])
    · exact hx0 h2
  | succ n ih =>
    intro P hd hP h
    have hdeg : P.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hP, hd]; exact_mod_cast Nat.succ_ne_zero n
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P hdeg
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.2 hc
    have hQ0 : Q ≠ 0 := fun h0 => hP (by rw [hQ, h0, mul_zero])
    have hQd : Q.natDegree = n := by
      have := congrArg Polynomial.natDegree hQ
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hQ0, Polynomial.natDegree_X_sub_C, hd] at this
      omega
    by_cases hz : ∀ x ∈ A, Polynomial.aeval T Q x = 0
    · exact ih Q hQd hQ0 hz
    · push Not at hz
      refine ⟨Q, c, hz, fun x hx => ?_⟩
      have h1 := h x hx
      rw [hQ, map_mul, Module.End.mul_apply, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
        Module.algebraMap_end_apply] at h1
      exact sub_eq_zero.1 h1

theorem main : St_eig := fun V _ _ T A P hP hA h => aux V T A hA _ P rfl hP h

end GeneralLinearForms.GodementJacquet.EigenvectorExistence
