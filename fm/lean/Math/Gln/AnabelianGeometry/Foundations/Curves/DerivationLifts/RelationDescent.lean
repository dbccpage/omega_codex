import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.Statements

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

open MvPolynomial in
theorem aeval_eq_sum_support_coeff_mul_prod {R F : Type} [CommRing R] [Field F] [Algebra R F] (v : Fin 2 → F)
    (Q : MvPolynomial (Fin 2) R) :
    aeval v Q = ∑ m ∈ Q.support, algebraMap R F (Q.coeff m) * m.prod (fun j k => v j ^ k) := by
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial]

open MvPolynomial in
theorem exists_relation_descent_of_linearDisjoint {K Ω F : Type} [Field K] [Field Ω] [Field F] [Algebra K Ω] [Algebra Ω F]
    [Algebra K F] [IsScalarTower K Ω F] (F₀ : Subfield F)
    (hlin : ∀ (n : ℕ) (x : Fin n → F), (∀ i, x i ∈ F₀) → LinearIndependent K x → LinearIndependent Ω x)
    (v : Fin 2 → F) (hv : ∀ j, v j ∈ F₀) (Q : MvPolynomial (Fin 2) Ω) (hQ : Q ≠ 0)
    (hQv : aeval v Q = 0) :
    ∃ P : MvPolynomial (Fin 2) K, P ≠ 0 ∧ P.support ⊆ Q.support ∧ aeval v P = 0 := by
  set s := Q.support
  let e : Fin s.card ≃ s := s.equivFin.symm
  let x : Fin s.card → F := fun i => (e i : Fin 2 →₀ ℕ).prod (fun j k => v j ^ k)
  have hx : ∀ i, x i ∈ F₀ := fun i => by
    simp only [x, Finsupp.prod]
    exact prod_mem fun j _ => pow_mem (hv j) _
  have hsum : ∀ (R : Type) [CommRing R] [Algebra R F] (g : Fin s.card → R),
      ∑ i, g i • x i = ∑ i, algebraMap R F (g i) * x i := fun R _ _ g => by
    simp only [Algebra.smul_def]
  obtain ⟨m₀, hm₀⟩ : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => hQ (support_eq_empty.mp h))
  by_cases hK : LinearIndependent K x
  · exfalso
    have hΩ := hlin _ x hx hK
    rw [Fintype.linearIndependent_iff] at hΩ
    have h0 := hΩ (fun i => Q.coeff (e i)) (by
      rw [hsum Ω, ← hQv, aeval_eq_sum_support_coeff_mul_prod v Q]
      rw [← Finset.sum_coe_sort s]
      exact (Equiv.sum_comp e (fun m : s => algebraMap Ω F (Q.coeff m) *
        (m : Fin 2 →₀ ℕ).prod (fun j k => v j ^ k))))
    have := h0 (e.symm ⟨m₀, hm₀⟩)
    simp only [Equiv.apply_symm_apply] at this
    exact (CompatibilityTheory.MvPolynomial.mem_support_iff.mp hm₀) this
  · rw [Fintype.not_linearIndependent_iff] at hK
    obtain ⟨g, hg, i₀, hi₀⟩ := hK
    refine ⟨∑ i, monomial (e i : Fin 2 →₀ ℕ) (g i), ?_, ?_, ?_⟩
    · intro hP
      have hc := congrArg (coeff (e i₀ : Fin 2 →₀ ℕ)) hP
      rw [CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_zero, Finset.sum_eq_single i₀] at hc
      · rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_pos rfl] at hc; exact hi₀ hc
      · intro b _ hb
        rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg]
        intro h; exact hb (e.injective (Subtype.ext h))
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro m hm
      have := support_sum hm
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at this
      obtain ⟨i, hi⟩ := this
      have := support_monomial_subset hi
      rw [Finset.mem_singleton] at this
      rw [this]; exact (e i).2
    · rw [map_sum]
      simp only [aeval_monomial]
      rw [← hg, hsum K]

end PadicSections.G.Mv
