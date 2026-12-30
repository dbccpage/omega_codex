import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.RelationUniqueness

open Polynomial

namespace GeneralLinearForms.Proofs₂.CayleyPolynomialRelation

lemma evalP (r : Multiset ℂ) (s : ℂ) :
    ((r.map fun z => (X : ℂ[X]) - C z).prod).eval s = (r.map fun z => s - z).prod := by
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  simp

theorem main : GeneralLinearForms.CayleyRelation.ProportionalPolynomialsSameRoots := by
  intro r r' c S hS h
  have hp : (r.map fun z => (X : ℂ[X]) - C z).prod = C c * (r'.map fun z => (X : ℂ[X]) - C z).prod := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (hS.mono ?_)
    intro s hs
    simp only [Set.mem_setOf_eq, Polynomial.eval_mul, Polynomial.eval_C, evalP]
    exact h s hs
  have hc : c ≠ 0 := by
    rintro rfl
    have h1 := Polynomial.monic_multiset_prod_of_monic r (fun z => (X : ℂ[X]) - C z) (fun z _ => Polynomial.monic_X_sub_C z)
    rw [hp] at h1
    simp at h1
  have := congrArg Polynomial.roots hp
  rwa [Polynomial.roots_C_mul _ hc, Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this

end GeneralLinearForms.Proofs₂.CayleyPolynomialRelation
