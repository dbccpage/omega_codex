import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.HeckePolynomials

open MvPolynomial
namespace GeneralLinearForms.Proofs₂.ElementarySymmetricPoint

theorem dep {ι κ : Type} [Fintype ι] [Fintype κ] (h : Fintype.card ι < Fintype.card κ)
    (v : κ → MvPolynomial ι ℂ) : ∃ P : MvPolynomial κ ℂ, P ≠ 0 ∧ aeval v P = 0 := by
  by_contra hc
  have hi : AlgebraicIndependent ℂ v :=
    algebraicIndependent_iff.2 fun p hp => by_contra fun h0 => hc ⟨p, h0, hp⟩
  have := hi.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain] at this
  simp only [Cardinal.mk_fintype, Cardinal.lift_natCast, Nat.cast_le] at this
  omega

theorem esymm_smul (a : ℂ) (s : Multiset ℂ) (k : ℕ) :
    (s.map (fun x => a * x)).esymm k = a ^ k * s.esymm k := by
  rw [Multiset.esymm, Multiset.esymm, ← Multiset.sum_map_mul_left, Multiset.powersetCard_map,
    Multiset.map_map, Multiset.map_congr rfl]
  intro x hx
  rw [Function.comp_apply, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    (Multiset.mem_powersetCard.mp hx).2, Multiset.map_id']

theorem coeff_key {κ : Type} (c : κ → ℂ) (w : κ → ℕ) (d : ℕ) (P : MvPolynomial κ ℂ) :
    (aeval (fun k => Polynomial.C (c k) * Polynomial.X ^ (w k)) P : Polynomial ℂ).coeff d
      = eval c (weightedHomogeneousComponent w d P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    have h1 : (aeval (fun k => Polynomial.C (c k) * Polynomial.X ^ (w k)) (monomial u a) : Polynomial ℂ)
        = Polynomial.C (a * u.prod fun i k => c i ^ k) * Polynomial.X ^ (Finsupp.weight w u) := by
      rw [aeval_monomial, Finsupp.weight_apply]
      simp only [mul_pow, Finsupp.prod_mul, Finsupp.prod, Finsupp.sum, map_mul, map_prod, map_pow,
        ← pow_mul, Finset.prod_pow_eq_pow_sum, smul_eq_mul, Polynomial.algebraMap_eq]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      simp only [mul_comm (u _)]
      ring
    rw [h1, Polynomial.coeff_C_mul_X_pow]
    by_cases h : d = Finsupp.weight w u
    · subst h
      rw [if_pos rfl, (isWeightedHomogeneous_monomial w u a rfl).weightedHomogeneousComponent_same,
        eval_monomial]
    · rw [if_neg h, (isWeightedHomogeneous_monomial w u a rfl).weightedHomogeneousComponent_ne d
        h, map_zero]
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]

theorem comp_vanish {κ : Type} (w : κ → ℕ) (P : MvPolynomial κ ℂ) (c : κ → ℂ)
    (h : ∀ s : ℂ, eval (fun k => s ^ (w k) * c k) P = 0) (d : ℕ) :
    eval c (weightedHomogeneousComponent w d P) = 0 := by
  rw [← coeff_key]
  have h0 : (aeval (fun k => Polynomial.C (c k) * Polynomial.X ^ (w k)) P : Polynomial ℂ) = 0 :=
    Polynomial.funext fun s => by
      rw [Polynomial.eval_zero, ← h s, ← Polynomial.coe_aeval_eq_eval, comp_aeval_apply,
        aeval_eq_eval]
      congr 2
      funext k
      simp only [Polynomial.coe_aeval_eq_eval, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
  rw [h0, Polynomial.coeff_zero]

theorem exists_comp {κ : Type} (w : κ → ℕ) (P : MvPolynomial κ ℂ) (hP : P ≠ 0) :
    ∃ d, weightedHomogeneousComponent w d P ≠ 0 := by
  obtain ⟨u, hu⟩ := MvPolynomial.ne_zero_iff.1 hP
  refine ⟨Finsupp.weight w u, fun h => hu ?_⟩
  have := coeff_weightedHomogeneousComponent (w := w) (n := Finsupp.weight w u) (φ := P) u
  rw [h, if_pos rfl] at this
  exact this.symm

end GeneralLinearForms.Proofs₂.ElementarySymmetricPoint
