import Gln.AutomorphicForms.GeneralLinear.InducedSystems.TowerStatements

open Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductIdentities
open GeneralLinearForms.SatakeSystemBackground

theorem fac (f : ℕ) (hf : 0 < f) (z : ℂ) :
    ((Polynomial.nthRoots f z).map fun y => X - C y).prod = (X ^ f - C z : ℂ[X]) :=
  prod_multiset_X_sub_C_of_monic_of_roots_card_eq (monic_X_pow_sub_C z hf.ne') IsAlgClosed.card_roots_eq_natDegree

theorem card_nth (f : ℕ) (z : ℂ) : Multiset.card (Polynomial.nthRoots f z) = f := by
  unfold Polynomial.nthRoots
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_X_pow_sub_C]

theorem prod_nthRoots_one_sub_mul (f : ℕ) (hf : 0 < f) (z X : ℂ) :
    ((Polynomial.nthRoots f z).map fun y => 1 - y * X).prod = 1 - z * X ^ f := by
  by_cases hX : X = 0
  · simp [hX, hf.ne']
  have h := congrArg (eval X⁻¹) (fac f hf z)
  rw [eval_multiset_prod, Multiset.map_map] at h
  simp only [Function.comp_def, eval_sub, eval_X, eval_C, eval_pow] at h
  have e1 : ((Polynomial.nthRoots f z).map fun y => 1 - y * X) =
      (Polynomial.nthRoots f z).map fun y => X * (X⁻¹ - y) := by
    refine Multiset.map_congr rfl fun y _ => ?_
    field_simp
  rw [e1, Multiset.prod_map_mul, h, Multiset.map_const', Multiset.prod_replicate, card_nth f z, mul_sub,
    ← mul_pow, mul_inv_cancel₀ hX, one_pow]
  ring

theorem eul_add (a b : Multiset ℂ) (X : ℂ) : eulerFactorPolynomial (a + b) X = eulerFactorPolynomial a X * eulerFactorPolynomial b X := by
  simp [eulerFactorPolynomial, Multiset.map_add, Multiset.prod_add]

theorem eul_sum (n : ℕ) (m : ℕ → Multiset ℂ) (X : ℂ) :
    eulerFactorPolynomial (∑ i ∈ Finset.range n, m i) X = ∏ i ∈ Finset.range n, eulerFactorPolynomial (m i) X := by
  induction n with
  | zero => simp [eulerFactorPolynomial]
  | succ n ih => rw [Finset.sum_range_succ, Finset.prod_range_succ, eul_add, ih]

def P (a : Multiset ℂ) : ℂ[X] := (a.map fun z => (1 : ℂ[X]) - C z * X).prod

theorem eval_P (a : Multiset ℂ) (x : ℂ) : (P a).eval x = eulerFactorPolynomial a x := by
  unfold P eulerFactorPolynomial
  rw [eval_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  simp

theorem roots_one (z : ℂ) (hz : z ≠ 0) : ((1 : ℂ[X]) - C z * X).roots = {z⁻¹} := by
  have h : (1 : ℂ[X]) - C z * X = C (-z) * (X - C z⁻¹) := by
    rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ hz, C_neg, C_neg, C_1]
    ring
  rw [h, roots_C_mul _ (neg_ne_zero.2 hz), roots_X_sub_C]

theorem roots_P (a : Multiset ℂ) (ha : ∀ z ∈ a, z ≠ 0) : (P a).roots = a.map (·⁻¹) := by
  unfold P
  rw [roots_multiset_prod]
  · rw [Multiset.bind_map, ← Multiset.bind_singleton]
    exact Multiset.bind_congr fun z hz => roots_one z (ha z hz)
  · intro h0
    obtain ⟨z, hz, h⟩ := Multiset.mem_map.1 h0
    have := congrArg (eval 0) h
    simp at this

theorem prod_range_one_sub_mul_pow_orderOf (ζ w : ℂ) (g : ℕ) (h0 : 0 < orderOf ζ) :
    ∏ i ∈ Finset.range (g * orderOf ζ), (1 - w * ζ ^ i) = (1 - w ^ orderOf ζ) ^ g := by
  have hp : IsPrimitiveRoot ζ (orderOf ζ) := IsPrimitiveRoot.orderOf ζ
  have h1 : ∏ i ∈ Finset.range (orderOf ζ), (1 - w * ζ ^ i) = 1 - w ^ orderOf ζ := by
    have := congrArg (eval 1) (X_pow_sub_C_eq_prod hp h0 (rfl : w ^ orderOf ζ = w ^ orderOf ζ))
    rw [eval_prod] at this
    simp only [eval_sub, eval_pow, eval_X, eval_C, one_pow] at this
    rw [this]
    refine Finset.prod_congr rfl fun i _ => by ring
  induction g with
  | zero => simp
  | succ g ih =>
    have h2 : ∏ x ∈ Finset.range (orderOf ζ), (1 - w * ζ ^ (g * orderOf ζ + x)) = 1 - w ^ orderOf ζ := by
      rw [← h1]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [pow_add, pow_mul', pow_orderOf_eq_one, one_pow, one_mul]
    rw [add_mul, one_mul, Finset.prod_range_add, ih, h2, pow_succ]

theorem main : TowerSystems.TowerEulerPolynomialRules := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb h
    have hP : P a = P b := Polynomial.funext fun x => by rw [eval_P, eval_P, h]
    have hr := congrArg Polynomial.roots hP
    rw [roots_P a ha, roots_P b hb] at hr
    exact Multiset.map_injective inv_injective hr
  · intro a f X hf
    unfold eulerFactorPolynomial
    rw [Multiset.map_bind, Multiset.prod_bind]
    congr 1
    exact Multiset.map_congr rfl fun z _ => prod_nthRoots_one_sub_mul f hf z X
  · intro a ζ X g h0
    rw [eul_sum]
    induction a using Multiset.induction_on with
    | empty => simp [eulerFactorPolynomial]
    | cons z a ih =>
      have e : ∀ i, eulerFactorPolynomial ((z ::ₘ a).map (· * ζ ^ i)) X = (1 - z * X * ζ ^ i) * eulerFactorPolynomial (a.map (· * ζ ^ i)) X := by
        intro i; simp only [eulerFactorPolynomial, Multiset.map_cons, Multiset.prod_cons]; ring
      simp only [e, Finset.prod_mul_distrib, ih, prod_range_one_sub_mul_pow_orderOf ζ (z * X) g h0]
      simp only [eulerFactorPolynomial, Multiset.map_cons, Multiset.prod_cons]
      rw [mul_pow z X, mul_pow]
  · intro z f g hf hg
    have h := fac f hf z
    have hc := congrArg (fun p => p.comp ((X : ℂ[X]) ^ g)) h
    simp only [multiset_prod_comp, Multiset.map_map, Function.comp_def, sub_comp, X_comp, C_comp, pow_comp] at hc
    rw [← pow_mul] at hc
    have hn : Polynomial.nthRoots (g * f) z = (X ^ (g * f) - C z : ℂ[X]).roots := rfl
    rw [hn, ← hc, roots_multiset_prod]
    · rw [Multiset.bind_map]
      rfl
    · intro h0
      obtain ⟨y, -, hy⟩ := Multiset.mem_map.1 h0
      exact X_pow_sub_C_ne_zero hg y hy

end GeneralLinearForms.Proofs₂.EulerProductIdentities
