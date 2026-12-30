import Mathlib
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section

namespace ArtinGaloisProofs.InductionPolynomialRoots

abbrev lin (z : ℂ) : ℂ[X] := 1 - C z * X

theorem lin_ne (z : ℂ) : lin z ≠ 0 := by
  intro h
  have := congrArg (fun p : ℂ[X] => p.coeff 0) h
  simp [lin] at this

theorem rev_lin' (b : ℂ) : (X - C b : ℂ[X]).reverse = lin b := by
  rw [sub_eq_add_neg, ← C_neg, reverse_add_C]
  have : (X : ℂ[X]).reverse = 1 := by
    have h := reverse_mul_X (1 : ℂ[X])
    rw [one_mul] at h
    rw [h]
    simpa using reverse_C (1 : ℂ)
  rw [this, natDegree_X, pow_one, C_neg, neg_mul, ← sub_eq_add_neg]

theorem reverse_prod_X_sub_C (c : Multiset ℂ) :
    (c.map fun z => X - C z).prod.reverse = (c.map lin).prod := by
  induction c using Multiset.induction_on with
  | empty => simpa using reverse_C (1 : ℂ)
  | cons a c ih => rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, ih, rev_lin',
      Multiset.map_cons, Multiset.prod_cons]

theorem roots_lin {z : ℂ} (hz : z ≠ 0) : (lin z).roots = {z⁻¹} := by
  have e : lin z = C (-z) * (X - C z⁻¹) := by
    simp only [lin, C_neg, neg_mul, mul_sub, ← C_mul, mul_inv_cancel₀ hz, C_1]; ring
  rw [e, roots_C_mul _ (neg_ne_zero.2 hz), roots_X_sub_C]

theorem roots_lin_zero : (lin 0).roots = 0 := by simp [lin]

theorem roots_prod_lin (a : Multiset ℂ) : (a.map lin).prod.roots = (a.filter (· ≠ 0)).map (·⁻¹) := by
  rw [roots_multiset_prod _ (by simp only [Multiset.mem_map, not_exists, not_and]; exact fun z _ h => lin_ne z h),
    Multiset.bind_map]
  induction a using Multiset.induction_on with
  | empty => simp
  | cons z a ih =>
    rw [Multiset.cons_bind, ih]
    by_cases hz : z = 0
    · subst hz; simp [roots_lin_zero]
    · simp [hz, roots_lin hz]

theorem filter_eq_of_prod {a c : Multiset ℂ} (hc : (0 : ℂ) ∉ c) (h : (a.map lin).prod = (c.map lin).prod) :
    a.filter (· ≠ 0) = c := by
  have e := congrArg Polynomial.roots h
  have hcf : c.filter (· ≠ 0) = c := Multiset.filter_eq_self.2 (fun z hz => by rintro rfl; exact hc hz)
  rw [roots_prod_lin, roots_prod_lin, hcf] at e
  exact Multiset.map_injective inv_injective e

theorem eq_of_prod {a c : Multiset ℂ} (hc : (0 : ℂ) ∉ c) (hcard : a.card = c.card)
    (h : (a.map lin).prod = (c.map lin).prod) : a = c := by
  have hf := filter_eq_of_prod hc h
  have hle : a.filter (· ≠ 0) ≤ a := Multiset.filter_le _ _
  have := Multiset.eq_of_le_of_card_le hle (by rw [hf, hcard])
  rw [← this, hf]

theorem charpolyRev_prod {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (hM : M.det ≠ 0) :
    ∃ L : Multiset ℂ, (0 : ℂ) ∉ L ∧ L.card = Fintype.card ι ∧ M.charpolyRev = (L.map lin).prod := by
  have sp := IsAlgClosed.splits M.charpoly
  have hcard : M.charpoly.roots.card = M.charpoly.natDegree := sp.natDegree_eq_card_roots.symm
  refine ⟨M.charpoly.roots, fun h0 => ?_, by rw [hcard, Matrix.charpoly_natDegree_eq_dim], ?_⟩
  · have := (Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).1 h0
    rw [IsRoot, Matrix.eval_charpoly] at this
    apply hM
    have e : Matrix.scalar ι (0 : ℂ) - M = -M := by simp
    rw [e, Matrix.det_neg] at this
    simpa using this
  · rw [← Matrix.reverse_charpoly, ← reverse_prod_X_sub_C,
      prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic M) hcard]

theorem lin_pow {f : ℕ} (hf : 0 < f) (u : ℂ) :
    1 - C u * X ^ f = ((nthRoots f u).map lin).prod := by
  have hmon : (X ^ f - C u : ℂ[X]).Monic := monic_X_pow_sub_C u hf.ne'
  have hdeg : (X ^ f - C u : ℂ[X]).natDegree = f := natDegree_X_pow_sub_C
  have sp := IsAlgClosed.splits (X ^ f - C u : ℂ[X])
  have hcard : (X ^ f - C u : ℂ[X]).roots.card = (X ^ f - C u : ℂ[X]).natDegree := sp.natDegree_eq_card_roots.symm
  have e := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard
  rw [nthRoots, ← reverse_prod_X_sub_C, e]
  rw [reverse, hdeg]
  rw [reflect_sub, reflect_C]
  have h1 : reflect f (X ^ f : ℂ[X]) = 1 := by
    have := reflect_C_mul_X_pow f f (c := (1 : ℂ))
    rw [C_1, one_mul, one_mul] at this
    rw [this, revAt_le le_rfl, Nat.sub_self, pow_zero]
  rw [h1]

theorem zero_notMem_nthRoots {f : ℕ} (hf : 0 < f) {u : ℂ} (hu : u ≠ 0) : (0 : ℂ) ∉ nthRoots f u := by
  rw [mem_nthRoots hf, zero_pow hf.ne']
  exact fun h => hu h.symm

theorem eval_charpolyRev {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (c : ℂ) :
    M.charpolyRev.eval c = (1 - c • M).det := by
  rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h; simp; ring
  · simp [h]; ring

theorem eq_of_pow {Q : ℕ} (hQ : 1 < Q) (p q : ℂ[X]) (h : ∀ m : ℕ, p.eval ((Q : ℂ) ^ m) = q.eval ((Q : ℂ) ^ m)) :
    p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hinj : Function.Injective fun m : ℕ => ((Q : ℂ) ^ m) := by
    intro a b hab
    have : ((Q ^ a : ℕ) : ℂ) = ((Q ^ b : ℕ) : ℂ) := by push_cast; exact hab
    exact Nat.pow_right_injective hQ (Nat.cast_injective this)
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj)
  rintro _ ⟨m, rfl⟩
  exact h m

end ArtinGaloisProofs.InductionPolynomialRoots
