import Gln.GaussianModel.AllRanks.MirrorAutomorphism.LangCurve
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.BigOperators

namespace Grand.Mirror
open Polynomial Finset
noncomputable section

variable {J I : Type*} [CommRing J] {p N D m n o : ℕ} [q : Fact p.Prime] {c : J} {f : ZMod p × Fin N → J} {S : Finset I} {s : I → ℤ}

def taylorAt (D : ℕ) (c : J) (f : ZMod p × Fin N → J) (a : ℤ) (k : ZMod p) : J[X] :=
  ∑ u, C (f u) * (branch p (D + N) a k.val (C c) X ^ u.1.val * ((a : J[X]) + X) ^ u.2.1)

theorem isUnit_intCast (h : IsNilpotent (p : J)) {a : ℤ} (z : (a : ZMod p) ≠ 0) : IsUnit (a : J) := by
  obtain ⟨n, h⟩ := h
  have := (((Nat.prime_iff_prime_int.1 q.out).irreducible.coprime_iff_not_dvd.2 (mt (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 z)).pow_left
    (m := n)).map (Int.castRingHom J)
  simpa [h, isCoprime_zero_left] using this

theorem coprime_slopes (h : IsNilpotent (p : J)) (d : Set.InjOn (fun l => (s l : ZMod p)) S) :
    (S : Set I).Pairwise fun i j => IsCoprime (c - s i) (c - s j) := fun i a j b n => by
  obtain ⟨u, e⟩ := (isUnit_intCast h (a := s i - s j) (by simpa [sub_eq_zero] using d.ne a b n)).exists_left_inv
  exact ⟨-u, u, by push_cast at e; linear_combination e⟩

theorem cell_nilpotent (h : (p : J) ^ D = 0) (d : Set.InjOn (fun l => (s l : ZMod p)) S) {e : I → ℕ} (z : ∏ l ∈ S, (c - s l) ^ e l = 0)
    (b : ∀ l ∈ S, D + e l ≤ m) : (c - c ^ p) ^ m = 0 ∧ IsNilpotent (∏ l ∈ S, (c - s l)) := by
  refine ⟨?_, m, ?_⟩ <;> rw [← zero_dvd_iff, ← z]
  swap; · rw [← prod_pow]; exact prod_dvd_prod_of_dvd _ _ fun l i => pow_dvd_pow _ (le_of_add_le_right (b l i))
  refine prod_dvd_of_coprime ((coprime_slopes ⟨D, h⟩ d).mono' fun _ _ h => h.pow) fun l i => (?_ : _ ∣ _).trans (pow_dvd_pow _ (b l i))
  have : c - c ^ p ∈ Ideal.span {(p : J)} ⊔ Ideal.span {c - s l} := by
    convert Submodule.add_mem_sup (Ideal.mem_span_singleton.2 (dvd_intCast_pow_sub (A := J) q.out (s l)).neg_right)
      (Ideal.mem_span_singleton.2 (dvd_sub dvd_rfl (sub_dvd_pow_sub_pow c (s l) p))) using 1
    ring
  simpa [Ideal.span_singleton_pow, h, Ideal.mem_span_singleton] using Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_mem_pow this (D + e l))

theorem taylorAt_zero (k : ZMod p) : taylorAt D c f 0 k = ∑ u, C (f u) * (component p (D + N) k.val (C c) X ^ u.1.val * X ^ u.2.1) := by
  simp only [taylorAt, component_eq_branch, Int.cast_zero, zero_add]

theorem degree_taylorAt (z : (c - c ^ p) ^ m = 0) (low : ∀ u, n ≤ u.2.1 → f u = 0) (k) : (taylorAt D c f 0 k).degree < (m + n : ℕ) := by
  rw [taylorAt_zero, ← mem_degreeLT]
  refine sum_mem fun u _ => ?_
  obtain h | h := le_or_gt n u.2.1
  · simp [low u h]
  refine mem_degreeLT.2 (degree_le_natDegree.trans_lt (Nat.cast_lt.2 ((natDegree_C_mul_le ..).trans_lt ?_)))
  exact (natDegree_mul_le_of_le (natDegree_component_pow z _) (natDegree_X_pow_le _)).trans_lt (by omega)

theorem dvd_taylorAt (h : (p : J) ^ D = 0) (d : Set.InjOn (fun l => (s l : ZMod p)) S) (z : (c - c ^ p) ^ m = 0 ∧ IsNilpotent (∏ l ∈ S, (c - s l)))
    (b : m ≤ N) (b' : o ≤ N) {a : ℤ} {k : ZMod p} (v : ∀ l ∈ S, X ^ o ∣ taylorAt D c f a (k + s l * a)) :
    (X - C (a : J)) ^ o ∣ taylorAt D c f 0 k := by
  rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
  refine fun j lt => eq_zero_of_slopes z.2 (fun l i e => ?_) (coprime_slopes ⟨D, h⟩ d)
  suffices (taylorAt D c f 0 k).comp (X + C (a : J)) ∈ Ideal.span {X ^ o, C ((c - s l) ^ e)} by
    obtain ⟨x, y, r⟩ := Ideal.mem_span_pair.1 this
    rw [← r, coeff_add, coeff_mul_X_pow', coeff_mul_C]; simp [lt.not_ge]
  have w : X ^ o ∈ Ideal.span {X ^ o, C ((c - s l) ^ e)} ∧ C ((c - s l) ^ e) ∈ Ideal.span {X ^ o, C ((c - s l) ^ e)} :=
    Set.pair_subset_iff.1 Ideal.subset_span
  generalize Ideal.span {X ^ o, C ((c - s l) ^ e)} = K at w
  simp only [← Ideal.Quotient.eq_zero_iff_mem] at w ⊢
  generalize Ideal.Quotient.mk K = π at w
  have r := map_dvd π (v l i)
  rw [w.1, zero_dvd_iff] at r
  rw [← r, taylorAt_zero, ← coe_compRingHom_apply]
  have := component_eq (c := π (C c)) (δ := π X) (a := a) (k := k.val) (k' := (k + s l * a).val) (s := s l) (e := o) (m := m) (D := D) q.out
    (by simpa using congr(π (C $h))) (by rw [mul_pow, ← map_pow π X, w.1, mul_zero]) (by simpa using congr(π (C $(z.1))))
    (Nat.add_le_add_left b' D) (Nat.add_le_add_left b D) ⟨e, by simpa using w.2⟩ (by simp [← ZMod.intCast_zmod_eq_zero_iff_dvd])
  simp only [taylorAt, map_sum, map_mul, map_pow, map_component, map_branch, ← this]
  simp [add_comm]

theorem eq_zero_of_taylorAt (h : (p : J) ^ D = 0) (z : (c - c ^ p) ^ m = 0) (v : ∀ k, taylorAt D c f 0 k = 0) : f = 0 := by
  nontriviality J
  let H : J[X][X] := ∑ u, monomial u.1.val (monomial u.2 (f u))
  let ζ (k : ZMod p) : J[X] := component p (D + N) k.val (C c) X
  have n : IsNilpotent (p : J[X]) := ⟨D, by simpa using congr(C $h)⟩
  have near k : ζ k - (k.val : ℤ) ∈ nilradical J[X] := isNilpotent_component_sub q.out n ⟨m, by simpa using congr(C $z)⟩
  have d : ∏ k, (X - C (ζ k)) ∣ H := Fintype.prod_dvd_of_coprime (fun k l ne => isCoprime_X_sub_C_of_isUnit_sub (by
    convert (mem_nilradical.1 (sub_mem (near k) (near l))).isUnit_add_left_of_commute
      (isUnit_intCast n (a := k.val - l.val) (by simpa [sub_eq_zero])) (.all ..) using 1
    rw [Int.cast_sub]; ring)) fun k => dvd_iff_isRoot.2 (by
      rw [IsRoot, ← v k, taylorAt_zero, eval_finsetSum]
      exact sum_congr rfl fun u _ => by rw [eval_monomial, ← C_mul_X_pow_eq_monomial]; ring)
  have e : H = 0 := by_contra fun ne => (monic_prod_of_monic _ _ fun k _ => monic_X_sub_C (ζ k)).not_dvd_of_natDegree_lt ne (by
    rw [natDegree_finsetProd_X_sub_C_eq_card, card_univ, ZMod.card]
    exact Nat.lt_of_le_pred q.out.pos (natDegree_sum_le_of_forall_le _ _ fun u _ => (natDegree_monomial_le _).trans (Nat.le_pred_of_lt u.1.val_lt))) d
  ext u
  have := congr((coeff $e u.1.val).coeff u.2)
  rw [finsetSum_coeff, finsetSum_coeff, Fintype.sum_eq_single u fun w ne => by
    by_cases e : w.1 = u.1 <;> simp_all [coeff_monomial, (ZMod.val_injective p).eq_iff, Prod.ext_iff, Fin.val_inj]] at this
  simpa using this

end
end Grand.Mirror
