import Mathlib
noncomputable section
namespace ArtinSoluble.L.BerkovichSpaces.Desc
open Lagrange (nodal)
variable {k A B I : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] {n : ℕ}
section
open Polynomial
def mon (c : Fin n → A) : A[X] := X ^ n + ∑ j, Polynomial.C (c j) * X ^ j.1
theorem map_mon (f : A →+* B) (c : Fin n → A) : (mon c).map f = mon fun j => f (c j) := by simp [mon, Polynomial.map_sum]
theorem mon_coeff {P : A[X]} (m : P.Monic) (e : P.natDegree = n) : mon (fun j : Fin n => P.coeff j) = P := by
  subst e; exact (m.as_sum.trans (by rw [Finset.sum_range]; rfl)).symm
theorem exists_roots {K : Type} [Field K] [IsAlgClosed K] (c : Fin n → K) : ∃ t : Fin n → K, ∀ j : Fin n, (nodal .univ t).coeff j = c j := by
  have m : (mon c).Monic := monic_X_pow_add (degree_sum_fin_lt c)
  have d : (mon c).natDegree = n := (natDegree_add_eq_left_of_degree_lt (by simpa using degree_sum_fin_lt c)).trans (natDegree_X_pow n)
  have e := (IsAlgClosed.splits (mon c)).eq_prod_roots_of_monic m
  obtain ⟨s, r⟩ : ∃ s : List K, (mon c).roots = s := ⟨_, (Multiset.coe_toList _).symm⟩
  obtain rfl : s.length = n := by rw [← d, (IsAlgClosed.splits (mon c)).natDegree_eq_card_roots, r]; rfl
  refine ⟨fun i => s[i.1], fun j => ?_⟩
  rw [r, Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_fun_getElem] at e
  rw [nodal, ← e]
  simp [mon, j.2.ne, Fin.val_inj]
end
open MvPolynomial

variable (k n I) in
def vietaMap : Fin n ⊕ I → MvPolynomial (Fin n ⊕ I) k := Sum.elim (fun j => (nodal .univ fun i => X (.inl i)).coeff j) fun i => X (.inr i)
@[simp] theorem vietaMap_inr (i) : vietaMap k I n (.inr i) = X (.inr i) := rfl
theorem aeval_vieta_eq_coeff_nodal (w : Fin n ⊕ I → A) (j) : aeval w (vietaMap k I n (.inl j)) = (nodal .univ fun i => w (.inl i)).coeff j := by
  rw [vietaMap, Sum.elim_inl, ← AlgHom.coe_toRingHom, ← Polynomial.coeff_map, nodal, Polynomial.map_prod]; simp [nodal]
theorem monic_aeval_vieta_eq_nodal [Nontrivial A] (w : Fin n ⊕ I → A) : mon (fun j => aeval w (vietaMap k I n (.inl j))) = nodal .univ fun i => w (.inl i) := by
  simp only [aeval_vieta_eq_coeff_nodal]; exact mon_coeff Lagrange.nodal_monic (by simp)
variable (k) in
theorem eval_monic_aeval_vieta_eq_zero [Nontrivial A] (w : Fin n ⊕ I → A) (i) : (mon fun j => aeval w (vietaMap k I n (.inl j))).eval (w (.inl i)) = 0 := by
  rw [monic_aeval_vieta_eq_nodal]; exact Lagrange.eval_nodal_at_node (v := fun i => w (.inl i)) (Finset.mem_univ i)
variable (k) in
theorem vietaMap_surjective {K : Type} [Field K] [IsAlgClosed K] [Algebra k K] (u : Fin n ⊕ I → K) : ∃ w, ∀ a, aeval w (vietaMap k I n a) = u a :=
  let ⟨t, e⟩ := exists_roots (u ∘ .inl); ⟨Sum.elim t (u ∘ .inr), by simp [aeval_vieta_eq_coeff_nodal, e]⟩
theorem aeval_perm_vietaMap (w : Fin n ⊕ I → A) (g : Equiv.Perm (Fin n)) (a) : aeval (w ∘ Sum.map g id) (vietaMap k I n a) = aeval w (vietaMap k I n a) := by
  obtain j | i := a
  · simp only [aeval_vieta_eq_coeff_nodal]; congr 2; exact Fintype.prod_equiv g _ _ fun _ => rfl
  · simp

theorem of_symmetric {P : MvPolynomial (Fin n ⊕ I) k} (h : ∀ g : Equiv.Perm (Fin n), rename (Sum.map g id) P = P) : P ∈ (aeval (R := k) (vietaMap k I n)).range := by
  let E := sumAlgEquiv k (Fin n) I
  have c (g : Equiv.Perm (Fin n)) : ((rename g).restrictScalars k).comp E.toAlgHom = E.toAlgHom.comp (rename (Sum.map g id)) := algHom_ext (by simp [E])
  obtain ⟨Q, e⟩ := esymmAlgHom_surjective _ (Fintype.card_fin n).le ⟨E P, fun g => (AlgHom.congr_fun (c g) P).trans (congrArg E (h g))⟩
  obtain rfl := E.symm_apply_eq.2 ((esymmAlgHom_apply Q).symm.trans (congrArg Subtype.val e))
  clear e h
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have : (aeval (vietaMap k I n)).comp (rename .inr) = E.symm.toAlgHom.comp (IsScalarTower.toAlgHom k _ _) := algHom_ext (by simp [E])
    rw [aeval_C]; exact ⟨_, AlgHom.congr_fun this a⟩
  | add _ _ a b => simpa only [map_add] using add_mem a b
  | mul_X _ i a =>
    rw [map_mul, map_mul, aeval_X]
    refine mul_mem a ((AlgHom.mem_range _).2 ⟨(-1) ^ (i.1 + 1) * X (.inl i.rev), ?_⟩)
    rw [map_mul, aeval_X, vietaMap, Sum.elim_inl]
    have := Multiset.prod_X_sub_C_coeff (Finset.univ.1.map fun i => (X (.inl i) : MvPolynomial (Fin n ⊕ I) k)) (k := i.rev) (by simp)
    rw [Multiset.map_map, Multiset.card_map, Finset.card_val, Finset.card_fin, show n - i.rev = i + 1 by simp; omega, Finset.esymm_map_val] at this
    refine (congrArg _ this).trans ?_
    simp [← mul_assoc, ← mul_pow, esymm, E]
end ArtinSoluble.L.BerkovichSpaces.Desc
