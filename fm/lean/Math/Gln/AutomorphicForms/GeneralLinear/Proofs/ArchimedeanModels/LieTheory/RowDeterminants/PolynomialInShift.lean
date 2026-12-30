import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliIdentity

open Equiv Polynomial

noncomputable section
namespace GeneralLinearForms.Proofs₂.FirstRowExpansion
open GeneralLinearForms.ArchimedeanModels

theorem rowDet_finCast {R : Type} [Ring R] {m n : ℕ} (h : m = n) (A : Fin n → Fin n → R) :
    rdt A = rdt fun a b : Fin m => A (Fin.cast h a) (Fin.cast h b) := by
  subst h; rfl

theorem pol {k R : Type} [CommRing k] [Ring R] [Algebra k R] (n : ℕ) (A : Fin n → Fin n → R) (P : Fin n → Fin n → Prop)
    [∀ a b, Decidable (P a b)] : ∃ C : ℕ → R, ∀ u : k,
    rdt (fun a b => A a b + if P a b then algebraMap k R u else 0) = ∑ j ∈ Finset.range (n + 1), u ^ j • C j := by
  let p : Perm (Fin n) → R[X] := fun σ => ((List.finRange n).map fun a => Polynomial.C (A a (σ a)) + if P a (σ a) then X else 0).prod
  let pp : R[X] := ∑ σ : Perm (Fin n), (σ.sign : ℤ) • p σ
  refine ⟨fun j => pp.coeff j, fun u => ?_⟩
  have hd : pp.natDegree < n + 1 := by
    refine Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans ?_)
    refine (natDegree_list_prod_le _).trans ?_
    have := List.sum_le_card_nsmul (((List.finRange n).map fun a => Polynomial.C (A a (σ a)) + if P a (σ a) then X else 0).map natDegree) 1 ?_
    · simpa using this
    · intro x hx
      simp only [List.mem_map, List.mem_finRange, true_and, exists_exists_eq_and] at hx
      obtain ⟨a, rfl⟩ := hx
      split_ifs
      · exact (natDegree_add_le _ _).trans (by simp [natDegree_X_le])
      · simp
  have he : eval₂ (RingHom.id R) (algebraMap k R u) pp = rdt (fun a b => A a b + if P a b then algebraMap k R u else 0) := by
    change eval₂AddMonoidHom (RingHom.id R) (algebraMap k R u) pp = _
    simp only [pp, map_sum, map_zsmul, rdt]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    change eval₂ (RingHom.id R) (algebraMap k R u) (p σ) = _
    simp only [p]
    rw [eval₂_list_prod_noncomm _ _ _ fun _ _ _ => Algebra.commute_algebraMap_right _ _, List.map_map]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp]
    split_ifs <;> simp [eval₂_add]
  rw [← he, eval₂_eq_sum_range' _ hd]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_pow, Algebra.smul_def, RingHom.id_apply, Algebra.commutes]

end GeneralLinearForms.Proofs₂.FirstRowExpansion
