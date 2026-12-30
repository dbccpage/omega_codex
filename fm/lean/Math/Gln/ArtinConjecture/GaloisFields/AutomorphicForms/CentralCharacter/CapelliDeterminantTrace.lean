import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
set_option autoImplicit false
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.CentralCharacterComplexPlace

section alg
variable {A : Type} [Ring A]

theorem lprod_coeff (L : List A) :
    (∀ m, L.length < m → ((L.map fun a => X + C a).prod).coeff m = 0) ∧
    ((L.map fun a => X + C a).prod).coeff L.length = 1 ∧
    (X * (L.map fun a => X + C a).prod).coeff L.length = L.sum := by
  induction L with
  | nil =>
    refine ⟨fun m hm => ?_, ?_, ?_⟩
    · simp only [List.map_nil, List.prod_nil]
      rw [coeff_one]; simp only [List.length_nil] at hm; simp [Nat.pos_iff_ne_zero.1 hm]
    · simp
    · simp
  | cons a L ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons]
    refine ⟨fun m hm => ?_, ?_, ?_⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [add_mul, coeff_add, coeff_C_mul, coeff_X_mul, h1 k (by omega), h1 (k + 1) (by omega)]
      simp
    · rw [add_mul, coeff_add, coeff_C_mul, coeff_X_mul, h2, h1 (L.length + 1) (by omega)]
      simp
    · rw [coeff_X_mul, add_mul, coeff_add, coeff_C_mul, h3, h2, mul_one, add_comm]

theorem lprod_coeff_pred (L : List A) (h : 0 < L.length) :
    ((L.map fun a => X + C a).prod).coeff (L.length - 1) = L.sum := by
  have := (lprod_coeff L).2.2
  obtain ⟨k, hk⟩ : ∃ k, L.length = k + 1 := ⟨L.length - 1, by omega⟩
  rw [hk, coeff_X_mul] at this
  rw [hk, Nat.add_sub_cancel]
  exact this

variable [Algebra ℂ A] {n : ℕ}

def cs (n : ℕ) (b : Fin n) : ℂ := ((n : ℂ) - 1) / 2 - b.val

def fac (E : Fin n → Fin n → A) (σ : Equiv.Perm (Fin n)) (b : Fin n) : A[X] :=
  C (E (σ b) b) + if σ b = b then X + C (algebraMap ℂ A (cs n b)) else 0

def capelliPolynomial₂ (E : Fin n → Fin n → A) : A[X] :=
  ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) • ((List.finRange n).map (fac E σ)).prod

theorem sum_cs (n : ℕ) : ∑ b : Fin n, cs n b = 0 := by
  have h : ∀ m : ℕ, (∑ i ∈ Finset.range m, (i : ℂ)) * 2 = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring
  simp only [cs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℂ)) n]
  have h2 := h n
  linear_combination -h2 / 2

theorem comm_am (u : ℂ) (a : A) : Commute ((RingHom.id A) a) (algebraMap ℂ A u) :=
  (Algebra.commutes u a).symm

theorem cdet_eq_eval_cP (E : Fin n → Fin n → A) (u : ℂ) :
    RamanujanSelberg.capelliColumnDet E u = eval₂RingHom' (RingHom.id A) (algebraMap ℂ A u) (comm_am u) (capelliPolynomial₂ E) := by
  unfold RamanujanSelberg.capelliColumnDet capelliPolynomial₂
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul, map_list_prod, List.map_map]
  congr 2
  refine List.map_congr_left fun b _ => ?_
  simp only [Function.comp, fac]
  split_ifs
  · show _ = eval₂ (RingHom.id A) (algebraMap ℂ A u) _
    simp only [eval₂_add, eval₂_C, eval₂_X, RingHom.id_apply]
    rw [← map_add, cs]
    congr 2
    ring
  · show _ = eval₂ (RingHom.id A) (algebraMap ℂ A u) _
    simp

theorem fac_deg (E : Fin n → Fin n → A) (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    (fac E σ b).natDegree ≤ if σ b = b then 1 else 0 := by
  unfold fac
  split_ifs
  · refine (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_add_le _ _).trans (max_le natDegree_X_le (by simp))))
  · simp

theorem fix_card (σ : Equiv.Perm (Fin n)) (hσ : σ ≠ 1) :
    2 ≤ n ∧ (Finset.univ.filter fun b => σ b = b).card ≤ n - 2 := by
  obtain ⟨b, hb⟩ : ∃ b, σ b ≠ b := by
    by_contra h
    exact hσ (Equiv.ext fun b => not_not.1 fun hb => h ⟨b, hb⟩)
  have hb' : σ (σ b) ≠ σ b := fun e => hb (σ.injective e)
  have hne : b ≠ σ b := fun e => hb e.symm
  have hsub : (Finset.univ.filter fun b => σ b = b) ⊆ Finset.univ \ {b, σ b} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and]
    rintro (rfl | rfl)
    · exact hb hx
    · exact hb' hx
  have h2 : ({b, σ b} : Finset (Fin n)).card = 2 := Finset.card_pair hne
  have hle : ({b, σ b} : Finset (Fin n)).card ≤ n := by
    simpa using Finset.card_le_univ ({b, σ b} : Finset (Fin n))
  refine ⟨h2 ▸ hle, (Finset.card_le_card hsub).trans ?_⟩
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), h2, Finset.card_univ, Fintype.card_fin]

theorem prod_deg (E : Fin n → Fin n → A) (σ : Equiv.Perm (Fin n)) :
    ((List.finRange n).map (fac E σ)).prod.natDegree ≤ (Finset.univ.filter fun b => σ b = b).card := by
  refine (natDegree_list_prod_le _).trans ?_
  rw [List.map_map, Finset.card_filter]
  rw [← Fin.sum_univ_def (fun b => (natDegree ∘ fac E σ) b)]
  exact Finset.sum_le_sum fun b _ => fac_deg E σ b

theorem cP_coeff_eq_sum_diagonal (E : Fin n → Fin n → A) (hn : 0 < n) : (capelliPolynomial₂ E).coeff (n - 1) = ∑ b, E b b := by
  rw [← lcoeff_apply, capelliPolynomial₂, map_sum, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · rw [map_zsmul, Equiv.Perm.sign_one]
    simp only [Units.val_one, one_smul, lcoeff_apply]
    have e1 : (List.finRange n).map (fac E 1) =
        ((List.finRange n).map fun b => E b b + algebraMap ℂ A (cs n b)).map fun a => X + C a := by
      rw [List.map_map]
      refine List.map_congr_left fun b _ => ?_
      simp only [fac, Equiv.Perm.one_apply, if_true, Function.comp, C_add]
      abel
    have hl : ((List.finRange n).map fun b => E b b + algebraMap ℂ A (cs n b)).length = n := by simp
    have e2 := lprod_coeff_pred _ (by rw [hl]; exact hn)
    rw [hl] at e2
    rw [e1, e2, ← Fin.sum_univ_def, Finset.sum_add_distrib,
      ← map_sum, sum_cs, map_zero, add_zero]
  · intro σ _ hσ
    rw [map_zsmul, lcoeff_apply]
    obtain ⟨h2, hc⟩ := fix_card σ hσ
    rw [coeff_eq_zero_of_natDegree_lt ((prod_deg E σ).trans_lt (by omega)), smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem trace_eq_sum_of_capelliDet (E : Fin n → Fin n → A) (hn : 0 < n) (T : A →ₗ[ℂ] ℂ) (l : Multiset ℂ)
    (hl : Multiset.card l = n) (h : ∀ u, T (RamanujanSelberg.capelliColumnDet E u) = (l.map (u + ·)).prod * T 1) :
    T (∑ b, E b b) = l.sum * T 1 := by
  set P := capelliPolynomial₂ E
  set N := P.natDegree + n + 1
  have hT : ∀ u : ℂ, T (RamanujanSelberg.capelliColumnDet E u) = ∑ i ∈ Finset.range N, T (P.coeff i) * u ^ i := by
    intro u
    rw [cdet_eq_eval_cP]
    show T (eval₂ (RingHom.id A) (algebraMap ℂ A u) P) = _
    rw [eval₂_eq_sum_range' (RingHom.id A) (show P.natDegree < N by omega), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RingHom.id_apply, ← map_pow, ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  set q : ℂ[X] := ∑ i ∈ Finset.range N, C (T (P.coeff i)) * X ^ i
  set r : ℂ[X] := (l.map fun a => X + C a).prod * C (T 1)
  have hqr : q = r := by
    refine Polynomial.funext fun u => ?_
    have e1 : q.eval u = ∑ i ∈ Finset.range N, T (P.coeff i) * u ^ i := by
      simp only [q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    have e2 : r.eval u = (l.map (u + ·)).prod * T 1 := by
      simp only [r, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Function.comp, eval_add, eval_X]
    rw [e1, e2, ← hT, h]
  have c1 : q.coeff (n - 1) = T (P.coeff (n - 1)) := by
    simp only [q, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.2 (by omega))]
  have c2 : r.coeff (n - 1) = l.sum * T 1 := by
    simp only [r, coeff_mul_C]
    rw [Multiset.prod_X_add_C_coeff l (by omega), hl, show n - (n - 1) = 1 by omega]
    simp [Multiset.esymm, Multiset.powersetCard_one]
  rw [← cP_coeff_eq_sum_diagonal E hn, ← c1, hqr, c2]

end alg
end ArtinGaloisProofs.CentralCharacterComplexPlace
