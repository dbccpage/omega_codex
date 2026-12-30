import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.Words

open Matrix

namespace MumfordTateTateForms

namespace CyclicModuleMatrices

open scoped Classical

variable {n : ℕ} {J : Type} [Fintype J] {j : J → ℕ}

variable {S : Type} [CommRing S]

lemma th_zero (M : Matrix (Fin n) (Fin n) S) (r r' : R0 n j ⊕ Fin 3) (h : lv0 r = 0 ∨ lv0 r' = 0) :
    th S M r r' = (1 : Matrix (R0 n j ⊕ Fin 3) (R0 n j ⊕ Fin 3) S) r r' := by
  rcases r with x | s <;> rcases r' with y | t
  · rw [wordMatrix_inl_inl, one_apply]
    simp only [lv0, Sum.elim_inl] at h
    have hx := L_length x
    have hy := L_length y
    by_cases hxy : x = y
    · subst hxy
      have h0 : L x = [] := List.eq_nil_of_length_eq_zero (by rw [hx]; omega)
      rw [if_pos rfl, if_pos rfl, h0, P_nil_nil]
    · rw [if_neg (fun h => hxy (Sum.inl.inj h))]
      split_ifs with hi
      · apply P_len
        intro hl
        apply hxy
        apply word_index_ext hi
        rw [hx, hy] at hl
        have h0x : (L x).length = 0 := by rw [hx]; omega
        have h0y : (L y).length = 0 := by rw [hy]; omega
        rw [List.eq_nil_of_length_eq_zero h0x, List.eq_nil_of_length_eq_zero h0y]
      · rfl
  · rw [th_lr, one_apply_ne (by simp)]
  · rw [wordMatrix_inr_inl, one_apply_ne (by simp)]
  · rw [wordMatrix_inr_inr]
    simp [one_apply]

lemma mul_A_col (N : Matrix (R0 n j ⊕ Fin 3) (R0 n j ⊕ Fin 3) S) (ι : Σ i : J, Fin (j i))
    (a : Fin n) (r : R0 n j ⊕ Fin 3) (z : R0 n j) :
    (N * (A ι a).map (Int.cast : ℤ → S)) r (Sum.inl z) =
      N r (Sum.inl (cn ι a z)) * ((A ι a (Sum.inl (cn ι a z)) (Sum.inl z) : ℤ) : S) := by
  rw [mul_apply, Fintype.sum_sum_type]
  simp only [map_apply, A_r, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single (cn ι a z)]
  · intro y _ hy
    rw [consMatrix_inl_inl, if_neg, Int.cast_zero, mul_zero]
    rintro ⟨h1, h2, h3, h4⟩
    apply hy
    have hle : (a :: L z).length ≤ j ι.1 := by rw [← h4, L_length, ← h1]; exact R0_le y
    apply word_index_ext (by simp [cn, h1])
    rw [h4]
    simp only [cn, L_mk]
    rw [List.take_of_length_le hle]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_A_col_r (N : Matrix (R0 n j ⊕ Fin 3) (R0 n j ⊕ Fin 3) S) (ι : Σ i : J, Fin (j i))
    (a : Fin n) (r : R0 n j ⊕ Fin 3) (t : Fin 3) :
    (N * (A ι a).map (Int.cast : ℤ → S)) r (Sum.inr t) = 0 := by
  rw [mul_apply, Fintype.sum_sum_type]
  simp [map_apply, A_r, A_lr]

lemma A_mul_row (N : Matrix (R0 n j ⊕ Fin 3) (R0 n j ⊕ Fin 3) S) (ι : Σ i : J, Fin (j i))
    (b : Fin n) (x : R0 n j) (r'' : R0 n j ⊕ Fin 3) :
    ((A ι b).map (Int.cast : ℤ → S) * N) (Sum.inl x) r'' =
      ((A ι b (Sum.inl x) (Sum.inl (tl x)) : ℤ) : S) * N (Sum.inl (tl x)) r'' := by
  rw [mul_apply, Fintype.sum_sum_type]
  simp only [map_apply, A_lr, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single (tl x)]
  · intro y _ hy
    rw [consMatrix_inl_inl, if_neg, Int.cast_zero, zero_mul]
    rintro ⟨h1, h2, h3, h4⟩
    apply hy
    apply word_index_ext (by simp [h1, h2])
    simp [h4]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma A_mul_row_r (N : Matrix (R0 n j ⊕ Fin 3) (R0 n j ⊕ Fin 3) S) (ι : Σ i : J, Fin (j i))
    (b : Fin n) (t : Fin 3) (r'' : R0 n j ⊕ Fin 3) :
    ((A ι b).map (Int.cast : ℤ → S) * N) (Sum.inr t) r'' = 0 := by
  rw [mul_apply]
  simp [map_apply, A_r]

lemma th_A (M : Matrix (Fin n) (Fin n) S) (ι : Σ i : J, Fin (j i)) (a : Fin n) :
    th S M * (A ι a).map (Int.cast : ℤ → S) =
      (∑ b, M b a • (A ι b).map (Int.cast : ℤ → S)) * th S M := by
  ext r r''
  simp only [Finset.sum_mul, Matrix.sum_apply, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  rcases r with x | s
  · rcases r'' with z | t
    · rw [mul_A_col]
      simp only [A_mul_row]
      by_cases hz : z.1.1 = ι.1 ∧ (z.1.2 : ℕ) = ι.2
      · have hle : (a :: L z).length ≤ j ι.1 := by
          rw [List.length_cons, L_length, hz.2]; exact ι.2.isLt
        have hcn : L (cn ι a z) = a :: L z := by
          simp only [cn, L_mk]; exact List.take_of_length_le hle
        have hA : A ι a (Sum.inl (cn ι a z)) (Sum.inl z) = 1 := by
          rw [consMatrix_inl_inl, if_pos]; exact ⟨rfl, hz.1, hz.2, hcn⟩
        have hcn1 : (cn ι a z).1.1 = ι.1 := rfl
        rw [hA, Int.cast_one, mul_one, wordMatrix_inl_inl, hcn, hcn1]
        rcases hL : L x with _ | ⟨c, u⟩
        · rw [P_nil_cons, ite_self]
          symm
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [consMatrix_inl_inl, if_neg, Int.cast_zero, zero_mul, mul_zero]
          rintro ⟨-, -, -, h4⟩
          rw [hL] at h4
          exact absurd h4 (by simp)
        · rw [P_cons_cons, Finset.sum_eq_single c]
          · rw [consMatrix_inl_inl, wordMatrix_inl_inl, tail_length₂, L_tl, hL, List.tail_cons, tail_fst]
            by_cases hx : x.1.1 = ι.1
            · by_cases hu : u.length = (ι.2 : ℕ)
              · simp [hx, hu, hz.1]
              · have hP : P M u (L z) = 0 := P_len M (by rw [L_length, hz.2]; exact hu)
                simp [hx, hu, hP]
            · simp [hx]
          · intro b _ hb
            rw [consMatrix_inl_inl, if_neg, Int.cast_zero, zero_mul, mul_zero]
            rintro ⟨-, -, -, h4⟩
            rw [L_tl, hL] at h4
            exact hb (List.cons.inj h4).1.symm
          · intro h; exact absurd (Finset.mem_univ _) h
      · have hA : A ι a (Sum.inl (cn ι a z)) (Sum.inl z) = 0 := by
          rw [consMatrix_inl_inl, if_neg]; rintro ⟨-, h2, h3, -⟩; exact hz ⟨h2, h3⟩
        rw [hA, Int.cast_zero, mul_zero]
        symm
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [consMatrix_inl_inl, wordMatrix_inl_inl]
        split_ifs with h1 h2
        · rw [P_len M, mul_zero, mul_zero]
          intro hl
          apply hz
          rw [L_length, L_length] at hl
          refine ⟨?_, ?_⟩
          · rw [← h2, tail_fst]; exact h1.1
          · rw [← hl]; exact h1.2.2.1
        all_goals simp
    · rw [mul_A_col_r]
      simp only [A_mul_row, th_lr, mul_zero, Finset.sum_const_zero]
  · rcases r'' with z | t
    · rw [mul_A_col, wordMatrix_inr_inl, zero_mul]
      simp only [A_mul_row_r, mul_zero, Finset.sum_const_zero]
    · rw [mul_A_col_r]
      simp only [A_mul_row_r, mul_zero, Finset.sum_const_zero]


def topE (n : ℕ) {J : Type} [Fintype J] (j : J → ℕ) : Idx n j ↪ R0 n j ⊕ Fin 3 where
  toFun x := Sum.inl ⟨⟨x.1, Fin.last (j x.1)⟩, x.2⟩
  inj' := by
    rintro ⟨i, f⟩ ⟨i', g⟩ h
    have h' := Sum.inl.inj h
    have hi : i = i' := congrArg (fun z : R0 n j => z.1.1) h'
    subst hi
    have := eq_of_heq (Sigma.mk.inj h').2
    subst this
    rfl

lemma topEmbedding_apply₂ (x : Idx n j) : topE n j x = Sum.inl ⟨⟨x.1, Fin.last (j x.1)⟩, x.2⟩ := rfl

lemma th_top (M : Matrix (Fin n) (Fin n) S) (w : Idx n j → S) :
    Function.extend (topE n j) w 0 ᵥ* th S M = Function.extend (topE n j) (tensorPowerAction j Mᵀ w) 0 := by
  funext r'
  simp only [vecMul, dotProduct]
  have key : ∑ r, Function.extend (topE n j) w 0 r * th S M r r' =
      ∑ x, w x * th S M (topE n j x) r' := by
    symm
    apply Fintype.sum_of_injective (topE n j) (topE n j).injective
    · intro r hr
      rw [Function.extend_apply' _ _ _ hr, Pi.zero_apply, zero_mul]
    · intro x
      rw [(topE n j).injective.extend_apply]
  rw [key]
  rcases r' with ⟨⟨i, k⟩, g⟩ | t
  · by_cases hk : k = Fin.last (j i)
    · subst hk
      rw [show (Sum.inl ⟨⟨i, Fin.last (j i)⟩, g⟩ : R0 n j ⊕ Fin 3) = topE n j ⟨i, g⟩ from rfl,
        (topE n j).injective.extend_apply]
      rw [Fintype.sum_sigma, Finset.sum_eq_single i]
      · simp only [tensorPowerAction, transpose_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [topEmbedding_apply₂, topEmbedding_apply₂, wordMatrix_inl_inl, if_pos rfl]
        simp only [L, P_ofFn]
        rw [mul_comm]
        rfl
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [topEmbedding_apply₂, topEmbedding_apply₂, wordMatrix_inl_inl, if_neg hi', mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Function.extend_apply', Pi.zero_apply]
      · refine Finset.sum_eq_zero fun x _ => ?_
        rw [topEmbedding_apply₂, wordMatrix_inl_inl]
        split_ifs with hi
        · rw [P_len, mul_zero]
          simp only [L, List.length_ofFn, Fin.val_last]
          intro hl
          apply hk
          apply Fin.ext
          simp only [Fin.val_last]
          dsimp only at hi
          rw [← hl, hi]
        · rw [mul_zero]
      · rintro ⟨⟨i', b⟩, h⟩
        have h' := Sum.inl.inj h
        have hp := congrArg Sigma.fst h'
        obtain ⟨hi, hk'⟩ := Sigma.mk.inj hp
        subst hi
        exact hk (eq_of_heq hk').symm
  · rw [Function.extend_apply', Pi.zero_apply]
    · refine Finset.sum_eq_zero fun x _ => ?_
      rw [topEmbedding_apply₂, th_lr, mul_zero]
    · rintro ⟨x, h⟩
      exact Sum.inl_ne_inr h

end CyclicModuleMatrices

open CyclicModuleMatrices in
open scoped Classical in
theorem carrierProperty_holds : TensorPowerAuxProperty := by
  intro n J _ j
  exact ⟨{
    R := R0 n j ⊕ Fin 3
    sp := ⟨Sum.inr, Sum.inr_injective⟩
    top := topE n j
    lv := lv0
    co := co0
    top_co := fun x => ⟨by simp [co0, topEmbedding_apply₂], by
      rintro ⟨t, ht⟩
      exact Sum.inr_ne_inl ht⟩
    ι := Σ i : J, Fin (j i)
    A := A
    sq := A_sq
    supp := A_supp
    inj := A_inj
    gen := A_gen
    θ := fun S _ => th S
    θ_A := fun S _ M i a => th_A M i a
    θ_zero := fun S _ M r r' h => th_zero M r r' h
    level_sp_eq_zero := fun _ => rfl
    θ_top := fun S _ M w => th_top M w }⟩

end MumfordTateTateForms
