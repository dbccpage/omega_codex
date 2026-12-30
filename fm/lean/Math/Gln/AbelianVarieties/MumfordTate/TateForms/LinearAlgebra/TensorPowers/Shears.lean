import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.CyclicModule

open Matrix

namespace MumfordTateTateForms

namespace ShearMatrices

open scoped Classical
open CyclicModuleMatrices

variable {n : ℕ} {J : Type} [Fintype J] {j : J → ℕ}
variable {S : Type} [CommRing S]

def ShearMatrixOrOne (Mv : (Σ i : J, Fin (j i)) → Matrix (Fin n) (Fin n) S) (i : J) (k : ℕ) :
    Matrix (Fin n) (Fin n) S :=
  if h : k < j i then Mv ⟨i, ⟨k, h⟩⟩ else 1

lemma slotMatrix_one (i : J) (k : ℕ) :
    ShearMatrixOrOne (1 : (Σ i : J, Fin (j i)) → Matrix (Fin n) (Fin n) S) i k = 1 := by
  unfold ShearMatrixOrOne; split_ifs <;> rfl

lemma slotMatrix_mul (Mv Nv : (Σ i : J, Fin (j i)) → Matrix (Fin n) (Fin n) S) (i : J) (k : ℕ) :
    ShearMatrixOrOne (Mv * Nv) i k = ShearMatrixOrOne Mv i k * ShearMatrixOrOne Nv i k := by
  unfold ShearMatrixOrOne; split_ifs <;> simp

lemma slotMatrix_apply_sigma (Mv : (Σ i : J, Fin (j i)) → Matrix (Fin n) (Fin n) S) (ι : Σ i : J, Fin (j i)) :
    ShearMatrixOrOne Mv ι.1 ι.2 = Mv ι := by
  unfold ShearMatrixOrOne; rw [dif_pos ι.2.isLt]

lemma slotMatrix_rev (Mv : (Σ i : J, Fin (j i)) → Matrix (Fin n) (Fin n) S) (i : J) (s : Fin (j i)) :
    ShearMatrixOrOne Mv i (j i - 1 - s) = Mv ⟨i, s.rev⟩ := by
  have hs := s.isLt
  have h : j i - 1 - (s : ℕ) < j i := by omega
  have e : (⟨j i - 1 - s, h⟩ : Fin (j i)) = s.rev := Fin.ext (by simp only [Fin.val_rev]; omega)
  unfold ShearMatrixOrOne
  rw [dif_pos h, e]

def PP (Mv : (Σ i : J, Fin (j i)) → Matrix (Fin n) (Fin n) S) (i : J) :
    List (Fin n) → List (Fin n) → S
  | [], [] => 1
  | a :: u, b :: w => ShearMatrixOrOne Mv i u.length a b * PP Mv i u w
  | [], _ :: _ => 0
  | _ :: _, [] => 0

variable (Mv : (Σ i : J, Fin (j i)) → Matrix (Fin n) (Fin n) S)

@[simp] lemma wordEntryProduct_nil_nil (i : J) : PP Mv i [] [] = 1 := rfl
@[simp] lemma wordEntryProduct_cons_cons (i : J) (a b : Fin n) (u w : List (Fin n)) :
    PP Mv i (a :: u) (b :: w) = ShearMatrixOrOne Mv i u.length a b * PP Mv i u w := rfl
@[simp] lemma wordEntryProduct_nil_cons (i : J) (b : Fin n) (w : List (Fin n)) : PP Mv i [] (b :: w) = 0 := rfl
@[simp] lemma wordEntryProduct_cons_nil (i : J) (a : Fin n) (u : List (Fin n)) : PP Mv i (a :: u) [] = 0 := rfl

lemma wordEntryProduct_of_length_ne (i : J) : ∀ {l1 l2 : List (Fin n)}, l1.length ≠ l2.length → PP Mv i l1 l2 = 0
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: u, _ :: w, h => by
    rw [wordEntryProduct_cons_cons, wordEntryProduct_of_length_ne i (l1 := u) (l2 := w) (by simpa using h), mul_zero]

lemma wordEntryProduct_ofFn (i : J) : ∀ (m : ℕ) (f g : Fin m → Fin n),
    PP Mv i (List.ofFn f) (List.ofFn g) = ∏ t : Fin m, ShearMatrixOrOne Mv i (m - 1 - t) (f t) (g t)
  | 0, f, g => by simp
  | m + 1, f, g => by
    rw [List.ofFn_succ, List.ofFn_succ, wordEntryProduct_cons_cons, wordEntryProduct_ofFn i m, Fin.prod_univ_succ,
      List.length_ofFn]
    congr 1
    all_goals first
      | rfl
      | exact Finset.prod_congr rfl fun t _ => by
          rw [show m + 1 - 1 - (t.succ : ℕ) = m - 1 - t by rw [Fin.val_succ]; omega]

def K2 (p : Σ i : J, Fin (j i + 1)) : Matrix (Fin (p.2 : ℕ) → Fin n) (Fin (p.2 : ℕ) → Fin n) S :=
  Matrix.of fun f g => ∏ t : Fin (p.2 : ℕ), ShearMatrixOrOne Mv p.1 ((p.2 : ℕ) - 1 - t) (f t) (g t)

omit Mv in
lemma slotwiseBlock_one (p : Σ i : J, Fin (j i + 1)) :
    K2 (1 : (Σ i : J, Fin (j i)) → Matrix (Fin n) (Fin n) S) p = 1 := by
  simp only [K2, slotMatrix_one]
  exact K_one p

omit Mv in
lemma slotwiseBlock_mul (Mv Nv : (Σ i : J, Fin (j i)) → Matrix (Fin n) (Fin n) S) (p : Σ i : J, Fin (j i + 1)) :
    K2 (Mv * Nv) p = K2 Mv p * K2 Nv p := by
  ext f h
  simp only [K2, of_apply, slotMatrix_mul, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

omit Mv in
lemma slotwiseBlock_const (M : Matrix (Fin n) (Fin n) S) (p : Σ i : J, Fin (j i + 1)) :
    K2 (fun _ => M) p = K M p := by
  ext f g
  simp only [K2, K, of_apply]
  refine Finset.prod_congr rfl fun t _ => ?_
  have h1 := p.2.isLt
  have h2 := t.isLt
  simp only [ShearMatrixOrOne]
  rw [dif_pos (by omega)]

omit Mv in
noncomputable def shearMatricesHom (S : Type) [CommRing S] :
    ((Σ i : J, Fin (j i)) → Matrix (Fin n) (Fin n) S) →* Matrix (R0 n j ⊕ Fin 3) (R0 n j ⊕ Fin 3) S where
  toFun Mv := fromBlocks (blockDiagonal' (fun p => K2 Mv p)) 0 0 1
  map_one' := by
    simp only [slotwiseBlock_one]
    exact (congrArg (fun X => fromBlocks X 0 0 (1 : Matrix (Fin 3) (Fin 3) S))
      blockDiagonal'_one).trans fromBlocks_one
  map_mul' M N := by
    simp only [slotwiseBlock_mul, blockDiagonal'_mul, fromBlocks_multiply]
    simp

omit Mv in
lemma th_eq (M : Matrix (Fin n) (Fin n) S) : th (n := n) (j := j) S M = shearMatricesHom S (fun _ => M) := by
  show fromBlocks (blockDiagonal' (fun p => K M p)) 0 0 1 =
    fromBlocks (blockDiagonal' (fun p => K2 (fun _ => M) p)) 0 0 1
  simp only [slotwiseBlock_const]

lemma slotwiseRep_inl_inl (x y : R0 n j) :
    shearMatricesHom S Mv (Sum.inl x) (Sum.inl y) = if x.1.1 = y.1.1 then PP Mv x.1.1 (L x) (L y) else 0 := by
  rw [show shearMatricesHom S Mv (Sum.inl x) (Sum.inl y) = blockDiagonal' (fun p => K2 Mv p) x y from rfl]
  obtain ⟨⟨i, k⟩, f⟩ := x
  obtain ⟨⟨i', k'⟩, g⟩ := y
  by_cases hi : i = i'
  · subst hi
    by_cases hk : k = k'
    · subst hk
      rw [blockDiagonal'_apply_eq, if_pos rfl]
      simp only [K2, of_apply, L, wordEntryProduct_ofFn]
    · rw [blockDiagonal'_apply_ne (fun p => K2 Mv p) f g
        (show (⟨i, k⟩ : Σ i : J, Fin (j i + 1)) ≠ ⟨i, k'⟩ from
          fun h => hk (eq_of_heq (Sigma.mk.inj h).2)), if_pos rfl, wordEntryProduct_of_length_ne]
      simp only [L, List.length_ofFn]
      exact fun h => hk (Fin.ext h)
  · rw [blockDiagonal'_apply_ne (fun p => K2 Mv p) f g
      (show (⟨i, k⟩ : Σ i : J, Fin (j i + 1)) ≠ ⟨i', k'⟩ from fun h => hi (congrArg Sigma.fst h)),
      if_neg hi]

lemma slotwiseRep_inl_inr (x : R0 n j) (t : Fin 3) : shearMatricesHom S Mv (Sum.inl x) (Sum.inr t) = 0 := rfl
lemma slotwiseRep_inr_inl (t : Fin 3) (x : R0 n j) : shearMatricesHom S Mv (Sum.inr t) (Sum.inl x) = 0 := rfl
lemma slotwiseRep_inr_inr (s t : Fin 3) :
    shearMatricesHom (n := n) (j := j) S Mv (Sum.inr s) (Sum.inr t) = (1 : Matrix (Fin 3) (Fin 3) S) s t := rfl

lemma slotwiseRep_apply_of_level_zero (r r' : R0 n j ⊕ Fin 3) (h : lv0 r = 0 ∨ lv0 r' = 0) :
    shearMatricesHom S Mv r r' = (1 : Matrix (R0 n j ⊕ Fin 3) (R0 n j ⊕ Fin 3) S) r r' := by
  rcases r with x | s <;> rcases r' with y | t
  · rw [slotwiseRep_inl_inl, one_apply]
    simp only [lv0, Sum.elim_inl] at h
    have hx := L_length x
    have hy := L_length y
    by_cases hxy : x = y
    · subst hxy
      have h0 : L x = [] := List.eq_nil_of_length_eq_zero (by rw [hx]; omega)
      rw [if_pos rfl, if_pos rfl, h0, wordEntryProduct_nil_nil]
    · rw [if_neg (fun h => hxy (Sum.inl.inj h))]
      split_ifs with hi
      · apply wordEntryProduct_of_length_ne
        intro hl
        apply hxy
        apply word_index_ext hi
        rw [hx, hy] at hl
        have h0x : (L x).length = 0 := by rw [hx]; omega
        have h0y : (L y).length = 0 := by rw [hy]; omega
        rw [List.eq_nil_of_length_eq_zero h0x, List.eq_nil_of_length_eq_zero h0y]
      · rfl
  · rw [slotwiseRep_inl_inr, one_apply_ne (by simp)]
  · rw [slotwiseRep_inr_inl, one_apply_ne (by simp)]
  · rw [slotwiseRep_inr_inr]
    simp [one_apply]

lemma slotwiseRep_mul_generator (ι : Σ i : J, Fin (j i)) (a : Fin n) :
    shearMatricesHom S Mv * (A ι a).map (Int.cast : ℤ → S) =
      (∑ b, Mv ι b a • (A ι b).map (Int.cast : ℤ → S)) * shearMatricesHom S Mv := by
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
        rw [hA, Int.cast_one, mul_one, slotwiseRep_inl_inl, hcn, hcn1]
        rcases hL : L x with _ | ⟨c, u⟩
        · rw [wordEntryProduct_nil_cons, ite_self]
          symm
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [consMatrix_inl_inl, if_neg, Int.cast_zero, zero_mul, mul_zero]
          rintro ⟨-, -, -, h4⟩
          rw [hL] at h4
          exact absurd h4 (by simp)
        · rw [wordEntryProduct_cons_cons, Finset.sum_eq_single c]
          · rw [consMatrix_inl_inl, slotwiseRep_inl_inl, tail_length₂, L_tl, hL, List.tail_cons, tail_fst]
            by_cases hx : x.1.1 = ι.1
            · by_cases hu : u.length = (ι.2 : ℕ)
              · simp [hx, hu, hz.1, slotMatrix_apply_sigma]
              · have hP : ∀ i', PP Mv i' u (L z) = 0 := fun i' =>
                  wordEntryProduct_of_length_ne Mv i' (by rw [L_length, hz.2]; exact hu)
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
        rw [consMatrix_inl_inl, slotwiseRep_inl_inl]
        split_ifs with h1 h2
        · rw [wordEntryProduct_of_length_ne Mv, mul_zero, mul_zero]
          intro hl
          apply hz
          rw [L_length, L_length] at hl
          refine ⟨?_, ?_⟩
          · rw [← h2, tail_fst]; exact h1.1
          · rw [← hl]; exact h1.2.2.1
        all_goals simp
    · rw [mul_A_col_r]
      simp only [A_mul_row, slotwiseRep_inl_inr, mul_zero, Finset.sum_const_zero]
  · rcases r'' with z | t
    · rw [mul_A_col, slotwiseRep_inr_inl, zero_mul]
      simp only [A_mul_row_r, mul_zero, Finset.sum_const_zero]
    · rw [mul_A_col_r]
      simp only [A_mul_row_r, mul_zero, Finset.sum_const_zero]

omit [Fintype J] in
def sl : (Σ i : J, Fin (j i)) ≃ (Σ i : J, Fin (j i)) where
  toFun x := ⟨x.1, x.2.rev⟩
  invFun x := ⟨x.1, x.2.rev⟩
  left_inv x := by obtain ⟨i, s⟩ := x; simp
  right_inv x := by obtain ⟨i, s⟩ := x; simp

lemma extend_top_vecMul_slotwiseRep (w : Idx n j → S) :
    Function.extend (topE n j) w 0 ᵥ* shearMatricesHom S Mv = Function.extend (topE n j)
      (fun x => slotwiseTensorAction (fun s => (Mv (sl ⟨x.1, s⟩))ᵀ) (fun b => w ⟨x.1, b⟩) x.2) 0 := by
  funext r'
  simp only [vecMul, dotProduct]
  have key : ∑ r, Function.extend (topE n j) w 0 r * shearMatricesHom S Mv r r' =
      ∑ x, w x * shearMatricesHom S Mv (topE n j x) r' := by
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
      · simp only [slotwiseTensorAction, transpose_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [topEmbedding_apply₂, topEmbedding_apply₂, slotwiseRep_inl_inl, if_pos rfl]
        simp only [L, wordEntryProduct_ofFn]
        rw [mul_comm]
        congr 1
        exact Finset.prod_congr rfl fun t _ => congrFun (congrFun (slotMatrix_rev Mv i t) _) _
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [topEmbedding_apply₂, topEmbedding_apply₂, slotwiseRep_inl_inl, if_neg hi', mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Function.extend_apply', Pi.zero_apply]
      · refine Finset.sum_eq_zero fun x _ => ?_
        rw [topEmbedding_apply₂, slotwiseRep_inl_inl]
        split_ifs with hi
        · rw [wordEntryProduct_of_length_ne, mul_zero]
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
      rw [topEmbedding_apply₂, slotwiseRep_inl_inr, mul_zero]
    · rintro ⟨x, h⟩
      exact Sum.inl_ne_inr h

lemma slotwiseRep_mulVec_extend_top (w : Idx n j → S) :
    shearMatricesHom S Mv *ᵥ Function.extend (topE n j) w 0 = Function.extend (topE n j)
      (fun x => slotwiseTensorAction (fun s => Mv (sl ⟨x.1, s⟩)) (fun b => w ⟨x.1, b⟩) x.2) 0 := by
  funext r
  simp only [mulVec, dotProduct]
  have key : ∑ r', shearMatricesHom S Mv r r' * Function.extend (topE n j) w 0 r' =
      ∑ x, shearMatricesHom S Mv r (topE n j x) * w x := by
    symm
    apply Fintype.sum_of_injective (topE n j) (topE n j).injective
    · intro r' hr
      rw [Function.extend_apply' _ _ _ hr, Pi.zero_apply, mul_zero]
    · intro x
      rw [(topE n j).injective.extend_apply]
  rw [key]
  rcases r with ⟨⟨i, k⟩, g⟩ | t
  · by_cases hk : k = Fin.last (j i)
    · subst hk
      rw [show (Sum.inl ⟨⟨i, Fin.last (j i)⟩, g⟩ : R0 n j ⊕ Fin 3) = topE n j ⟨i, g⟩ from rfl,
        (topE n j).injective.extend_apply]
      rw [Fintype.sum_sigma, Finset.sum_eq_single i]
      · simp only [slotwiseTensorAction]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [topEmbedding_apply₂, topEmbedding_apply₂, slotwiseRep_inl_inl, if_pos rfl]
        simp only [L, wordEntryProduct_ofFn]
        congr 1
        exact Finset.prod_congr rfl fun t _ => congrFun (congrFun (slotMatrix_rev Mv i t) _) _
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [topEmbedding_apply₂, topEmbedding_apply₂, slotwiseRep_inl_inl, if_neg (Ne.symm hi'), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Function.extend_apply', Pi.zero_apply]
      · refine Finset.sum_eq_zero fun x _ => ?_
        rw [topEmbedding_apply₂, slotwiseRep_inl_inl]
        split_ifs with hi
        · rw [wordEntryProduct_of_length_ne, zero_mul]
          simp only [L, List.length_ofFn, Fin.val_last]
          intro hl
          apply hk
          apply Fin.ext
          simp only [Fin.val_last]
          dsimp only at hi
          rw [hl, hi]
        · rw [zero_mul]
      · rintro ⟨⟨i', b⟩, h⟩
        have h' := Sum.inl.inj h
        have hp := congrArg Sigma.fst h'
        obtain ⟨hi, hk'⟩ := Sigma.mk.inj hp
        subst hi
        exact hk (eq_of_heq hk').symm
  · rw [Function.extend_apply', Pi.zero_apply]
    · refine Finset.sum_eq_zero fun x _ => ?_
      rw [topEmbedding_apply₂, slotwiseRep_inr_inl, zero_mul]
    · rintro ⟨x, h⟩
      exact Sum.inl_ne_inr h

end ShearMatrices

end MumfordTateTateForms
