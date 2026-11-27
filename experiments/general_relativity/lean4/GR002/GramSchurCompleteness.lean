import GR002.ExactRat

/-!
# Finite Gram / Schur-Complement Completeness over `Q`

Proves for arbitrary `p, c : Nat` and any normal-equation solution
`G_PP X = G_PC` (supporting singular `G_PP` via `X = G_PP^+ G_PC`):
1. `schur_block_congruence`: `U^T G U = blockDiag(G_PP, S)` for
   `U = [[I, -X], [0, I]]` and `S = G_CC - G_CP X`.
2. `schur_quadratic_identity` and `schur_psd_of_joint_psd` (`G` PSD `→` `S` PSD).
3. `residual_orthogonal_to_products` and `schur_eq_residual_gram` (`S = G_{R,R}`
   where `R_k = C_k - ∑_i X_{i k} P_i`).
4. `schur_zero_iff_connected_in_product_span`: `S = 0 ↔ ∀ k, C_k ∈ span(P)`.
5. `schur_kernel_iff_comb_in_product_span`: `S β = 0 ↔ linComb C β ∈ span(P)`.
6. Exact `null_cone/gram_example.json` 6×6 witness (`P` rank 2, `S` rank 1).

Certifies completeness/incompleteness only for the supplied finite family
`(P, C)`, not for unexamined boundary preparations.
-/

namespace GR002.GramSchurCompleteness

open GR002.ExactRat

private def forallFinDec : ∀ {n : Nat} (P : Fin n → Prop) [∀ i, Decidable (P i)],
    Decidable (∀ i, P i)
  | 0, _, _ => isTrue (fun i => Fin.elim0 i)
  | _ + 1, P, inst =>
    match inst 0, @forallFinDec _ (fun i => P i.succ) (fun i => inst i.succ) with
    | isFalse h0, _ => isFalse (fun hall => h0 (hall 0))
    | _, isFalse hs => isFalse (fun hall => hs (fun i => hall i.succ))
    | isTrue h0, isTrue hs => isTrue (fun i => Fin.cases h0 hs i)

local instance {n : Nat} {P : Fin n → Prop} [∀ i, Decidable (P i)] :
    Decidable (∀ i, P i) := forallFinDec P

local instance {n : Nat} : DecidableEq (QVec n) :=
  fun u v =>
    match forallFinDec (fun i => u i = v i) with
    | isTrue h => isTrue (funext h)
    | isFalse h => isFalse (fun heq => h (fun i => congrFun heq i))

local instance {m n : Nat} : DecidableEq (Mat m n) :=
  fun A B =>
    match forallFinDec (fun i => A i = B i) with
    | isTrue h => isTrue (funext h)
    | isFalse h => isFalse (fun heq => h (fun i => congrFun heq i))

def schurComplement {p c : Nat}
    (G_CC : Mat c c) (G_CP : Mat c p) (G_PP_plus : Mat p p) (G_PC : Mat p c) : Mat c c :=
  matSub G_CC (matMul G_CP (matMul G_PP_plus G_PC))

/-! ### Block Matrix Operations on `Fin p ⊕ Fin c` -/

def blockMat {p c : Nat} (A : Mat p p) (B : Mat p c) (C : Mat c p) (D : Mat c c) :
    (Fin p ⊕ Fin c) → (Fin p ⊕ Fin c) → Q
  | Sum.inl i, Sum.inl j => A i j
  | Sum.inl i, Sum.inr j => B i j
  | Sum.inr i, Sum.inl j => C i j
  | Sum.inr i, Sum.inr j => D i j

def sumSplit {p c : Nat} (f : (Fin p ⊕ Fin c) → Q) : Q :=
  sumFin (fun i => f (Sum.inl i)) + sumFin (fun j => f (Sum.inr j))

def transposeSum {p c : Nat} (M : (Fin p ⊕ Fin c) → (Fin p ⊕ Fin c) → Q) :
    (Fin p ⊕ Fin c) → (Fin p ⊕ Fin c) → Q :=
  fun a b => M b a

def matMulSum {p c : Nat}
    (M N : (Fin p ⊕ Fin c) → (Fin p ⊕ Fin c) → Q) :
    (Fin p ⊕ Fin c) → (Fin p ⊕ Fin c) → Q :=
  fun a b => sumSplit (fun t => M a t * N t b)

def quadFormSum {p c : Nat}
    (z : (Fin p ⊕ Fin c) → Q) (M : (Fin p ⊕ Fin c) → (Fin p ⊕ Fin c) → Q) : Q :=
  sumSplit (fun a => z a * sumSplit (fun b => M a b * z b))

theorem sumFin_zero_fn {n : Nat} : sumFin (fun _ : Fin n => (0 : Q)) = 0 :=
  sumOver_zero (List.finRange n)

theorem sumOver_ite_eq {E : Type} [DecidableEq E]
    (l : List E) (hnd : l.Nodup) (i : E) (hmem : i ∈ l) (v : Q) :
    sumOver l (fun t => if t = i then v else 0) = v := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [sumOver_cons]
    cases hnd with
    | cons hx_notin hnd_xs =>
      by_cases hxi : x = i
      · subst hxi
        have hrest : sumOver xs (fun t => if t = x then v else 0) = 0 := by
          apply sumOver_eq_zero_of_all_zero
          intro y hy
          have hne : y ≠ x := (hx_notin y hy).symm
          simp [hne]
        simp [hrest, Q.add_zero]
      · have hmem_xs : i ∈ xs := by
          cases hmem with
          | head => exact absurd rfl hxi
          | tail _ h => exact h
        simp [hxi, Q.zero_add, ih hnd_xs hmem_xs]

theorem sumFin_id_left {n : Nat} (g : Fin n → Q) (i : Fin n) :
    sumFin (fun t => (if i = t then (1 : Q) else 0) * g t) = g i := by
  have hsplit : (fun t => (if i = t then (1 : Q) else 0) * g t) =
      (fun t => if t = i then g i else 0) := by
    funext t
    by_cases hit : i = t
    · subst hit; simp [Q.one_mul]
    · have hti : t ≠ i := fun h => hit h.symm
      simp [hit, hti, Q.zero_mul]
  rw [hsplit]
  exact sumOver_ite_eq (List.finRange n) (List.nodup_finRange n) i (List.mem_finRange i) (g i)

theorem sumFin_id_left_sym {n : Nat} (g : Fin n → Q) (i : Fin n) :
    sumFin (fun t => (if t = i then (1 : Q) else 0) * g t) = g i := by
  have heq : (fun t => (if t = i then (1 : Q) else 0) * g t) =
      (fun t => (if i = t then (1 : Q) else 0) * g t) := by
    funext t
    by_cases hit : i = t
    · subst hit; simp
    · have hti : t ≠ i := fun h => hit h.symm
      simp [hit, hti]
  rw [heq]
  exact sumFin_id_left g i

theorem sumFin_id_right {n : Nat} (g : Fin n → Q) (j : Fin n) :
    sumFin (fun t => g t * (if t = j then (1 : Q) else 0)) = g j := by
  have heq : (fun t => g t * (if t = j then (1 : Q) else 0)) =
      (fun t => (if j = t then (1 : Q) else 0) * g t) := by
    funext t
    by_cases hjt : j = t
    · subst hjt; simp [Q.mul_one, Q.one_mul]
    · have htj : t ≠ j := fun h => hjt h.symm
      simp [hjt, htj, Q.mul_zero, Q.zero_mul]
  rw [heq]
  exact sumFin_id_left g j

/-- 1. General algebraic Schur block congruence (`U^T G U = diag(G_PP, S)`). -/
theorem schur_block_congruence {p c : Nat}
    (G_PP : Mat p p) (G_PC : Mat p c) (G_CP : Mat c p) (G_CC : Mat c c)
    (G_PP_plus : Mat p p)
    (h_symP : transpose G_PP = G_PP)
    (h_symCross : G_CP = transpose G_PC)
    (h_normal : matMul G_PP (matMul G_PP_plus G_PC) = G_PC) :
    let X := matMul G_PP_plus G_PC
    let G := blockMat G_PP G_PC G_CP G_CC
    let U := blockMat (idMat p) (matNeg X) (zeroMat c p) (idMat c)
    let S := schurComplement G_CC G_CP G_PP_plus G_PC
    matMulSum (transposeSum U) (matMulSum G U) =
      blockMat G_PP (zeroMat p c) (zeroMat c p) S := by
  intro X G U S
  have hGX : matMul G_PP X = G_PC := h_normal
  have hXT_GPP : matMul (transpose X) G_PP = G_CP := by
    have ht := congrArg transpose hGX
    rw [transpose_matMul, h_symP, ← h_symCross] at ht
    exact ht
  funext a b
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      dsimp [G, U, matMulSum, transposeSum, sumSplit, blockMat, idMat, zeroMat]
      have h1 : ∀ t : Fin p, (if t = i then (1 : Q) else 0) *
          (sumFin (fun s => G_PP t s * (if s = j then 1 else 0)) +
           sumFin (fun s => G_PC t s * 0)) =
          (if t = i then (1 : Q) else 0) * G_PP t j := by
        intro t
        have hs1 := sumFin_id_right (fun s => G_PP t s) j
        have hs2 : sumFin (fun s => G_PC t s * (0 : Q)) = 0 := by
          apply sumOver_eq_zero_of_all_zero; intro s _; exact Q.mul_zero _
        rw [hs1, hs2, Q.add_zero]
      have h2 : sumFin (fun t : Fin c => (0 : Q) *
          (sumFin (fun s => G_CP t s * (if s = j then 1 else 0)) +
           sumFin (fun s => G_CC t s * 0))) = 0 := by
        apply sumOver_eq_zero_of_all_zero; intro t _; exact Q.zero_mul _
      rw [show (fun t : Fin p => (if t = i then (1 : Q) else 0) *
          (sumFin (fun s => G_PP t s * (if s = j then 1 else 0)) +
           sumFin (fun s => G_PC t s * 0))) =
          (fun t : Fin p => (if t = i then (1 : Q) else 0) * G_PP t j) from funext h1]
      rw [h2, Q.add_zero]
      exact sumFin_id_left_sym (fun t => G_PP t j) i
    | inr j =>
      dsimp [G, U, matMulSum, transposeSum, sumSplit, blockMat, idMat, zeroMat, matNeg]
      have h2 : sumFin (fun t : Fin c => (0 : Q) *
          (sumFin (fun s => G_CP t s * (-X s j)) +
           sumFin (fun s => G_CC t s * (if s = j then 1 else 0)))) = 0 := by
        apply sumOver_eq_zero_of_all_zero; intro t _; exact Q.zero_mul _
      rw [h2, Q.add_zero]
      have h1 : (fun t : Fin p => (if t = i then (1 : Q) else 0) *
          (sumFin (fun s => G_PP t s * (-X s j)) +
           sumFin (fun s => G_PC t s * (if s = j then 1 else 0)))) =
          (fun t : Fin p => (if t = i then (1 : Q) else 0) *
            (-(sumFin (fun s => G_PP t s * X s j)) + G_PC t j)) := by
        funext t
        congr 1
        have hs1 : sumFin (fun s => G_PP t s * (-X s j)) =
            -(sumFin (fun s => G_PP t s * X s j)) := by
          rw [← sumFin_neg]
          congr 1; funext s; exact Q.mul_neg _ _
        have hs2 := sumFin_id_right (fun s => G_PC t s) j
        rw [hs1, hs2]
      rw [h1, sumFin_id_left_sym (fun t => -(sumFin (fun s => G_PP t s * X s j)) + G_PC t j) i]
      have hGXij := congrFun (congrFun hGX i) j
      dsimp [matMul] at hGXij
      rw [hGXij, Q.neg_add_cancel]
  | inr i =>
    cases b with
    | inl j =>
      dsimp [G, U, matMulSum, transposeSum, sumSplit, blockMat, idMat, zeroMat, matNeg]
      have h1 : (fun t : Fin p => (-X t i) *
          (sumFin (fun s => G_PP t s * (if s = j then 1 else 0)) +
           sumFin (fun s => G_PC t s * 0))) =
          (fun t : Fin p => -(X t i * G_PP t j)) := by
        funext t
        have hs1 := sumFin_id_right (fun s => G_PP t s) j
        have hs2 : sumFin (fun s => G_PC t s * (0 : Q)) = 0 := by
          apply sumOver_eq_zero_of_all_zero; intro s _; exact Q.mul_zero _
        rw [hs1, hs2, Q.add_zero, Q.neg_mul]
      have h2 : (fun t : Fin c => (if t = i then (1 : Q) else 0) *
          (sumFin (fun s => G_CP t s * (if s = j then 1 else 0)) +
           sumFin (fun s => G_CC t s * 0))) =
          (fun t : Fin c => (if t = i then (1 : Q) else 0) * G_CP t j) := by
        funext t
        have hs1 := sumFin_id_right (fun s => G_CP t s) j
        have hs2 : sumFin (fun s => G_CC t s * (0 : Q)) = 0 := by
          apply sumOver_eq_zero_of_all_zero; intro s _; exact Q.mul_zero _
        rw [hs1, hs2, Q.add_zero]
      rw [h1, h2, sumFin_neg, sumFin_id_left_sym (fun t => G_CP t j) i]
      have hXTij := congrFun (congrFun hXT_GPP i) j
      dsimp [matMul, transpose] at hXTij
      rw [hXTij, Q.neg_add_cancel]
    | inr j =>
      dsimp [G, U, S, matMulSum, transposeSum, sumSplit, blockMat, idMat, zeroMat, matNeg,
        schurComplement, matSub]
      have h1 : (fun t : Fin p => (-X t i) *
          (sumFin (fun s => G_PP t s * (-X s j)) +
           sumFin (fun s => G_PC t s * (if s = j then 1 else 0)))) =
          (fun t : Fin p => X t i * (sumFin (fun s => G_PP t s * X s j) - G_PC t j)) := by
        funext t
        have hs1 : sumFin (fun s => G_PP t s * (-X s j)) =
            -(sumFin (fun s => G_PP t s * X s j)) := by
          rw [← sumFin_neg]; congr 1; funext s; exact Q.mul_neg _ _
        have hs2 := sumFin_id_right (fun s => G_PC t s) j
        rw [hs1, hs2]
        rat_ring
      have h2 : (fun t : Fin c => (if t = i then (1 : Q) else 0) *
          (sumFin (fun s => G_CP t s * (-X s j)) +
           sumFin (fun s => G_CC t s * (if s = j then 1 else 0)))) =
          (fun t : Fin c => (if t = i then (1 : Q) else 0) *
            (-(sumFin (fun s => G_CP t s * X s j)) + G_CC t j)) := by
        funext t
        have hs1 : sumFin (fun s => G_CP t s * (-X s j)) =
            -(sumFin (fun s => G_CP t s * X s j)) := by
          rw [← sumFin_neg]; congr 1; funext s; exact Q.mul_neg _ _
        have hs2 := sumFin_id_right (fun s => G_CC t s) j
        rw [hs1, hs2]
      rw [h1, h2, sumFin_id_left_sym (fun t => -(sumFin (fun s => G_CP t s * X s j)) + G_CC t j) i]
      have h0 : sumFin (fun t : Fin p => X t i * (sumFin (fun s => G_PP t s * X s j) - G_PC t j)) = 0 := by
        apply sumOver_eq_zero_of_all_zero
        intro t _
        have hGXt := congrFun (congrFun hGX t) j
        dsimp [matMul] at hGXt
        rw [hGXt, Q.sub_self, Q.mul_zero]
      rw [h0, Q.zero_add]
      dsimp [matMul, X]
      have heq : (sumFin fun t => G_CP i t * sumFin fun t_1 => G_PP_plus t t_1 * G_PC t_1 j) =
          (sumFin fun t => G_CP i t * sumFin fun t_1 => G_PC t_1 j * G_PP_plus t t_1) := by
        congr 1; funext t; congr 1; congr 1; funext t1; exact Q.mul_comm _ _
      rw [heq]
      rat_ring

/-- 2. Quadratic form decomposition. -/
theorem schur_quadratic_identity {p c : Nat}
    (G_PP : Mat p p) (G_PC : Mat p c) (G_CP : Mat c p) (G_CC : Mat c c)
    (G_PP_plus : Mat p p)
    (_h_symP : transpose G_PP = G_PP)
    (h_symCross : G_CP = transpose G_PC)
    (h_normal : matMul G_PP (matMul G_PP_plus G_PC) = G_PC)
    (u : QVec p) (w : QVec c) :
    let X := matMul G_PP_plus G_PC
    let S := schurComplement G_CC G_CP G_PP_plus G_PC
    quadFormSum (Sum.elim u w) (blockMat G_PP G_PC G_CP G_CC) =
      quadForm (vadd u (mulVec X w)) G_PP + quadForm w S := by
  intro X S
  have hGX : matMul G_PP X = G_PC := h_normal
  have hXT_GPP : matMul (transpose X) G_PP = G_CP := by
    have ht := congrArg transpose hGX
    rw [transpose_matMul, _h_symP, ← h_symCross] at ht
    exact ht
  have h_u_G_Xw : dotVec u (mulVec G_PP (mulVec X w)) = dotVec u (mulVec G_PC w) := by
    rw [← mulVec_matMul, hGX]
  have h_Xw_G_u : dotVec (mulVec X w) (mulVec G_PP u) = dotVec w (mulVec G_CP u) := by
    rw [dotVec_comm, dotVec_mulVec_transpose, ← mulVec_matMul, hXT_GPP, dotVec_comm]
  have h_Xw_G_Xw : dotVec (mulVec X w) (mulVec G_PP (mulVec X w)) =
      dotVec w (mulVec (matMul G_CP X) w) := by
    rw [← mulVec_matMul, hGX, dotVec_mulVec_transpose, ← h_symCross, ← mulVec_matMul]
    exact dotVec_comm _ _
  have hL : quadForm (vadd u (mulVec X w)) G_PP =
      quadForm u G_PP + dotVec u (mulVec G_PC w) + dotVec w (mulVec G_CP u) +
      dotVec w (mulVec (matMul G_CP X) w) := by
    dsimp [quadForm]
    rw [mulVec_add, dotVec_add_left, dotVec_add_right, dotVec_add_right,
      h_u_G_Xw, h_Xw_G_u, h_Xw_G_Xw]
    rat_ring
  have hR : quadForm w S = dotVec w (mulVec G_CC w) - dotVec w (mulVec (matMul G_CP X) w) := by
    have hm : mulVec (matSub G_CC (matMul G_CP X)) w =
        vsub (mulVec G_CC w) (mulVec (matMul G_CP X) w) := by
      funext i
      dsimp [mulVec, matSub, vsub]
      rw [← sumFin_sub]
      congr 1; funext j; exact Q.sub_mul _ _ _
    dsimp [quadForm, S, schurComplement]
    change dotVec w (mulVec (matSub G_CC (matMul G_CP X)) w) = _
    rw [hm, dotVec_sub_right]
  dsimp [quadFormSum, sumSplit, Sum.elim, blockMat]
  have hs1 : sumFin (fun i : Fin p => u i * (sumFin (fun j => G_PP i j * u j) +
      sumFin (fun j => G_PC i j * w j))) =
      quadForm u G_PP + dotVec u (mulVec G_PC w) := by
    dsimp [quadForm, dotVec, mulVec]
    rw [← sumFin_add]
    congr 1; funext i; exact Q.mul_add _ _ _
  have hs2 : sumFin (fun i : Fin c => w i * (sumFin (fun j => G_CP i j * u j) +
      sumFin (fun j => G_CC i j * w j))) =
      dotVec w (mulVec G_CP u) + dotVec w (mulVec G_CC w) := by
    dsimp [dotVec, mulVec]
    rw [← sumFin_add]
    congr 1; funext i; exact Q.mul_add _ _ _
  rw [hs1, hs2, hL, hR]
  rat_ring

/-- PSD inheritance: if the joint block Gram matrix is PSD, then `S` is PSD. -/
theorem schur_psd_of_joint_psd {p c : Nat}
    (G_PP : Mat p p) (G_PC : Mat p c) (G_CP : Mat c p) (G_CC : Mat c c)
    (G_PP_plus : Mat p p)
    (h_symP : transpose G_PP = G_PP)
    (h_symCross : G_CP = transpose G_PC)
    (h_normal : matMul G_PP (matMul G_PP_plus G_PC) = G_PC)
    (h_psd : ∀ z : Fin p ⊕ Fin c → Q, 0 ≤ quadFormSum z (blockMat G_PP G_PC G_CP G_CC)) :
    ∀ w : QVec c, 0 ≤ quadForm w (schurComplement G_CC G_CP G_PP_plus G_PC) := by
  intro w
  let X := matMul G_PP_plus G_PC
  let u := vneg (mulVec X w)
  have hqid := schur_quadratic_identity G_PP G_PC G_CP G_CC G_PP_plus
    h_symP h_symCross h_normal u w
  have hu0 : vadd u (mulVec X w) = vzero := by
    funext i; dsimp [u, vadd, vneg, vzero]; exact Q.neg_add_cancel _
  have hq0 : quadForm (vadd u (mulVec X w)) G_PP = 0 := by
    rw [hu0]
    dsimp [quadForm, dotVec, vzero]
    apply sumOver_eq_zero_of_all_zero; intro i _; exact Q.zero_mul _
  dsimp only at hqid
  rw [hq0, Q.zero_add] at hqid
  rw [← hqid]
  exact h_psd (Sum.elim u w)

/-! ### Vector Gram Realization and Span / Kernel Equivalences -/

def gramMat {k l d : Nat} (V : Fin k → QVec d) (W : Fin l → QVec d) : Mat k l :=
  fun i j => dotVec (V i) (W j)

def residualVecs {p c d : Nat} (P : Fin p → QVec d) (C : Fin c → QVec d) (X : Mat p c) :
    Fin c → QVec d :=
  fun k => vsub (C k) (linComb P (fun i => X i k))

theorem residual_orthogonal_to_products {p c d : Nat}
    (P : Fin p → QVec d) (C : Fin c → QVec d) (X : Mat p c)
    (h_normal : matMul (gramMat P P) X = gramMat P C) :
    ∀ (i : Fin p) (k : Fin c), dotVec (P i) (residualVecs P C X k) = 0 := by
  intro i k
  dsimp [residualVecs]
  rw [dotVec_sub_right, dotVec_linComb_right]
  have hik := congrFun (congrFun h_normal i) k
  dsimp [matMul, gramMat] at hik
  have heq : (fun t => X t k * dotVec (P i) (P t)) =
      (fun t => dotVec (P i) (P t) * X t k) := funext (fun t => Q.mul_comm _ _)
  rw [heq, hik, Q.sub_self]

theorem schur_eq_residual_gram {p c d : Nat}
    (P : Fin p → QVec d) (C : Fin c → QVec d) (G_PP_plus : Mat p p)
    (h_normal : matMul (gramMat P P) (matMul G_PP_plus (gramMat P C)) = gramMat P C) :
    let X := matMul G_PP_plus (gramMat P C)
    schurComplement (gramMat C C) (gramMat C P) G_PP_plus (gramMat P C) =
      gramMat (residualVecs P C X) (residualVecs P C X) := by
  intro X
  have horth := residual_orthogonal_to_products P C X h_normal
  funext k l
  have hRl : dotVec (C k) (residualVecs P C X l) =
      dotVec (residualVecs P C X k) (residualVecs P C X l) := by
    have hperp : dotVec (linComb P (fun i => X i k)) (residualVecs P C X l) = 0 := by
      rw [dotVec_linComb_left]
      apply sumOver_eq_zero_of_all_zero
      intro i _
      rw [horth i l, Q.mul_zero]
    change dotVec (C k) (residualVecs P C X l) =
      dotVec (vsub (C k) (linComb P (fun i => X i k))) (residualVecs P C X l)
    rw [dotVec_sub_left, hperp, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
  dsimp [gramMat]
  rw [← hRl]
  dsimp [schurComplement, matSub, matMul, gramMat, X, residualVecs]
  rw [dotVec_sub_right, dotVec_linComb_right]
  congr 1
  congr 1; funext i
  exact Q.mul_comm _ _

/-- Main Completeness Equivalence: `S = 0` iff every connected vector `C k` lies in `span(P)`. -/
theorem schur_zero_iff_connected_in_product_span {p c d : Nat}
    (P : Fin p → QVec d) (C : Fin c → QVec d) (G_PP_plus : Mat p p)
    (h_normal : matMul (gramMat P P) (matMul G_PP_plus (gramMat P C)) = gramMat P C) :
    let S := schurComplement (gramMat C C) (gramMat C P) G_PP_plus (gramMat P C)
    (S = zeroMat c c) ↔ (∀ k : Fin c, ∃ α : QVec p, C k = linComb P α) := by
  intro S
  let X := matMul G_PP_plus (gramMat P C)
  have hS : S = gramMat (residualVecs P C X) (residualVecs P C X) :=
    schur_eq_residual_gram P C G_PP_plus h_normal
  have horth := residual_orthogonal_to_products P C X h_normal
  constructor
  · intro hS0 k
    have hkk := congrFun (congrFun hS0 k) k
    rw [hS] at hkk
    dsimp [gramMat, zeroMat] at hkk
    have hRk0 : residualVecs P C X k = vzero := (dotVec_self_eq_zero_iff _).mp hkk
    refine ⟨fun i => X i k, ?_⟩
    funext a
    have ha := congrFun hRk0 a
    dsimp [residualVecs, vsub, vzero] at ha
    exact Q.eq_of_sub_eq_zero ha
  · intro hspan
    rw [hS]
    funext k l
    rcases hspan k with ⟨α, hα⟩
    have hRk_Ck : dotVec (residualVecs P C X k) (C k) = 0 := by
      rw [hα, dotVec_linComb_right]
      apply sumOver_eq_zero_of_all_zero
      intro i _
      rw [dotVec_comm, horth i k, Q.mul_zero]
    have hRk_sq : dotVec (residualVecs P C X k) (residualVecs P C X k) = 0 := by
      have hperp : dotVec (residualVecs P C X k) (linComb P (fun i => X i k)) = 0 := by
        rw [dotVec_linComb_right]
        apply sumOver_eq_zero_of_all_zero
        intro i _
        rw [dotVec_comm, horth i k, Q.mul_zero]
      dsimp [residualVecs]
      rw [dotVec_sub_right]
      change dotVec (residualVecs P C X k) (C k) -
          dotVec (residualVecs P C X k) (linComb P (fun i => X i k)) = 0
      rw [hRk_Ck, hperp, Q.sub_self]
    have hRk0 : residualVecs P C X k = vzero := (dotVec_self_eq_zero_iff _).mp hRk_sq
    dsimp [gramMat, zeroMat]
    rw [hRk0]
    dsimp [dotVec, vzero]
    apply sumOver_eq_zero_of_all_zero; intro a _; exact Q.zero_mul _

/-- Kernel Characterization: `ker(S)` consists exactly of combinations of `C` in `span(P)`. -/
theorem schur_kernel_iff_comb_in_product_span {p c d : Nat}
    (P : Fin p → QVec d) (C : Fin c → QVec d) (G_PP_plus : Mat p p)
    (h_normal : matMul (gramMat P P) (matMul G_PP_plus (gramMat P C)) = gramMat P C)
    (β : QVec c) :
    let S := schurComplement (gramMat C C) (gramMat C P) G_PP_plus (gramMat P C)
    (mulVec S β = vzero) ↔ (∃ α : QVec p, linComb C β = linComb P α) := by
  intro S
  let X := matMul G_PP_plus (gramMat P C)
  have hS : S = gramMat (residualVecs P C X) (residualVecs P C X) :=
    schur_eq_residual_gram P C G_PP_plus h_normal
  have horth := residual_orthogonal_to_products P C X h_normal
  let R := residualVecs P C X
  have hR_comb : linComb R β =
      vsub (linComb C β) (linComb P (fun i => sumFin (fun k => X i k * β k))) := by
    funext a
    calc sumFin (fun k => β k * (C k a - sumFin (fun i => X i k * P i a)))
      _ = sumFin (fun k => β k * C k a - β k * sumFin (fun i => X i k * P i a)) := by
          congr 1; funext k; exact Q.mul_sub _ _ _
      _ = sumFin (fun k => β k * C k a) -
          sumFin (fun k => β k * sumFin (fun i => X i k * P i a)) := sumFin_sub _ _
      _ = sumFin (fun k => β k * C k a) -
          sumFin (fun i => sumFin (fun k => X i k * β k) * P i a) := by
          congr 1
          calc sumFin (fun k => β k * sumFin (fun i => X i k * P i a))
            _ = sumFin (fun k => sumFin (fun i => β k * (X i k * P i a))) := by
                congr 1; funext k; rw [← sumFin_const_mul]
            _ = sumFin (fun i => sumFin (fun k => β k * (X i k * P i a))) := sumFin_comm _
            _ = sumFin (fun i => sumFin (fun k => X i k * β k) * P i a) := by
                congr 1; funext i; rw [← sumFin_mul_const]
                congr 1; funext k; rat_ring
  have hquad : dotVec β (mulVec S β) = dotVec (linComb R β) (linComb R β) := by
    rw [hS]
    change dotVec β (fun k => sumFin (fun l => dotVec (R k) (R l) * β l)) =
      dotVec (linComb R β) (linComb R β)
    rw [dotVec_linComb_left]
    congr 1; funext k
    rw [dotVec_linComb_right]
    congr 1
    congr 1; funext l; exact Q.mul_comm _ _
  constructor
  · intro hSβ
    have h0 : dotVec (linComb R β) (linComb R β) = 0 := by
      rw [← hquad, hSβ]
      dsimp [dotVec, vzero]
      apply sumOver_eq_zero_of_all_zero; intro k _; exact Q.mul_zero _
    have hR0 : linComb R β = vzero := (dotVec_self_eq_zero_iff _).mp h0
    refine ⟨fun i => sumFin (fun k => X i k * β k), ?_⟩
    funext a
    have ha := congrFun hR0 a
    rw [hR_comb] at ha
    dsimp [vsub, vzero] at ha
    exact Q.eq_of_sub_eq_zero ha
  · rintro ⟨α, hα⟩
    have hR_perp_C : dotVec (linComb R β) (linComb C β) = 0 := by
      rw [hα, dotVec_linComb_right]
      apply sumOver_eq_zero_of_all_zero
      intro i _
      rw [dotVec_linComb_left]
      have hsub : sumFin (fun k => β k * dotVec (R k) (P i)) = 0 := by
        apply sumOver_eq_zero_of_all_zero
        intro k _
        rw [dotVec_comm, horth i k, Q.mul_zero]
      rw [hsub, Q.mul_zero]
    have hR_perp_P : dotVec (linComb R β)
        (linComb P (fun i => sumFin (fun k => X i k * β k))) = 0 := by
      rw [dotVec_linComb_right]
      apply sumOver_eq_zero_of_all_zero
      intro i _
      rw [dotVec_linComb_left]
      have hsub : sumFin (fun k => β k * dotVec (R k) (P i)) = 0 := by
        apply sumOver_eq_zero_of_all_zero
        intro k _
        rw [dotVec_comm, horth i k, Q.mul_zero]
      rw [hsub, Q.mul_zero]
    have hR_sq : dotVec (linComb R β) (linComb R β) = 0 := by
      have h1 : dotVec (linComb R β) (linComb R β) =
          dotVec (linComb R β) (linComb C β) -
          dotVec (linComb R β) (linComb P (fun i => sumFin (fun k => X i k * β k))) := by
        conv => lhs; rhs; rw [hR_comb]
        rw [dotVec_sub_right]
      rw [h1, hR_perp_C, hR_perp_P, Q.sub_self]
    have hR0 : linComb R β = vzero := (dotVec_self_eq_zero_iff _).mp hR_sq
    funext k
    rw [hS]
    dsimp [mulVec, gramMat, vzero]
    have hrow : sumFin (fun l => dotVec (R k) (R l) * β l) =
        dotVec (R k) (linComb R β) := by
      rw [dotVec_linComb_right]
      congr 1; funext l; exact Q.mul_comm _ _
    rw [hrow, hR0]
    dsimp [dotVec, vzero]
    apply sumOver_eq_zero_of_all_zero; intro a _; exact Q.mul_zero _

/-! ### Exact `null_cone/gram_example.json` 6×6 Witness -/

def P_ex : Fin 3 → QVec 3
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => 1
  | _, _ => 0

def C_ex : Fin 3 → QVec 3
  | ⟨0, _⟩, ⟨0, _⟩ => 2
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 2
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => 2
  | _, _ => 0

def G_PP_plus_ex : Mat 3 3
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | _, _ => 0

def S_expected : Mat 3 3 := fun i j =>
  match i.1, j.1 with
  | 1, 1 => 1
  | 1, 2 => 2
  | 2, 1 => 2
  | 2, 2 => 4
  | _, _ => 0

theorem sumFin3 (f : Fin 3 → Q) : sumFin f = f 0 + f 1 + f 2 := by
  change f 0 + (f 1 + (f 2 + 0)) = f 0 + f 1 + f 2
  rat_ring

theorem gram_example_witness :
    P_ex 2 = vadd (P_ex 0) (P_ex 1) ∧
    matMul (gramMat P_ex P_ex) (matMul G_PP_plus_ex (gramMat P_ex C_ex)) =
      gramMat P_ex C_ex ∧
    schurComplement (gramMat C_ex C_ex) (gramMat C_ex P_ex)
      G_PP_plus_ex (gramMat P_ex C_ex) = S_expected ∧
    ¬ (∀ k : Fin 3, ∃ α : QVec 3, C_ex k = linComb P_ex α) ∧
    (∀ β : QVec 3, mulVec S_expected β = vzero ↔ β 1 + 2 * β 2 = 0) := by
  have h_p2 : P_ex 2 = vadd (P_ex 0) (P_ex 1) := by decide
  have h_norm : matMul (gramMat P_ex P_ex) (matMul G_PP_plus_ex (gramMat P_ex C_ex)) =
      gramMat P_ex C_ex := by decide
  have h_schur : schurComplement (gramMat C_ex C_ex) (gramMat C_ex P_ex)
      G_PP_plus_ex (gramMat P_ex C_ex) = S_expected := by decide
  have h_not_span : ¬ (∀ k : Fin 3, ∃ α : QVec 3, C_ex k = linComb P_ex α) := by
    intro hspan
    have h0 := (schur_zero_iff_connected_in_product_span P_ex C_ex G_PP_plus_ex h_norm).mpr hspan
    rw [h_schur] at h0
    have h11 := congrFun (congrFun h0 1) 1
    exact (by decide : S_expected 1 1 ≠ zeroMat 3 3 1 1) h11
  have h_ker : ∀ β : QVec 3, mulVec S_expected β = vzero ↔ β 1 + 2 * β 2 = 0 := by
    intro β
    constructor
    · intro h
      have h1 := congrFun h 1
      change (0 : Q) * β 0 + (1 * β 1 + (2 * β 2 + 0)) = 0 at h1
      have heq : (0 : Q) * β 0 + (1 * β 1 + (2 * β 2 + 0)) = β 1 + 2 * β 2 := by rat_ring
      rwa [heq] at h1
    · intro h
      funext ⟨i, hi⟩
      match i with
      | 0 =>
        change (0 : Q) * β 0 + (0 * β 1 + (0 * β 2 + 0)) = 0
        rat_ring
      | 1 =>
        change (0 : Q) * β 0 + (1 * β 1 + (2 * β 2 + 0)) = 0
        have heq : (0 : Q) * β 0 + (1 * β 1 + (2 * β 2 + 0)) = β 1 + 2 * β 2 := by rat_ring
        rw [heq, h]
      | 2 =>
        change (0 : Q) * β 0 + (2 * β 1 + (4 * β 2 + 0)) = 0
        have h4 : (4 : Q) = 2 * 2 := by decide
        have heq : (0 : Q) * β 0 + (2 * β 1 + (4 * β 2 + 0)) = 2 * (β 1 + 2 * β 2) := by
          rw [h4]; rat_ring
        rw [heq, h, Q.mul_zero]
  exact ⟨h_p2, h_norm, h_schur, h_not_span, h_ker⟩

end GR002.GramSchurCompleteness
