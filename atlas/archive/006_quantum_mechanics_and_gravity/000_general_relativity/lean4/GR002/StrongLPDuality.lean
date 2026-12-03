import GR002.ExactRat
import GR002.RestrictionContractivity
import GR002.NonlinearL1Bound

/-!
# Strong Linear Programming and Weighted `ℓ¹` Duality in Core Lean 4

Formalizes finite-dimensional LP strong duality and weighted `ℓ¹` cochain repair
strong duality over exact rationals `Q` (`GR002.ExactRat`) without `Mathlib` or `Std`:
1. Single-variable Fourier–Motzkin reconstruction (`fm_feasibility_of_eliminated`)
   using explicit `List Q` min/max bounds (`exists_between_lists`).
2. Farkas' alternative (`farkas_core`, `farkas`) via induction on variable
   dimension `n` eliminating coordinate `0`.
3. General LP weak and strong duality (`lp_weak_duality`, `lp_strong_duality`,
   `lp_strong_duality_exists`) via block-matrix embeddings.
4. Weighted and unit-weight `ℓ¹` cochain strong duality
   (`weighted_l1_strong_duality_exists`, `unit_l1_strong_duality_exists`),
   producing `IsRepairMin` compatibility with `GR002.QuotientL1Duality`.
5. Concrete rational witness checks (`D = [[1], [2]]` and oriented 3-cycle).

AuthorityEffect: None.
-/

namespace GR002.StrongLPDuality

open GR002.ExactRat
open GR002.RestrictionContractivity
open GR002.NonlinearL1Bound

/-! ## Section 1: Additional `Q` Order and Arithmetic Helpers -/

private theorem q_lt_trichotomy (a b : Q) : a < b ∨ a = b ∨ b < a := by
  by_cases hab : a ≤ b
  · by_cases heq : a = b
    · exact Or.inr (Or.inl heq)
    · exact Or.inl (Q.lt_of_le_of_ne hab heq)
  · exact Or.inr (Or.inr (Q.lt_of_not_le hab))

private theorem q_lt_or_eq_of_le {a b : Q} (h : a ≤ b) : a < b ∨ a = b := by
  by_cases heq : a = b
  · exact Or.inr heq
  · exact Or.inl (Q.lt_of_le_of_ne h heq)

private theorem q_ne_of_lt {a b : Q} (h : a < b) : a ≠ b :=
  (Q.ne_of_gt h).symm

private theorem q_neg_pos_of_neg {a : Q} (h : a < 0) : 0 < -a := by
  rw [Q.lt_iff_sub_pos] at h
  have heq : 0 - a = -a := by rat_ring
  rwa [heq] at h

private theorem q_neg_nonpos_of_nonneg {a : Q} (h : 0 ≤ a) : -a ≤ 0 := by
  have h1 := (Q.neg_le_neg_iff a 0).mpr h
  rwa [Q.neg_zero] at h1

private theorem q_mul_neg_of_neg_of_pos {a b : Q} (ha : a < 0) (hb : 0 < b) : a * b < 0 := by
  have hpos : 0 < (-a) * b := Q.mul_pos (q_neg_pos_of_neg ha) hb
  rw [Q.lt_iff_sub_pos]
  have heq : 0 - a * b = (-a) * b := by rat_ring
  rwa [heq]

private theorem q_mul_le_mul_of_nonpos_right {a b c : Q} (h : a ≤ b) (hc : c ≤ 0) :
    b * c ≤ a * c := by
  have hnc : 0 ≤ -c := Q.neg_nonneg_of_nonpos hc
  have hmul : a * (-c) ≤ b * (-c) := Q.mul_le_mul_of_nonneg_right h hnc
  have heq1 : a * (-c) = -(a * c) := by rat_ring
  have heq2 : b * (-c) = -(b * c) := by rat_ring
  rw [heq1, heq2] at hmul
  exact (Q.neg_le_neg_iff (a * c) (b * c)).mp hmul

private theorem q_mul_lt_mul_of_pos_left {a b c : Q} (h : a < b) (hc : 0 < c) :
    c * a < c * b := by
  rw [Q.lt_iff_sub_pos] at h ⊢
  rw [← Q.mul_sub]
  exact Q.mul_pos hc h

private theorem q_sub_neg_of_lt {a b : Q} (h : a < b) : a - b < 0 := by
  rw [Q.lt_iff_sub_pos] at h ⊢
  have heq : 0 - (a - b) = b - a := by rat_ring
  rwa [heq]

private theorem q_le_of_neg_le_zero {a : Q} (h : -a ≤ 0) : 0 ≤ a := by
  have h1 := Q.neg_nonneg_of_nonpos h
  rwa [Q.neg_neg] at h1

private theorem q_add_le_add_cancel_neg {a b : Q} (h : -a + b ≤ 0) : b ≤ a := by
  have h1 := Q.add_le_add_left h a
  have hl : a + (-a + b) = b := by rat_ring
  have hr : a + 0 = a := by rat_ring
  rwa [hl, hr] at h1

private theorem q_neg_add_nonneg_le {a b : Q} (h : -(a) + b ≤ 0) : b ≤ a :=
  q_add_le_add_cancel_neg h

private def qmax0 (a : Q) : Q :=
  if 0 ≤ a then a else 0

private theorem qmax0_nonneg (a : Q) : 0 ≤ qmax0 a := by
  dsimp [qmax0]
  split
  · next h => exact h
  · exact Q.le_refl 0

private theorem qmax0_sub_qmax0_neg (a : Q) : qmax0 a - qmax0 (-a) = a := by
  dsimp [qmax0]
  by_cases ha : 0 ≤ a
  · by_cases h0 : a = 0
    · subst h0
      rw [Q.neg_zero, if_pos ha]
      rat_ring
    · have hna_lt : ¬ (0 ≤ -a) := by
        intro h
        exact h0 (Q.le_antisymm (Q.nonpos_of_neg_nonneg h) ha)
      rw [if_pos ha, if_neg hna_lt]
      rat_ring
  · have hlt : a < 0 := Q.lt_of_not_le ha
    have hna : 0 ≤ -a := Q.neg_nonneg_of_nonpos (Q.le_of_lt hlt)
    rw [if_neg ha, if_pos hna]
    rat_ring

private theorem qabs_sub_le_add_of_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    qabs (a - b) ≤ a + b := by
  rw [qabs_le_iff_neg_le_and_le]
  constructor
  · rw [Q.le_iff_sub_nonneg]
    have heq : (a - b) - (-(a + b)) = 2 * a := by rat_ring
    rw [heq]
    exact Q.mul_nonneg (by decide : (0 : Q) ≤ 2) ha
  · rw [Q.le_iff_sub_nonneg]
    have heq : (a + b) - (a - b) = 2 * b := by rat_ring
    rw [heq]
    exact Q.mul_nonneg (by decide : (0 : Q) ≤ 2) hb

/-! ## Section 2: `Fin`, `List`, and Block-Vector Infrastructure -/

private theorem sumFin_zero {f : Fin 0 → Q} : sumFin f = 0 :=
  sumOver_eq_zero_of_all_zero (List.finRange 0) f (fun i => Fin.elim0 i)

private theorem sumFin_zero_fn {n : Nat} : sumFin (fun _ : Fin n => (0 : Q)) = 0 :=
  sumOver_zero (List.finRange n)

private theorem sumFin_congr {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g :=
  sumOver_congr (List.finRange n) f g (fun i _ => h i)

private theorem sumOver_map {α β : Type} (xs : List α) (f : α → β) (g : β → Q) :
    sumOver (xs.map f) g = sumOver xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumOver_cons, ih]

private theorem sumFin_eq_zero_of_all_zero {n : Nat} (f : Fin n → Q) (hf : ∀ i, f i = 0) :
    sumFin f = 0 :=
  sumOver_eq_zero_of_all_zero (List.finRange n) f (fun i _ => hf i)

private theorem sumFin_succ {n : Nat} (f : Fin (n + 1) → Q) :
    sumFin f = f 0 + sumFin (fun j : Fin n => f j.succ) := by
  dsimp [sumFin]
  rw [List.finRange_succ, sumOver_cons, sumOver_map]

private theorem sumFin_last {n : Nat} (f : Fin (n + 1) → Q) :
    sumFin f = sumFin (fun i : Fin n => f (Fin.castSucc i)) + f (Fin.last n) := by
  induction n with
  | zero =>
    rw [sumFin_succ, sumFin_zero, sumFin_zero]
    have hfl : Fin.last 0 = (0 : Fin 1) := rfl
    rw [hfl]
    rat_ring
  | succ n ih =>
    rw [sumFin_succ f]
    have htail := ih (fun j : Fin (n + 1) => f j.succ)
    rw [htail]
    have hhead : sumFin (fun i : Fin (n + 1) => f (Fin.castSucc i)) =
        f (Fin.castSucc (0 : Fin (n + 1))) +
          sumFin (fun j : Fin n => f (Fin.castSucc j.succ)) :=
      sumFin_succ (fun i : Fin (n + 1) => f (Fin.castSucc i))
    have h0 : (Fin.castSucc (0 : Fin (n + 1)) : Fin (n + 2)) = 0 := rfl
    have hcs : (fun j : Fin n => f (Fin.castSucc j).succ) =
        (fun j : Fin n => f (Fin.castSucc j.succ)) := rfl
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [hhead, h0, hcs, hlast]
    rat_ring

private theorem sumFin_one (f : QVec 1) : sumFin f = f 0 := by
  rw [sumFin_succ, sumFin_zero, Q.add_zero]

private theorem sumOver_ite_eq_local {E : Type} [DecidableEq E]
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
          have hne : y ≠ x := fun h => hx_notin y hy h.symm
          simp [hne]
        simp [hrest, Q.add_zero]
      · have hmem_xs : i ∈ xs := by
          cases hmem with
          | head => exact absurd rfl hxi
          | tail _ h => exact h
        simp [hxi, Q.zero_add, ih hnd_xs hmem_xs]

private theorem sumFin_ite_mul {n : Nat} (i : Fin n) (v : Q) (g : Fin n → Q) :
    sumFin (fun t => (if t = i then v else 0) * g t) = v * g i := by
  have hsplit : ∀ t, (if t = i then v else 0) * g t =
      (if t = i then v * g i else 0) := by
    intro t
    by_cases hti : t = i
    · subst hti; simp
    · simp [hti, Q.zero_mul]
  rw [sumFin_congr hsplit]
  exact sumOver_ite_eq_local (List.finRange n) (List.nodup_finRange n) i
    (List.mem_finRange i) (v * g i)

private theorem sumFin_mul_ite {n : Nat} (i : Fin n) (g : Fin n → Q) (v : Q) :
    sumFin (fun t => g t * (if t = i then v else 0)) = g i * v := by
  have hsplit : ∀ t, g t * (if t = i then v else 0) =
      (if t = i then g i * v else 0) := by
    intro t
    by_cases hti : t = i
    · subst hti; simp
    · simp [hti, Q.mul_zero]
  rw [sumFin_congr hsplit]
  exact sumOver_ite_eq_local (List.finRange n) (List.nodup_finRange n) i
    (List.mem_finRange i) (g i * v)

private theorem sumFin_mul_ite_sym {n : Nat} (i : Fin n) (g : Fin n → Q) (v : Q) :
    sumFin (fun t => g t * (if i = t then v else 0)) = g i * v := by
  have hsplit : ∀ t, g t * (if i = t then v else 0) =
      (if t = i then g i * v else 0) := by
    intro t
    by_cases hti : t = i
    · subst hti; simp
    · have hit : i ≠ t := fun h => hti h.symm
      simp [hti, hit, Q.mul_zero]
  rw [sumFin_congr hsplit]
  exact sumOver_ite_eq_local (List.finRange n) (List.nodup_finRange n) i
    (List.mem_finRange i) (g i * v)

private theorem decideAllNonneg : ∀ {m : Nat} (b : Fin m → Q),
    (∀ i : Fin m, 0 ≤ b i) ∨ (∃ z : Fin m, b z < 0)
  | 0, _ => Or.inl (fun i => Fin.elim0 i)
  | _ + 1, b =>
    if h0 : 0 ≤ b 0 then
      match decideAllNonneg (fun i => b i.succ) with
      | Or.inl hs => Or.inl (fun i => Fin.cases h0 hs i)
      | Or.inr ⟨z, hz⟩ => Or.inr ⟨z.succ, hz⟩
    else
      Or.inr ⟨0, Q.lt_of_not_le h0⟩

private def pairFin {m : Nat} (p q : Fin m) : Fin (m * m) :=
  ⟨p.1 * m + q.1, by
    have hp : p.1 + 1 ≤ m := p.isLt
    have h1 : p.1 * m + q.1 < p.1 * m + m := Nat.add_lt_add_left q.isLt (p.1 * m)
    have h2 : p.1 * m + m = (p.1 + 1) * m := (Nat.succ_mul p.1 m).symm
    have h3 : (p.1 + 1) * m ≤ m * m := Nat.mul_le_mul_right m hp
    omega⟩

private def unpairFin {m : Nat} (r : Fin (m * m)) : Fin m × Fin m :=
  have hm : 0 < m := by
    by_cases h0 : m = 0
    · subst h0; exact False.elim (Nat.not_lt_zero _ r.isLt)
    · omega
  (⟨r.1 / m, Nat.div_lt_of_lt_mul r.isLt⟩, ⟨r.1 % m, Nat.mod_lt r.1 hm⟩)

private theorem unpairFin_pairFin {m : Nat} (p q : Fin m) :
    unpairFin (pairFin p q) = (p, q) := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le p.1) p.isLt
  have hdiv : (p.1 * m + q.1) / m = p.1 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm,
      Nat.div_eq_of_lt q.isLt, Nat.zero_add]
  have hmod : (p.1 * m + q.1) % m = q.1 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.isLt]
  apply Prod.ext
  · exact Fin.ext hdiv
  · exact Fin.ext hmod

private def catVec {a b : Nat} (u : QVec a) (v : QVec b) : QVec (a + b) :=
  fun k => if h : k.1 < a then u ⟨k.1, h⟩ else v ⟨k.1 - a, by omega⟩

private def catMat {a b n : Nat} (A : Mat a n) (B : Mat b n) : Mat (a + b) n :=
  fun k => if h : k.1 < a then A ⟨k.1, h⟩ else B ⟨k.1 - a, by omega⟩

private def leftPart {a b : Nat} (z : QVec (a + b)) : QVec a :=
  fun i => z ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩

private def rightPart {a b : Nat} (z : QVec (a + b)) : QVec b :=
  fun j => z ⟨a + j.1, Nat.add_lt_add_left j.isLt a⟩

private theorem catVec_leftIdx {a b : Nat} (u : QVec a) (v : QVec b) (i : Fin a) :
    catVec u v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩ = u i := by
  dsimp [catVec]
  rw [dif_pos i.isLt]

private theorem catVec_rightIdx {a b : Nat} (u : QVec a) (v : QVec b) (j : Fin b) :
    catVec u v ⟨a + j.1, Nat.add_lt_add_left j.isLt a⟩ = v j := by
  dsimp [catVec]
  have hnot : ¬ (a + j.1 < a) := by omega
  rw [dif_neg hnot]
  congr 1
  exact Fin.ext (by simp)

private theorem catMat_leftIdx {a b n : Nat} (A : Mat a n) (B : Mat b n) (i : Fin a) :
    catMat A B ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩ = A i := by
  dsimp [catMat]
  rw [dif_pos i.isLt]

private theorem catMat_rightIdx {a b n : Nat} (A : Mat a n) (B : Mat b n) (j : Fin b) :
    catMat A B ⟨a + j.1, Nat.add_lt_add_left j.isLt a⟩ = B j := by
  dsimp [catMat]
  have hnot : ¬ (a + j.1 < a) := by omega
  rw [dif_neg hnot]
  congr 1
  exact Fin.ext (by simp)

private theorem leftPart_catVec {a b : Nat} (u : QVec a) (v : QVec b) :
    leftPart (catVec u v) = u := by
  funext i
  exact catVec_leftIdx u v i

private theorem rightPart_catVec {a b : Nat} (u : QVec a) (v : QVec b) :
    rightPart (catVec u v) = v := by
  funext j
  exact catVec_rightIdx u v j

private theorem catVec_leftPart_rightPart {a b : Nat} (z : QVec (a + b)) :
    catVec (leftPart z) (rightPart z) = z := by
  funext k
  cases k with
  | mk val isLt =>
    dsimp [catVec, leftPart, rightPart]
    split
    · rfl
    · next h =>
      congr 1
      exact Fin.ext (by simp; omega)

private theorem sumFin_catVec {a b : Nat} (u : QVec a) (v : QVec b) :
    sumFin (catVec u v) = sumFin u + sumFin v := by
  induction b with
  | zero =>
    have hleft : catVec u v = u := by
      funext k
      have hk : k.1 < a := k.isLt
      dsimp [catVec]
      rw [dif_pos hk]
    rw [hleft, sumFin_zero, Q.add_zero]
  | succ b ih =>
    have hlast : sumFin (@catVec a (b + 1) u v) =
        sumFin (fun k : Fin (a + b) => (@catVec a (b + 1) u v) (Fin.castSucc k)) +
          (@catVec a (b + 1) u v) (Fin.last (a + b)) :=
      @sumFin_last (a + b) (@catVec a (b + 1) u v)
    have hfront : (fun k : Fin (a + b) => (@catVec a (b + 1) u v) (Fin.castSucc k)) =
        catVec u (fun j : Fin b => v (Fin.castSucc j)) := rfl
    have hback : catVec u v (Fin.last (a + b)) = v (Fin.last b) := by
      dsimp [catVec, Fin.last]
      have hnot : ¬ (a + b < a) := by omega
      rw [dif_neg hnot]
      congr 1
      exact Fin.ext (by simp)
    rw [hlast, hfront, hback, ih (fun j : Fin b => v (Fin.castSucc j)), sumFin_last v]
    rat_ring

private theorem sumFin_split {a b : Nat} (f : QVec (a + b)) :
    sumFin f = sumFin (leftPart f) + sumFin (rightPart f) := by
  have h := sumFin_catVec (leftPart f) (rightPart f)
  rwa [catVec_leftPart_rightPart] at h

private theorem dotVec_catVec {a b : Nat} (u1 u2 : QVec a) (v1 v2 : QVec b) :
    dotVec (catVec u1 v1) (catVec u2 v2) = dotVec u1 u2 + dotVec v1 v2 := by
  dsimp [dotVec]
  have hprod : ∀ k : Fin (a + b), catVec u1 v1 k * catVec u2 v2 k =
      catVec (fun i => u1 i * u2 i) (fun j => v1 j * v2 j) k := by
    intro k
    dsimp [catVec]
    split <;> rfl
  rw [sumFin_congr hprod, sumFin_catVec]

private theorem dotVec_split {a b : Nat} (f g : QVec (a + b)) :
    dotVec f g = dotVec (leftPart f) (leftPart g) + dotVec (rightPart f) (rightPart g) := by
  have h := dotVec_catVec (leftPart f) (leftPart g) (rightPart f) (rightPart g)
  rwa [catVec_leftPart_rightPart, catVec_leftPart_rightPart] at h

private theorem dotVec_vzero_left_local {n : Nat} (v : QVec n) : dotVec vzero v = 0 := by
  dsimp [dotVec, vzero]
  apply sumOver_eq_zero_of_all_zero
  intro i _
  exact Q.zero_mul (v i)

private theorem dotVec_vzero_right_local {n : Nat} (v : QVec n) : dotVec v vzero = 0 := by
  rw [dotVec_comm]
  exact dotVec_vzero_left_local v

private theorem catVec_nonneg {a b : Nat} {u : QVec a} {v : QVec b}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) : ∀ k, 0 ≤ catVec u v k := by
  intro k
  dsimp [catVec]
  split
  · exact hu _
  · exact hv _

/-! ## Section 3: Fourier–Motzkin Elimination and Farkas' Lemma -/

private def listMax (x : Q) : List Q → Q
  | [] => x
  | y :: ys =>
    let m := listMax x ys
    if m ≤ y then y else m

private theorem mem_le_listMax (x : Q) (xs : List Q) :
    x ≤ listMax x xs ∧ ∀ y ∈ xs, y ≤ listMax x xs := by
  induction xs with
  | nil =>
    exact ⟨Q.le_refl x, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons z zs ih =>
    dsimp [listMax]
    split
    · next hmz =>
      refine ⟨Q.le_trans ih.1 hmz, ?_⟩
      intro y hy
      cases hy with
      | head => exact Q.le_refl z
      | tail _ hy' => exact Q.le_trans (ih.2 y hy') hmz
    · next hmz =>
      have hzm : z ≤ listMax x zs := Q.le_of_lt (Q.lt_of_not_le hmz)
      refine ⟨ih.1, ?_⟩
      intro y hy
      cases hy with
      | head => exact hzm
      | tail _ hy' => exact ih.2 y hy'

private theorem listMax_le_of_all_le (x : Q) (xs : List Q) (b : Q)
    (hx : x ≤ b) (hxs : ∀ y ∈ xs, y ≤ b) : listMax x xs ≤ b := by
  induction xs with
  | nil => exact hx
  | cons z zs ih =>
    dsimp [listMax]
    split
    · exact hxs z List.mem_cons_self
    · exact ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

private def listMin (x : Q) : List Q → Q
  | [] => x
  | y :: ys =>
    let m := listMin x ys
    if y ≤ m then y else m

private theorem listMin_le_mem (x : Q) (xs : List Q) :
    listMin x xs ≤ x ∧ ∀ y ∈ xs, listMin x xs ≤ y := by
  induction xs with
  | nil =>
    exact ⟨Q.le_refl x, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons z zs ih =>
    dsimp [listMin]
    split
    · next hzm =>
      refine ⟨Q.le_trans hzm ih.1, ?_⟩
      intro y hy
      cases hy with
      | head => exact Q.le_refl z
      | tail _ hy' => exact Q.le_trans hzm (ih.2 y hy')
    · next hzm =>
      have hmz : listMin x zs ≤ z := Q.le_of_lt (Q.lt_of_not_le hzm)
      refine ⟨ih.1, ?_⟩
      intro y hy
      cases hy with
      | head => exact hmz
      | tail _ hy' => exact ih.2 y hy'

private theorem exists_between_lists (L U : List Q)
    (h : ∀ l ∈ L, ∀ u ∈ U, l ≤ u) :
    ∃ t : Q, (∀ l ∈ L, l ≤ t) ∧ (∀ u ∈ U, t ≤ u) := by
  cases L with
  | nil =>
    cases U with
    | nil =>
      exact ⟨0, fun _ hl => False.elim (List.not_mem_nil hl),
        fun _ hu => False.elim (List.not_mem_nil hu)⟩
    | cons u us =>
      refine ⟨listMin u us, fun _ hl => False.elim (List.not_mem_nil hl), ?_⟩
      intro y hy
      cases hy with
      | head => exact (listMin_le_mem u us).1
      | tail _ hy' => exact (listMin_le_mem u us).2 y hy'
  | cons l ls =>
    refine ⟨listMax l ls, ?_, ?_⟩
    · intro x hx
      cases hx with
      | head => exact (mem_le_listMax l ls).1
      | tail _ hx' => exact (mem_le_listMax l ls).2 x hx'
    · intro u hu
      exact listMax_le_of_all_le l ls u
        (h l List.mem_cons_self u hu)
        (fun x hx => h x (List.mem_cons_of_mem _ hx) u hu)

/-- Single-variable Fourier–Motzkin reconstruction: if all zero-coefficient bounds
are nonnegative and all negative/positive pairs satisfy `0 ≤ c q * d p + (-c p) * d q`,
then there exists `t : Q` with `∀ i, c i * t ≤ d i`. -/
theorem fm_feasibility_of_eliminated {m : Nat} (c d : QVec m)
    (hZ : ∀ z : Fin m, c z = 0 → 0 ≤ d z)
    (hPQ : ∀ p q : Fin m, c p < 0 → 0 < c q → 0 ≤ c q * d p + (-c p) * d q) :
    ∃ t : Q, ∀ i : Fin m, c i * t ≤ d i := by
  let P : List (Fin m) := (List.finRange m).filter (fun p => decide (c p < 0))
  let Qlist : List (Fin m) := (List.finRange m).filter (fun q => decide (0 < c q))
  let L : List Q := P.map (fun p => d p / c p)
  let U : List Q := Qlist.map (fun q => d q / c q)
  have h_le : ∀ l ∈ L, ∀ u ∈ U, l ≤ u := by
    intro l hl u hu
    rcases List.mem_map.mp hl with ⟨p, hp, rfl⟩
    rcases List.mem_map.mp hu with ⟨q, hq, rfl⟩
    have hcp : c p < 0 := of_decide_eq_true (List.mem_filter.mp hp).2
    have hcq : 0 < c q := of_decide_eq_true (List.mem_filter.mp hq).2
    have hcp_ne : c p ≠ 0 := q_ne_of_lt hcp
    have hcq_ne : c q ≠ 0 := Q.ne_of_gt hcq
    have h_comb : 0 ≤ c q * d p + (-c p) * d q := hPQ p q hcp hcq
    have h_id : ((d q / c q) - (d p / c p)) * (c q * (-c p)) = c q * d p + (-c p) * d q := by
      have h1 : ((d q / c q) - (d p / c p)) * (c q * (-c p)) =
          (d q / c q * c q) * (-c p) + (d p / c p * c p) * c q := by rat_ring
      rw [h1, Q.div_mul_cancel hcq_ne, Q.div_mul_cancel hcp_ne]
      rat_ring
    apply Q.le_of_not_lt
    intro h_lt
    have h_pos_denom : 0 < c q * (-c p) := Q.mul_pos hcq (q_neg_pos_of_neg hcp)
    have h_neg : ((d q / c q) - (d p / c p)) * (c q * (-c p)) < 0 :=
      q_mul_neg_of_neg_of_pos (q_sub_neg_of_lt h_lt) h_pos_denom
    rw [h_id] at h_neg
    exact Q.not_lt_of_le h_comb h_neg
  obtain ⟨t, htL, htU⟩ := exists_between_lists L U h_le
  refine ⟨t, ?_⟩
  intro i
  rcases q_lt_trichotomy (c i) 0 with hlt | heq | hgt
  · have hiP : i ∈ P := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hlt⟩
    have hti : d i / c i ≤ t := htL (d i / c i) (List.mem_map.mpr ⟨i, hiP, rfl⟩)
    have hci_ne : c i ≠ 0 := q_ne_of_lt hlt
    have hmul : t * c i ≤ (d i / c i) * c i :=
      q_mul_le_mul_of_nonpos_right hti (Q.le_of_lt hlt)
    rw [Q.div_mul_cancel hci_ne, Q.mul_comm] at hmul
    exact hmul
  · rw [heq, Q.zero_mul]
    exact hZ i heq
  · have hiQ : i ∈ Qlist := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hgt⟩
    have hti : t ≤ d i / c i := htU (d i / c i) (List.mem_map.mpr ⟨i, hiQ, rfl⟩)
    have hci_ne : c i ≠ 0 := Q.ne_of_gt hgt
    have hmul : t * c i ≤ (d i / c i) * c i :=
      Q.mul_le_mul_of_nonneg_right hti (Q.le_of_lt hgt)
    rw [Q.div_mul_cancel hci_ne, Q.mul_comm] at hmul
    exact hmul

/-- Farkas' alternative on `Mat m n` and `QVec m` over `Q`, established by induction
on the variable dimension `n` via Fourier–Motzkin elimination on coordinate `0`. -/
theorem farkas_core :
    ∀ (n m : Nat) (A : Mat m n) (b : QVec m),
      (∃ x : QVec n, ∀ i : Fin m, dotVec (A i) x ≤ b i) ∨
        (∃ u : QVec m,
          (∀ i : Fin m, 0 ≤ u i) ∧
          (mulVec (transpose A) u = vzero) ∧
          (dotVec u b < 0))
  | 0, m, A, b => by
    rcases decideAllNonneg b with hb | ⟨z, hbz⟩
    · refine Or.inl ⟨Fin.elim0, ?_⟩
      intro i
      have hdot : dotVec (A i) Fin.elim0 = 0 := by
        dsimp [dotVec]
        exact sumFin_zero
      rw [hdot]
      exact hb i
    · refine Or.inr ⟨fun i => if i = z then 1 else 0, ?_, ?_, ?_⟩
      · intro i
        dsimp only
        split
        · exact Q.le_of_lt (by decide : (0 : Q) < 1)
        · exact Q.le_refl 0
      · funext j
        exact Fin.elim0 j
      · dsimp [dotVec]
        rw [sumFin_ite_mul z 1 b, Q.one_mul]
        exact hbz
  | n + 1, m, A, b => by
    let m' := m * m
    let W : Mat m' m := fun r i =>
      let pq := unpairFin r
      if pq.1 = pq.2 then
        if A pq.1 0 = 0 then (if i = pq.1 then 1 else 0) else 0
      else
        if A pq.1 0 < 0 ∧ 0 < A pq.2 0 then
          (if i = pq.1 then A pq.2 0 else 0) +
            (if i = pq.2 then -A pq.1 0 else 0)
        else 0
    have hW_nonneg : ∀ r : Fin m', ∀ i : Fin m, 0 ≤ W r i := by
      intro r i
      dsimp [W]
      by_cases hpq : (unpairFin r).1 = (unpairFin r).2
      · rw [if_pos hpq]
        by_cases h0 : A (unpairFin r).1 0 = 0
        · rw [if_pos h0]
          split
          · exact Q.le_of_lt (by decide : (0 : Q) < 1)
          · exact Q.le_refl 0
        · rw [if_neg h0]
          exact Q.le_refl 0
      · rw [if_neg hpq]
        by_cases h2 : A (unpairFin r).1 0 < 0 ∧ 0 < A (unpairFin r).2 0
        · rw [if_pos h2]
          have h1 : 0 ≤ (if i = (unpairFin r).1 then A (unpairFin r).2 0 else 0) := by
            split
            · exact Q.le_of_lt h2.2
            · exact Q.le_refl 0
          have h3 : 0 ≤ (if i = (unpairFin r).2 then -A (unpairFin r).1 0 else 0) := by
            split
            · exact Q.le_of_lt (q_neg_pos_of_neg h2.1)
            · exact Q.le_refl 0
          exact Q.add_nonneg h1 h3
        · rw [if_neg h2]
          exact Q.le_refl 0
    have hW_ann : ∀ r : Fin m', sumFin (fun i => W r i * A i 0) = 0 := by
      intro r
      by_cases hpq : (unpairFin r).1 = (unpairFin r).2
      · by_cases h0 : A (unpairFin r).1 0 = 0
        · have hWr : ∀ i, W r i * A i 0 =
              (if i = (unpairFin r).1 then (1 : Q) else 0) * A i 0 := by
            intro i
            dsimp [W]
            rw [if_pos hpq, if_pos h0]
          rw [sumFin_congr hWr, sumFin_ite_mul (unpairFin r).1 1 (fun i => A i 0), h0, Q.mul_zero]
        · have hWr : ∀ i, W r i * A i 0 = 0 := by
            intro i
            dsimp [W]
            rw [if_pos hpq, if_neg h0, Q.zero_mul]
          rw [sumFin_congr hWr, sumFin_zero_fn]
      · by_cases h2 : A (unpairFin r).1 0 < 0 ∧ 0 < A (unpairFin r).2 0
        · have hWr : ∀ i, W r i * A i 0 =
              (if i = (unpairFin r).1 then A (unpairFin r).2 0 else 0) * A i 0 +
              (if i = (unpairFin r).2 then -A (unpairFin r).1 0 else 0) * A i 0 := by
            intro i
            dsimp [W]
            rw [if_neg hpq, if_pos h2, Q.add_mul]
          rw [sumFin_congr hWr, sumFin_add,
            sumFin_ite_mul (unpairFin r).1 (A (unpairFin r).2 0) (fun i => A i 0),
            sumFin_ite_mul (unpairFin r).2 (-A (unpairFin r).1 0) (fun i => A i 0)]
          rat_ring
        · have hWr : ∀ i, W r i * A i 0 = 0 := by
            intro i
            dsimp [W]
            rw [if_neg hpq, if_neg h2, Q.zero_mul]
          rw [sumFin_congr hWr, sumFin_zero_fn]
    let A' : Mat m' n := fun r j => sumFin (fun i => W r i * A i j.succ)
    let b' : QVec m' := fun r => sumFin (fun i => W r i * b i)
    rcases farkas_core n m' A' b' with ⟨x0, hx0⟩ | ⟨v, hv_nonneg, hv_ann, hv_neg⟩
    · let c : QVec m := fun i => A i 0
      let d : QVec m := fun i => b i - sumFin (fun j => A i j.succ * x0 j)
      have hZ : ∀ z : Fin m, c z = 0 → 0 ≤ d z := by
        intro z hcz
        let r : Fin m' := pairFin z z
        have hev : unpairFin r = (z, z) := unpairFin_pairFin z z
        have hWr : ∀ i : Fin m, W r i = if i = z then 1 else 0 := by
          intro i
          dsimp [W]
          rw [hev]
          have hcz' : A z 0 = 0 := hcz
          simp [hcz']
        have hA' : ∀ j : Fin n, A' r j = A z j.succ := by
          intro j
          dsimp [A']
          rw [sumFin_congr (fun i => by rw [hWr i]),
            sumFin_ite_mul z 1 (fun i => A i j.succ), Q.one_mul]
        have hb' : b' r = b z := by
          dsimp [b']
          rw [sumFin_congr (fun i => by rw [hWr i]),
            sumFin_ite_mul z 1 b, Q.one_mul]
        have hineq := hx0 r
        dsimp [dotVec] at hineq
        rw [sumFin_congr (fun j => by rw [hA' j]), hb'] at hineq
        dsimp [d]
        exact (Q.le_iff_sub_nonneg _ _).mp hineq
      have hPQ : ∀ p q : Fin m, c p < 0 → 0 < c q → 0 ≤ c q * d p + (-c p) * d q := by
        intro p q hcp hcq
        have hpq : p ≠ q := by
          intro heq
          subst heq
          exact Q.lt_irrefl (c p) (Q.lt_trans hcp hcq)
        let r : Fin m' := pairFin p q
        have hev : unpairFin r = (p, q) := unpairFin_pairFin p q
        have hWr : ∀ i : Fin m,
            W r i = (if i = p then c q else 0) + (if i = q then -c p else 0) := by
          intro i
          dsimp [W, c]
          rw [hev]
          have hcp' : A p 0 < 0 := hcp
          have hcq' : 0 < A q 0 := hcq
          rw [if_neg hpq, if_pos ⟨hcp', hcq'⟩]
        have h_eval : ∀ f : Fin m → Q,
            sumFin (fun i => W r i * f i) = c q * f p + (-c p) * f q := by
          intro f
          have hsp : ∀ i : Fin m, W r i * f i =
              (if i = p then c q else 0) * f i + (if i = q then -c p else 0) * f i := by
            intro i; rw [hWr i, Q.add_mul]
          rw [sumFin_congr hsp, sumFin_add,
            sumFin_ite_mul p (c q) f, sumFin_ite_mul q (-c p) f]
        have hA' : ∀ j : Fin n,
            A' r j = c q * A p j.succ + (-c p) * A q j.succ := fun j =>
          h_eval (fun i => A i j.succ)
        have hb' : b' r = c q * b p + (-c p) * b q := h_eval b
        have hineq := hx0 r
        dsimp [dotVec] at hineq
        have hlhs : sumFin (fun j : Fin n => A' r j * x0 j) =
            c q * sumFin (fun j : Fin n => A p j.succ * x0 j) +
              (-c p) * sumFin (fun j : Fin n => A q j.succ * x0 j) := by
          have h1 : ∀ j : Fin n, A' r j * x0 j =
              c q * (A p j.succ * x0 j) + (-c p) * (A q j.succ * x0 j) := by
            intro j; rw [hA' j]; rat_ring
          rw [sumFin_congr h1, sumFin_add, sumFin_const_mul, sumFin_const_mul]
        rw [hlhs, hb'] at hineq
        rw [Q.le_iff_sub_nonneg] at hineq
        have heq_d : c q * d p + (-c p) * d q =
            (c q * b p + (-c p) * b q) -
              (c q * sumFin (fun j : Fin n => A p j.succ * x0 j) +
                (-c p) * sumFin (fun j : Fin n => A q j.succ * x0 j)) := by
          dsimp [d]; rat_ring
        rwa [heq_d]
      obtain ⟨t, ht⟩ := fm_feasibility_of_eliminated c d hZ hPQ
      refine Or.inl ⟨Fin.cases t x0, ?_⟩
      intro i
      dsimp [dotVec]
      rw [sumFin_succ]
      have h0 : Fin.cases t x0 (0 : Fin (n + 1)) = t := rfl
      have hs : ∀ j : Fin n, A i j.succ * Fin.cases t x0 j.succ = A i j.succ * x0 j :=
        fun _ => rfl
      rw [h0, sumFin_congr hs]
      have hti : c i * t ≤ d i := ht i
      dsimp [c, d] at hti
      have hsum0 := Q.add_le_add_right hti (sumFin (fun j : Fin n => A i j.succ * x0 j))
      have hd_eq : b i - sumFin (fun j : Fin n => A i j.succ * x0 j) +
          sumFin (fun j : Fin n => A i j.succ * x0 j) = b i := by rat_ring
      rwa [hd_eq] at hsum0
    · let u : QVec m := fun i => sumFin (fun r => v r * W r i)
      refine Or.inr ⟨u, ?_, ?_, ?_⟩
      · intro i
        exact sumFin_nonneg _ (fun r => Q.mul_nonneg (hv_nonneg r) (hW_nonneg r i))
      · funext j
        dsimp [mulVec, transpose, vzero]
        refine Fin.cases ?_ ?_ j
        · calc sumFin (fun i => A i 0 * u i)
            _ = sumFin (fun i => sumFin (fun r => v r * (W r i * A i 0))) := by
                apply sumFin_congr; intro i; dsimp [u]; rw [← sumFin_const_mul]
                apply sumFin_congr; intro r; rat_ring
            _ = sumFin (fun r => sumFin (fun i => v r * (W r i * A i 0))) := sumFin_comm _
            _ = sumFin (fun r => v r * sumFin (fun i => W r i * A i 0)) := by
                apply sumFin_congr; intro r; rw [← sumFin_const_mul]
            _ = sumFin (fun _ : Fin m' => (0 : Q)) := by
                apply sumFin_congr; intro r; rw [hW_ann r, Q.mul_zero]
            _ = 0 := sumFin_zero_fn
        · intro j0
          have hj0 := congrFun hv_ann j0
          dsimp [mulVec, transpose, vzero] at hj0
          calc sumFin (fun i => A i j0.succ * u i)
            _ = sumFin (fun i => sumFin (fun r => v r * (W r i * A i j0.succ))) := by
                apply sumFin_congr; intro i; dsimp [u]; rw [← sumFin_const_mul]
                apply sumFin_congr; intro r; rat_ring
            _ = sumFin (fun r => sumFin (fun i => v r * (W r i * A i j0.succ))) := sumFin_comm _
            _ = sumFin (fun r => A' r j0 * v r) := by
                apply sumFin_congr; intro r; dsimp [A']; rw [sumFin_const_mul, Q.mul_comm]
            _ = 0 := hj0
      · dsimp [dotVec]
        calc sumFin (fun i => u i * b i)
          _ = sumFin (fun i => sumFin (fun r => v r * (W r i * b i))) := by
              apply sumFin_congr; intro i; dsimp [u]; rw [← sumFin_mul_const]
              apply sumFin_congr; intro r; rat_ring
          _ = sumFin (fun r => sumFin (fun i => v r * (W r i * b i))) := sumFin_comm _
          _ = sumFin (fun r => v r * b' r) := by
              apply sumFin_congr; intro r; dsimp [b']; rw [← sumFin_const_mul]
          _ < 0 := hv_neg
termination_by n => n

/-- Alias for `farkas_core` matching `WeightedL1Duality.farkas`. -/
theorem farkas :
    ∀ (n m : Nat) (A : Mat m n) (b : QVec m),
      (∃ x : QVec n, ∀ i : Fin m, dotVec (A i) x ≤ b i) ∨
        (∃ u : QVec m,
          (∀ i : Fin m, 0 ≤ u i) ∧
          (mulVec (transpose A) u = vzero) ∧
          (dotVec u b < 0)) :=
  farkas_core

/-! ## Section 4: Strong Linear Programming Duality -/

/-- Primal feasibility for `max_y c^T y` subject to `G y ≤ g`. -/
def PFeas {p q : Nat} (G : Mat p q) (g : QVec p) (y : QVec q) : Prop :=
  ∀ i : Fin p, dotVec (G i) y ≤ g i

/-- Dual feasibility for `min_{u ≥ 0} g^T u` subject to `G^T u = c`. -/
def DFeas {p q : Nat} (G : Mat p q) (c : QVec q) (u : QVec p) : Prop :=
  (∀ i : Fin p, 0 ≤ u i) ∧ mulVec (transpose G) u = c

/-- Weak LP duality: `PFeas G g y` and `DFeas G c u` imply `c^T y ≤ g^T u`. -/
theorem lp_weak_duality {p q : Nat} (G : Mat p q) (g : QVec p) (c : QVec q)
    (y : QVec q) (u : QVec p) (hy : PFeas G g y) (hu : DFeas G c u) :
    dotVec c y ≤ dotVec g u := by
  rcases hu with ⟨hu_nonneg, hu_eq⟩
  have hlhs : dotVec c y = dotVec u (mulVec G y) := by
    rw [← hu_eq, ← dotVec_mulVec_transpose]
  rw [hlhs, dotVec_comm g u]
  dsimp [dotVec, mulVec]
  apply sumFin_le
  intro i
  exact Q.mul_le_mul_of_nonneg_left (hy i) (hu_nonneg i)

private theorem dotVec_catVec_left_zero {a b : Nat} (u : QVec a) (z : QVec (a + b)) :
    dotVec (catVec u (vzero : QVec b)) z = dotVec u (leftPart z) := by
  rw [dotVec_split, leftPart_catVec, rightPart_catVec, dotVec_vzero_left_local, Q.add_zero]

private theorem dotVec_catVec_right_zero {a b : Nat} (v : QVec b) (z : QVec (a + b)) :
    dotVec (catVec (vzero : QVec a) v) z = dotVec v (rightPart z) := by
  rw [dotVec_split, leftPart_catVec, rightPart_catVec, dotVec_vzero_left_local, Q.zero_add]

private theorem sumFin_split5 {p q : Nat} (f : QVec (p + (p + (q + (q + 1))))) :
    sumFin f =
      sumFin (leftPart f) +
      sumFin (leftPart (rightPart f)) +
      sumFin (leftPart (rightPart (rightPart f))) +
      sumFin (leftPart (rightPart (rightPart (rightPart f)))) +
      rightPart (rightPart (rightPart (rightPart f))) 0 := by
  rw [sumFin_split f, sumFin_split (rightPart f), sumFin_split (rightPart (rightPart f)),
    sumFin_split (rightPart (rightPart (rightPart f))), sumFin_one]
  rat_ring

private theorem sumFin_split4 {a b c d : Nat} (f : QVec (a + (b + (c + d)))) :
    sumFin f =
      sumFin (leftPart f) +
      sumFin (leftPart (rightPart f)) +
      sumFin (leftPart (rightPart (rightPart f))) +
      sumFin (rightPart (rightPart (rightPart f))) := by
  rw [sumFin_split f, sumFin_split (rightPart f), sumFin_split (rightPart (rightPart f))]
  rat_ring

private theorem catMat5_last {a b c d n : Nat} (A : Mat a n) (B : Mat b n)
    (C : Mat c n) (D : Mat d n) (E : Mat 1 n) :
    catMat A (catMat B (catMat C (catMat D E))) ⟨a + (b + (c + d)), by omega⟩ = E 0 := by
  dsimp [catMat]
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  congr 1
  exact Fin.ext (by omega)

private theorem catVec5_last {a b c d : Nat} (u1 : QVec a) (u2 : QVec b)
    (u3 : QVec c) (u4 : QVec d) (u5 : QVec 1) :
    catVec u1 (catVec u2 (catVec u3 (catVec u4 u5))) ⟨a + (b + (c + d)), by omega⟩ = u5 0 := by
  dsimp [catVec]
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  congr 1
  exact Fin.ext (by omega)

/-- Strong LP duality over `Q`: if both primal and dual are feasible, there exist
`y` and `u` with `PFeas G g y`, `DFeas G c u`, and `c^T y = g^T u`. -/
theorem lp_strong_duality {p q : Nat} (G : Mat p q) (g : QVec p) (c : QVec q)
    (hP : ∃ y0 : QVec q, PFeas G g y0)
    (hD : ∃ u0 : QVec p, DFeas G c u0) :
    ∃ y : QVec q, ∃ u : QVec p,
      PFeas G g y ∧ DFeas G c u ∧ dotVec c y = dotVec g u := by
  let M_rows := p + (p + (q + (q + 1)))
  let M_cols := q + p
  let M_r1 : Mat p (q + p) := fun i => catVec (G i) vzero
  let M_r2 : Mat p (q + p) := fun i => catVec vzero (fun i' => if i' = i then (-1 : Q) else 0)
  let M_r3 : Mat q (q + p) := fun j => catVec vzero (fun i => -G i j)
  let M_r4 : Mat q (q + p) := fun j => catVec vzero (fun i => G i j)
  let M_r5 : Mat 1 (q + p) := fun _ => catVec (fun j => -c j) g
  let M : Mat M_rows M_cols :=
    catMat M_r1 (catMat M_r2 (catMat M_r3 (catMat M_r4 M_r5)))
  let rhs : QVec M_rows :=
    catVec g (catVec vzero (catVec (vneg c) (catVec c (vzero : QVec 1))))
  rcases farkas_core M_cols M_rows M rhs with ⟨z, hz⟩ | ⟨w, hw_nonneg, hw_ann, hw_neg⟩
  · let y : QVec q := leftPart z
    let u : QVec p := rightPart z
    have hy : PFeas G g y := by
      intro i
      let r : Fin M_rows := ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p _)⟩
      have hi := hz r
      have hMr : M r = M_r1 i := catMat_leftIdx M_r1 _ i
      have hrhs : rhs r = g i := catVec_leftIdx g _ i
      rw [hMr, hrhs] at hi
      dsimp [M_r1] at hi
      rwa [dotVec_catVec_left_zero] at hi
    have hu_nonneg : ∀ i : Fin p, 0 ≤ u i := by
      intro i
      let r : Fin M_rows := ⟨p + i.1, by
        have := i.isLt; omega⟩
      have hi := hz r
      have hMr : M r = M_r2 i := by
        dsimp [M, r]
        rw [catMat_rightIdx M_r1 _ ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p _)⟩,
          catMat_leftIdx M_r2 _ i]
      have hrhs : rhs r = 0 := by
        dsimp [rhs, r]
        rw [catVec_rightIdx g _ ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p _)⟩,
          catVec_leftIdx (vzero : QVec p) _ i]
        rfl
      rw [hMr, hrhs] at hi
      dsimp [M_r2] at hi
      rw [dotVec_catVec_right_zero] at hi
      dsimp [dotVec] at hi
      rw [sumFin_ite_mul i (-1) u] at hi
      have hneg : -u i ≤ 0 := by
        have heq : (-1 : Q) * u i = -u i := by rat_ring
        rwa [heq] at hi
      exact q_le_of_neg_le_zero hneg
    have hu_eq : mulVec (transpose G) u = c := by
      funext j
      let r3 : Fin M_rows := ⟨p + (p + j.1), by have := j.isLt; omega⟩
      let r4 : Fin M_rows := ⟨p + (p + (q + j.1)), by have := j.isLt; omega⟩
      have hj1 := hz r3
      have hj2 := hz r4
      have hMr3 : M r3 = M_r3 j := by
        dsimp [M, r3]
        have h1 : p + (p + j.1) = p + (p + j.1) := rfl
        rw [catMat_rightIdx M_r1 _ ⟨p + j.1, by have := j.isLt; omega⟩,
          catMat_rightIdx M_r2 _ ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right q _)⟩,
          catMat_leftIdx M_r3 _ j]
      have hrhs3 : rhs r3 = -c j := by
        dsimp [rhs, r3]
        rw [catVec_rightIdx g _ ⟨p + j.1, by have := j.isLt; omega⟩,
          catVec_rightIdx (vzero : QVec p) _ ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right q _)⟩,
          catVec_leftIdx (vneg c) _ j]
        rfl
      have hMr4 : M r4 = M_r4 j := by
        dsimp [M, r4]
        rw [catMat_rightIdx M_r1 _ ⟨p + (q + j.1), by have := j.isLt; omega⟩,
          catMat_rightIdx M_r2 _ ⟨q + j.1, by have := j.isLt; omega⟩,
          catMat_rightIdx M_r3 _ ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right q _)⟩,
          catMat_leftIdx M_r4 _ j]
      have hrhs4 : rhs r4 = c j := by
        dsimp [rhs, r4]
        rw [catVec_rightIdx g _ ⟨p + (q + j.1), by have := j.isLt; omega⟩,
          catVec_rightIdx (vzero : QVec p) _ ⟨q + j.1, by have := j.isLt; omega⟩,
          catVec_rightIdx (vneg c) _ ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right q _)⟩,
          catVec_leftIdx c _ j]
      rw [hMr3, hrhs3] at hj1
      rw [hMr4, hrhs4] at hj2
      dsimp [M_r3, M_r4] at hj1 hj2
      rw [dotVec_catVec_right_zero] at hj1 hj2
      dsimp [dotVec] at hj1 hj2
      have hneg_sum : sumFin (fun i => (-G i j) * u i) = -mulVec (transpose G) u j := by
        dsimp [mulVec, transpose]
        rw [← sumFin_neg]
        apply sumFin_congr; intro i; rat_ring
      have hpos_sum : sumFin (fun i => G i j * u i) = mulVec (transpose G) u j := rfl
      rw [hneg_sum] at hj1
      rw [hpos_sum] at hj2
      have h_ge : c j ≤ mulVec (transpose G) u j := (Q.neg_le_neg_iff (mulVec (transpose G) u j) (c j)).mp hj1
      exact Q.le_antisymm hj2 h_ge
    have hu : DFeas G c u := ⟨hu_nonneg, hu_eq⟩
    have h_obj_le : dotVec g u ≤ dotVec c y := by
      let r5 : Fin M_rows := ⟨p + (p + (q + q)), by omega⟩
      have htop := hz r5
      have hMr5 : M r5 = M_r5 0 := catMat5_last M_r1 M_r2 M_r3 M_r4 M_r5
      have hrhs5 : rhs r5 = 0 := catVec5_last g vzero (vneg c) c (vzero : QVec 1)
      rw [hMr5, hrhs5] at htop
      dsimp [M_r5] at htop
      rw [dotVec_split, leftPart_catVec, rightPart_catVec] at htop
      have hnegc : dotVec (fun j => -c j) y = -dotVec c y := by
        dsimp [dotVec]; rw [← sumFin_neg]; apply sumFin_congr; intro j; rat_ring
      rw [hnegc] at htop
      exact q_add_le_add_cancel_neg htop
    have h_weak := lp_weak_duality G g c y u hy hu
    exact ⟨y, u, hy, hu, Q.le_antisymm h_weak h_obj_le⟩
  · exfalso
    let u' : QVec p := leftPart w
    let w2 := rightPart w
    let s : QVec p := leftPart w2
    let w3 := rightPart w2
    let y_pos : QVec q := leftPart w3
    let w4 := rightPart w3
    let y_neg : QVec q := leftPart w4
    let tVec : QVec 1 := rightPart w4
    let t : Q := tVec 0
    let y' : QVec q := fun j => y_pos j - y_neg j
    have hu'_nonneg : ∀ i : Fin p, 0 ≤ u' i := fun i =>
      hw_nonneg ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p _)⟩
    have hs_nonneg : ∀ i : Fin p, 0 ≤ s i := fun i =>
      hw_nonneg ⟨p + i.1, by have := i.isLt; omega⟩
    have ht_nonneg : 0 ≤ t :=
      hw_nonneg ⟨p + (p + (q + (q + 0))), by omega⟩
    have h_col_J : ∀ j : Fin q, sumFin (fun i => u' i * G i j) = t * c j := by
      intro j
      let colIdx : Fin M_cols := ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right q p)⟩
      have hj := congrFun hw_ann colIdx
      dsimp [mulVec, transpose, vzero] at hj
      rw [sumFin_split5] at hj
      have h1 : sumFin (leftPart (fun r => M r colIdx * w r)) =
          sumFin (fun i => u' i * G i j) := by
        apply sumFin_congr; intro i
        dsimp [leftPart, M, colIdx, u']
        rw [catMat_leftIdx M_r1 _ i]
        dsimp [M_r1]
        rw [catVec_leftIdx (G i) (vzero : QVec p) j]
        exact Q.mul_comm _ _
      have h2 : sumFin (leftPart (rightPart (fun r => M r colIdx * w r))) = 0 := by
        have hz : ∀ i : Fin p, leftPart (rightPart (fun r => M r colIdx * w r)) i = 0 := by
          intro i
          dsimp [leftPart, rightPart, M, colIdx]
          rw [catMat_rightIdx M_r1 _ ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p _)⟩,
            catMat_leftIdx M_r2 _ i]
          dsimp [M_r2]
          rw [catVec_leftIdx (vzero : QVec q) _ j]
          exact Q.zero_mul _
        rw [sumFin_congr hz]; exact sumFin_zero_fn
      have h3 : sumFin (leftPart (rightPart (rightPart (fun r => M r colIdx * w r)))) = 0 := by
        have hz : ∀ j' : Fin q,
            leftPart (rightPart (rightPart (fun r => M r colIdx * w r))) j' = 0 := by
          intro j'
          dsimp [leftPart, rightPart, M, colIdx]
          rw [catMat_rightIdx M_r1 _ ⟨p + j'.1, by have := j'.isLt; omega⟩,
            catMat_rightIdx M_r2 _ ⟨j'.1, Nat.lt_of_lt_of_le j'.isLt (Nat.le_add_right q _)⟩,
            catMat_leftIdx M_r3 _ j']
          dsimp [M_r3]
          rw [catVec_leftIdx (vzero : QVec q) _ j]
          exact Q.zero_mul _
        rw [sumFin_congr hz]; exact sumFin_zero_fn
      have h4 : sumFin (leftPart (rightPart (rightPart (rightPart (fun r => M r colIdx * w r))))) = 0 := by
        have hz : ∀ j' : Fin q,
            leftPart (rightPart (rightPart (rightPart (fun r => M r colIdx * w r)))) j' = 0 := by
          intro j'
          dsimp [leftPart, rightPart, M, colIdx]
          rw [catMat_rightIdx M_r1 _ ⟨p + (q + j'.1), by have := j'.isLt; omega⟩,
            catMat_rightIdx M_r2 _ ⟨q + j'.1, by have := j'.isLt; omega⟩,
            catMat_rightIdx M_r3 _ ⟨j'.1, Nat.lt_of_lt_of_le j'.isLt (Nat.le_add_right q _)⟩,
            catMat_leftIdx M_r4 _ j']
          dsimp [M_r4]
          rw [catVec_leftIdx (vzero : QVec q) _ j]
          exact Q.zero_mul _
        rw [sumFin_congr hz]; exact sumFin_zero_fn
      have h5 : rightPart (rightPart (rightPart (rightPart (fun r => M r colIdx * w r)))) 0 =
          -(t * c j) := by
        dsimp [rightPart, M, colIdx, t, tVec, w4, w3, w2]
        have hM5 : catMat M_r1 (catMat M_r2 (catMat M_r3 (catMat M_r4 M_r5)))
            ⟨p + (p + (q + q)), by omega⟩ = M_r5 0 := catMat5_last M_r1 M_r2 M_r3 M_r4 M_r5
        change catMat M_r1 (catMat M_r2 (catMat M_r3 (catMat M_r4 M_r5)))
            ⟨p + (p + (q + q)), by omega⟩ ⟨j.1, _⟩ * w ⟨p + (p + (q + q)), by omega⟩ = _
        rw [hM5]
        dsimp [M_r5]
        rw [catVec_leftIdx (fun j => -c j) g j]
        rat_ring
      rw [h1, h2, h3, h4, h5] at hj
      have hj' : sumFin (fun i => u' i * G i j) - t * c j = 0 := by
        have heq : sumFin (fun i => u' i * G i j) + 0 + 0 + 0 + -(t * c j) =
            sumFin (fun i => u' i * G i j) - t * c j := by rat_ring
        rwa [heq] at hj
      exact Q.eq_of_sub_eq_zero hj'
    have h_col_I : ∀ i : Fin p, sumFin (fun j => G i j * y' j) ≤ t * g i := by
      intro i
      let colIdx : Fin M_cols := ⟨q + i.1, Nat.add_lt_add_left i.isLt q⟩
      have hi := congrFun hw_ann colIdx
      dsimp [mulVec, transpose, vzero] at hi
      rw [sumFin_split5] at hi
      have h1 : sumFin (leftPart (fun r => M r colIdx * w r)) = 0 := by
        have hz : ∀ i' : Fin p, leftPart (fun r => M r colIdx * w r) i' = 0 := by
          intro i'
          dsimp [leftPart, M, colIdx]
          rw [catMat_leftIdx M_r1 _ i']
          dsimp [M_r1]
          rw [catVec_rightIdx (G i') (vzero : QVec p) i]
          exact Q.zero_mul _
        rw [sumFin_congr hz]; exact sumFin_zero_fn
      have h2 : sumFin (leftPart (rightPart (fun r => M r colIdx * w r))) = -s i := by
        have hite : ∀ i' : Fin p, leftPart (rightPart (fun r => M r colIdx * w r)) i' =
            s i' * (if i = i' then (-1 : Q) else 0) := by
          intro i'
          dsimp [leftPart, rightPart, M, colIdx, s, w2]
          rw [catMat_rightIdx M_r1 _ ⟨i'.1, Nat.lt_of_lt_of_le i'.isLt (Nat.le_add_right p _)⟩,
            catMat_leftIdx M_r2 _ i']
          dsimp [M_r2]
          rw [catVec_rightIdx (vzero : QVec q) _ i]
          exact Q.mul_comm _ _
        rw [sumFin_congr hite, sumFin_mul_ite_sym i s (-1)]
        rat_ring
      have h3 : sumFin (leftPart (rightPart (rightPart (fun r => M r colIdx * w r)))) =
          -sumFin (fun j => G i j * y_pos j) := by
        rw [← sumFin_neg]
        apply sumFin_congr; intro j
        dsimp [leftPart, rightPart, M, colIdx, y_pos, w3, w2]
        rw [catMat_rightIdx M_r1 _ ⟨p + j.1, by have := j.isLt; omega⟩,
          catMat_rightIdx M_r2 _ ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right q _)⟩,
          catMat_leftIdx M_r3 _ j]
        dsimp [M_r3]
        rw [catVec_rightIdx (vzero : QVec q) _ i]
        rat_ring
      have h4 : sumFin (leftPart (rightPart (rightPart (rightPart (fun r => M r colIdx * w r))))) =
          sumFin (fun j => G i j * y_neg j) := by
        apply sumFin_congr; intro j
        dsimp [leftPart, rightPart, M, colIdx, y_neg, w4, w3, w2]
        rw [catMat_rightIdx M_r1 _ ⟨p + (q + j.1), by have := j.isLt; omega⟩,
          catMat_rightIdx M_r2 _ ⟨q + j.1, by have := j.isLt; omega⟩,
          catMat_rightIdx M_r3 _ ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right q _)⟩,
          catMat_leftIdx M_r4 _ j]
        dsimp [M_r4]
        rw [catVec_rightIdx (vzero : QVec q) _ i]
      have h5 : rightPart (rightPart (rightPart (rightPart (fun r => M r colIdx * w r)))) 0 =
          t * g i := by
        dsimp [rightPart, M, colIdx, t, tVec, w4, w3, w2]
        have hM5 : catMat M_r1 (catMat M_r2 (catMat M_r3 (catMat M_r4 M_r5)))
            ⟨p + (p + (q + q)), by omega⟩ = M_r5 0 := catMat5_last M_r1 M_r2 M_r3 M_r4 M_r5
        change catMat M_r1 (catMat M_r2 (catMat M_r3 (catMat M_r4 M_r5)))
            ⟨p + (p + (q + q)), by omega⟩ ⟨q + i.1, _⟩ * w ⟨p + (p + (q + q)), by omega⟩ = _
        rw [hM5]
        dsimp [M_r5]
        rw [catVec_rightIdx (fun j => -c j) g i]
        exact Q.mul_comm _ _
      rw [h1, h2, h3, h4, h5] at hi
      have hy_diff : -sumFin (fun j => G i j * y_pos j) + sumFin (fun j => G i j * y_neg j) =
          -sumFin (fun j => G i j * y' j) := by
        rw [← sumFin_neg, ← sumFin_add, ← sumFin_neg]
        apply sumFin_congr; intro j; dsimp [y']; rat_ring
      have hi' : -s i + (-sumFin (fun j => G i j * y' j)) + t * g i = 0 := by
        have heq : 0 + -s i + -sumFin (fun j => G i j * y_pos j) +
            sumFin (fun j => G i j * y_neg j) + t * g i =
            -s i + (-sumFin (fun j => G i j * y_pos j) + sumFin (fun j => G i j * y_neg j)) +
              t * g i := by rat_ring
        rw [heq, hy_diff] at hi
        exact hi
      have hsum_le : sumFin (fun j => G i j * y' j) = t * g i - s i := by
        apply Q.eq_of_sub_eq_zero
        have heq : sumFin (fun j => G i j * y' j) - (t * g i - s i) =
            -(-s i + (-sumFin (fun j => G i j * y' j)) + t * g i) := by rat_ring
        rw [heq, hi', Q.neg_zero]
      rw [hsum_le, Q.le_iff_sub_nonneg]
      have heq : t * g i - (t * g i - s i) = s i := by rat_ring
      rw [heq]
      exact hs_nonneg i
    have h_rhs_neg : dotVec g u' < dotVec c y' := by
      have hraw := hw_neg
      dsimp [dotVec] at hraw ⊢
      rw [sumFin_split5] at hraw
      have h1 : sumFin (leftPart (fun r => w r * rhs r)) = sumFin (fun i => g i * u' i) := by
        apply sumFin_congr; intro i
        dsimp [leftPart, rhs, u']
        rw [catVec_leftIdx g _ i]
        exact Q.mul_comm _ _
      have h2 : sumFin (leftPart (rightPart (fun r => w r * rhs r))) = 0 := by
        have hz : ∀ i : Fin p, leftPart (rightPart (fun r => w r * rhs r)) i = 0 := by
          intro i
          dsimp [leftPart, rightPart, rhs]
          rw [catVec_rightIdx g _ ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p _)⟩,
            catVec_leftIdx (vzero : QVec p) _ i]
          exact Q.mul_zero _
        rw [sumFin_congr hz]; exact sumFin_zero_fn
      have h3 : sumFin (leftPart (rightPart (rightPart (fun r => w r * rhs r)))) =
          -sumFin (fun j => c j * y_pos j) := by
        rw [← sumFin_neg]
        apply sumFin_congr; intro j
        dsimp [leftPart, rightPart, rhs, y_pos, w3, w2]
        rw [catVec_rightIdx g _ ⟨p + j.1, by have := j.isLt; omega⟩,
          catVec_rightIdx (vzero : QVec p) _ ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right q _)⟩,
          catVec_leftIdx (vneg c) _ j]
        dsimp [vneg]; rat_ring
      have h4 : sumFin (leftPart (rightPart (rightPart (rightPart (fun r => w r * rhs r))))) =
          sumFin (fun j => c j * y_neg j) := by
        apply sumFin_congr; intro j
        dsimp [leftPart, rightPart, rhs, y_neg, w4, w3, w2]
        rw [catVec_rightIdx g _ ⟨p + (q + j.1), by have := j.isLt; omega⟩,
          catVec_rightIdx (vzero : QVec p) _ ⟨q + j.1, by have := j.isLt; omega⟩,
          catVec_rightIdx (vneg c) _ ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right q _)⟩,
          catVec_leftIdx c _ j]
        exact Q.mul_comm _ _
      have h5 : rightPart (rightPart (rightPart (rightPart (fun r => w r * rhs r)))) 0 = 0 := by
        dsimp [rightPart, rhs]
        have hr5 : catVec g (catVec (vzero : QVec p) (catVec (vneg c) (catVec c (vzero : QVec 1))))
            ⟨p + (p + (q + q)), by omega⟩ = (0 : Q) :=
          catVec5_last g (vzero : QVec p) (vneg c) c (vzero : QVec 1)
        change w ⟨p + (p + (q + q)), by omega⟩ *
            catVec g (catVec (vzero : QVec p) (catVec (vneg c) (catVec c (vzero : QVec 1))))
              ⟨p + (p + (q + q)), by omega⟩ = 0
        rw [hr5, Q.mul_zero]
      rw [h1, h2, h3, h4, h5] at hraw
      have hcy' : -sumFin (fun j => c j * y_pos j) + sumFin (fun j => c j * y_neg j) =
          -sumFin (fun j => c j * y' j) := by
        rw [← sumFin_neg, ← sumFin_add, ← sumFin_neg]
        apply sumFin_congr; intro j; dsimp [y']; rat_ring
      have hlt0 : sumFin (fun i => g i * u' i) - sumFin (fun j => c j * y' j) < 0 := by
        have heq : sumFin (fun i => g i * u' i) + 0 + -sumFin (fun j => c j * y_pos j) +
            sumFin (fun j => c j * y_neg j) + 0 =
            sumFin (fun i => g i * u' i) +
              (-sumFin (fun j => c j * y_pos j) + sumFin (fun j => c j * y_neg j)) := by
          rat_ring
        rw [heq, hcy', ← Q.sub_eq_add_neg] at hraw
        exact hraw
      rw [Q.lt_iff_sub_pos] at hlt0 ⊢
      have heq : sumFin (fun j => c j * y' j) - sumFin (fun i => g i * u' i) =
          0 - (sumFin (fun i => g i * u' i) - sumFin (fun j => c j * y' j)) := by rat_ring
      rwa [heq]
    rcases q_lt_or_eq_of_le ht_nonneg with ht_pos | ht_zero
    · have h_bilin : t * dotVec c y' ≤ t * dotVec g u' := by
        dsimp [dotVec]
        calc t * sumFin (fun j => c j * y' j)
          _ = sumFin (fun j => (t * c j) * y' j) := by
              rw [← sumFin_const_mul]; apply sumFin_congr; intro j; rat_ring
          _ = sumFin (fun j => sumFin (fun i => u' i * G i j) * y' j) := by
              apply sumFin_congr; intro j; rw [h_col_J j]
          _ = sumFin (fun j => sumFin (fun i => u' i * (G i j * y' j))) := by
              apply sumFin_congr; intro j; rw [← sumFin_mul_const]
              apply sumFin_congr; intro i; rat_ring
          _ = sumFin (fun i => sumFin (fun j => u' i * (G i j * y' j))) := sumFin_comm _
          _ = sumFin (fun i => u' i * sumFin (fun j => G i j * y' j)) := by
              apply sumFin_congr; intro i; rw [← sumFin_const_mul]
          _ ≤ sumFin (fun i => u' i * (t * g i)) := by
              apply sumFin_le; intro i
              exact Q.mul_le_mul_of_nonneg_left (h_col_I i) (hu'_nonneg i)
          _ = t * sumFin (fun i => g i * u' i) := by
              rw [← sumFin_const_mul]; apply sumFin_congr; intro i; rat_ring
      have h_strict := q_mul_lt_mul_of_pos_left h_rhs_neg ht_pos
      exact Q.not_lt_of_le h_bilin h_strict
    · rcases hP with ⟨y0, hy0⟩
      rcases hD with ⟨u0, hu0_nonneg, hu0_eq⟩
      have hu'_sum : 0 ≤ dotVec g u' := by
        dsimp [dotVec]
        calc (0 : Q)
          _ = sumFin (fun j => (0 * c j) * y0 j) := by
              symm; apply sumFin_eq_zero_of_all_zero; intro j
              have : (0 : Q) * c j * y0 j = 0 := by rat_ring
              exact this
          _ = sumFin (fun j => sumFin (fun i => u' i * G i j) * y0 j) := by
              apply sumFin_congr; intro j; rw [h_col_J j, ← ht_zero]
          _ = sumFin (fun j => sumFin (fun i => u' i * (G i j * y0 j))) := by
              apply sumFin_congr; intro j; rw [← sumFin_mul_const]
              apply sumFin_congr; intro i; rat_ring
          _ = sumFin (fun i => sumFin (fun j => u' i * (G i j * y0 j))) := sumFin_comm _
          _ = sumFin (fun i => u' i * sumFin (fun j => G i j * y0 j)) := by
              apply sumFin_congr; intro i; rw [← sumFin_const_mul]
          _ ≤ sumFin (fun i => u' i * g i) := by
              apply sumFin_le; intro i
              exact Q.mul_le_mul_of_nonneg_left (hy0 i) (hu'_nonneg i)
          _ = sumFin (fun i => g i * u' i) := by
              apply sumFin_congr; intro i; exact Q.mul_comm _ _
      have hy'_sum : dotVec c y' ≤ 0 := by
        dsimp [dotVec]
        calc sumFin (fun j => c j * y' j)
          _ = sumFin (fun j => mulVec (transpose G) u0 j * y' j) := by
              apply sumFin_congr; intro j; rw [hu0_eq]
          _ = sumFin (fun j => sumFin (fun i => u0 i * (G i j * y' j))) := by
              apply sumFin_congr; intro j; dsimp [mulVec, transpose]
              rw [← sumFin_mul_const]; apply sumFin_congr; intro i; rat_ring
          _ = sumFin (fun i => sumFin (fun j => u0 i * (G i j * y' j))) := sumFin_comm _
          _ = sumFin (fun i => u0 i * sumFin (fun j => G i j * y' j)) := by
              apply sumFin_congr; intro i; rw [← sumFin_const_mul]
          _ ≤ sumFin (fun i => u0 i * (0 * g i)) := by
              apply sumFin_le; intro i
              have hi0 : sumFin (fun j => G i j * y' j) ≤ 0 * g i := by
                rw [ht_zero]; exact h_col_I i
              exact Q.mul_le_mul_of_nonneg_left hi0 (hu0_nonneg i)
          _ = 0 := by
              apply sumFin_eq_zero_of_all_zero; intro i
              have : u0 i * (0 * g i) = 0 := by rat_ring
              exact this
      exact Q.not_lt_of_le (Q.le_trans hy'_sum hu'_sum) h_rhs_neg

/-- Strong LP duality existence in zero-gap form: `dotVec g u - dotVec c y = 0`. -/
theorem lp_strong_duality_exists {p q : Nat} (G : Mat p q) (g : QVec p) (c : QVec q)
    (hP : ∃ y0 : QVec q, PFeas G g y0)
    (hD : ∃ u0 : QVec p, DFeas G c u0) :
    ∃ y : QVec q, ∃ u : QVec p,
      PFeas G g y ∧ DFeas G c u ∧ dotVec g u - dotVec c y = 0 := by
  rcases lp_strong_duality G g c hP hD with ⟨y, u, hy, hu, heq⟩
  refine ⟨y, u, hy, hu, ?_⟩
  rw [heq, Q.sub_self]

/-! ## Section 5: Weighted and Unit `ℓ¹` Cochain Strong Duality -/

private theorem weighted_weak_duality_mat {m n : Nat} (D : Mat m n) (w ω y : QVec m)
    (α : QVec n)
    (hbox : ∀ i : Fin m, qabs (y i) ≤ w i)
    (hann : mulVec (transpose D) y = vzero) :
    dotVec y ω ≤ repairCost (List.finRange m) w (mulVec D) ω α := by
  have hpair : dotVec y ω = dotVec y (vsub ω (mulVec D α)) := by
    rw [dotVec_sub_right, dotVec_mulVec_transpose, hann, dotVec_vzero_left_local]
    rat_ring
  rw [hpair]
  dsimp [dotVec, repairCost, weightedL1, sumFin, vsub]
  apply sumOver_le
  intro i _
  have hb := (qabs_le_iff_neg_le_and_le (y i) (w i)).mp (hbox i)
  exact mul_le_weight_mul_qabs (y i) (w i) (ω i - mulVec D α i) hb.1 hb.2

/-- Weighted `ℓ¹` cochain repair strong duality over `Q`: for any matrix `D : Mat m n`,
nonnegative edge weights `w : QVec m`, and target cochain `ω : QVec m`, there exist
an optimal potential `α : QVec n` and an optimal dual witness `y : QVec m` satisfying
`∀ i, qabs (y i) ≤ w i`, `D^T y = 0`, zero primal-dual gap, and `IsRepairMin`. -/
theorem weighted_l1_strong_duality_exists {m n : Nat}
    (D : Mat m n) (w ω : QVec m)
    (hw : ∀ i : Fin m, 0 ≤ w i) :
    ∃ α : QVec n, ∃ y : QVec m,
      (∀ i : Fin m, qabs (y i) ≤ w i) ∧
      mulVec (transpose D) y = vzero ∧
      repairCost (List.finRange m) w (mulVec D) ω α = dotVec y ω ∧
      IsRepairMin (List.finRange m) w (mulVec D) ω (dotVec y ω) := by
  let G_rows := n + (n + (m + m))
  let G_r1 : Mat n m := fun v e => D e v
  let G_r2 : Mat n m := fun v e => -D e v
  let G_r3 : Mat m m := fun e0 e => if e = e0 then (1 : Q) else 0
  let G_r4 : Mat m m := fun e0 e => if e = e0 then (-1 : Q) else 0
  let G_lp : Mat G_rows m := catMat G_r1 (catMat G_r2 (catMat G_r3 G_r4))
  let g_lp : QVec G_rows := catVec (vzero : QVec n) (catVec (vzero : QVec n) (catVec w w))
  have hP : ∃ y0 : QVec m, PFeas G_lp g_lp y0 := by
    refine ⟨vzero, ?_⟩
    intro i
    rw [dotVec_vzero_right_local]
    exact catVec_nonneg (fun _ => Q.le_refl 0)
      (catVec_nonneg (fun _ => Q.le_refl 0) (catVec_nonneg hw hw)) i
  have hD : ∃ u0 : QVec G_rows, DFeas G_lp ω u0 := by
    let u0 : QVec G_rows :=
      catVec (vzero : QVec n) (catVec (vzero : QVec n)
        (catVec (fun e => qmax0 (ω e)) (fun e => qmax0 (-ω e))))
    refine ⟨u0, ?_, ?_⟩
    · exact catVec_nonneg (fun _ => Q.le_refl 0)
        (catVec_nonneg (fun _ => Q.le_refl 0)
          (catVec_nonneg (fun e => qmax0_nonneg (ω e)) (fun e => qmax0_nonneg (-ω e))))
    · funext e
      dsimp [mulVec, transpose]
      rw [sumFin_split4]
      have h1 : sumFin (leftPart (fun i => G_lp i e * u0 i)) = 0 := by
        have hz : ∀ v : Fin n, leftPart (fun i => G_lp i e * u0 i) v = 0 := by
          intro v
          dsimp [leftPart, u0]
          rw [catVec_leftIdx (vzero : QVec n) _ v]
          exact Q.mul_zero _
        rw [sumFin_congr hz]; exact sumFin_zero_fn
      have h2 : sumFin (leftPart (rightPart (fun i => G_lp i e * u0 i))) = 0 := by
        have hz : ∀ v : Fin n, leftPart (rightPart (fun i => G_lp i e * u0 i)) v = 0 := by
          intro v
          dsimp [leftPart, rightPart, u0]
          rw [catVec_rightIdx (vzero : QVec n) _ ⟨v.1, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right n _)⟩,
            catVec_leftIdx (vzero : QVec n) _ v]
          exact Q.mul_zero _
        rw [sumFin_congr hz]; exact sumFin_zero_fn
      have h3 : sumFin (leftPart (rightPart (rightPart (fun i => G_lp i e * u0 i)))) =
          qmax0 (ω e) := by
        have hite : ∀ e0 : Fin m,
            leftPart (rightPart (rightPart (fun i => G_lp i e * u0 i))) e0 =
              (if e = e0 then (1 : Q) else 0) * qmax0 (ω e0) := by
          intro e0
          dsimp [leftPart, rightPart, G_lp, u0]
          rw [catMat_rightIdx G_r1 _ ⟨n + e0.1, by have := e0.isLt; omega⟩,
            catMat_rightIdx G_r2 _ ⟨e0.1, Nat.lt_of_lt_of_le e0.isLt (Nat.le_add_right m m)⟩,
            catMat_leftIdx G_r3 G_r4 e0,
            catVec_rightIdx (vzero : QVec n) _ ⟨n + e0.1, by have := e0.isLt; omega⟩,
            catVec_rightIdx (vzero : QVec n) _ ⟨e0.1, Nat.lt_of_lt_of_le e0.isLt (Nat.le_add_right m m)⟩,
            catVec_leftIdx (fun e1 => qmax0 (ω e1)) (fun e1 => qmax0 (-ω e1)) e0]
        have hite_sym : ∀ e0 : Fin m,
            (if e = e0 then (1 : Q) else 0) * qmax0 (ω e0) =
              (if e0 = e then (1 : Q) else 0) * qmax0 (ω e0) := by
          intro e0
          by_cases hee : e = e0
          · subst hee; simp
          · have hee' : e0 ≠ e := fun h => hee h.symm
            simp [hee, hee']
        rw [sumFin_congr hite, sumFin_congr hite_sym, sumFin_ite_mul e 1 (fun e0 => qmax0 (ω e0)),
          Q.one_mul]
      have h4 : sumFin (rightPart (rightPart (rightPart (fun i => G_lp i e * u0 i)))) =
          -qmax0 (-ω e) := by
        have hite : ∀ e0 : Fin m,
            rightPart (rightPart (rightPart (fun i => G_lp i e * u0 i))) e0 =
              (if e = e0 then (-1 : Q) else 0) * qmax0 (-ω e0) := by
          intro e0
          dsimp [rightPart, G_lp, u0]
          rw [catMat_rightIdx G_r1 _ ⟨n + (m + e0.1), by have := e0.isLt; omega⟩,
            catMat_rightIdx G_r2 _ ⟨m + e0.1, Nat.add_lt_add_left e0.isLt m⟩,
            catMat_rightIdx G_r3 G_r4 e0,
            catVec_rightIdx (vzero : QVec n) _ ⟨n + (m + e0.1), by have := e0.isLt; omega⟩,
            catVec_rightIdx (vzero : QVec n) _ ⟨m + e0.1, Nat.add_lt_add_left e0.isLt m⟩,
            catVec_rightIdx (fun e1 => qmax0 (ω e1)) (fun e1 => qmax0 (-ω e1)) e0]
        have hite_sym : ∀ e0 : Fin m,
            (if e = e0 then (-1 : Q) else 0) * qmax0 (-ω e0) =
              (if e0 = e then (-1 : Q) else 0) * qmax0 (-ω e0) := by
          intro e0
          by_cases hee : e = e0
          · subst hee; simp
          · have hee' : e0 ≠ e := fun h => hee h.symm
            simp [hee, hee']
        rw [sumFin_congr hite, sumFin_congr hite_sym,
          sumFin_ite_mul e (-1) (fun e0 => qmax0 (-ω e0))]
        rat_ring
      rw [h1, h2, h3, h4]
      have heq : 0 + 0 + qmax0 (ω e) + -qmax0 (-ω e) = qmax0 (ω e) - qmax0 (-ω e) := by rat_ring
      rw [heq]
      exact qmax0_sub_qmax0_neg (ω e)
  obtain ⟨y, u, hy_feas, ⟨hu_nonneg, hu_eq⟩, h_lp_eq⟩ := lp_strong_duality G_lp g_lp ω hP hD
  have hann : mulVec (transpose D) y = vzero := by
    funext v
    let r1 : Fin G_rows := ⟨v.1, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right n _)⟩
    let r2 : Fin G_rows := ⟨n + v.1, by have := v.isLt; omega⟩
    have hv1 := hy_feas r1
    have hv2 := hy_feas r2
    have hGr1 : G_lp r1 = G_r1 v := catMat_leftIdx G_r1 _ v
    have hgr1 : g_lp r1 = 0 := catVec_leftIdx (vzero : QVec n) _ v
    have hGr2 : G_lp r2 = G_r2 v := by
      dsimp [G_lp, r2]
      rw [catMat_rightIdx G_r1 _ ⟨v.1, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right n _)⟩,
        catMat_leftIdx G_r2 _ v]
    have hgr2 : g_lp r2 = 0 := by
      dsimp [g_lp, r2]
      rw [catVec_rightIdx (vzero : QVec n) _ ⟨v.1, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right n _)⟩,
        catVec_leftIdx (vzero : QVec n) _ v]
      rfl
    rw [hGr1, hgr1] at hv1
    rw [hGr2, hgr2] at hv2
    have hv1' : mulVec (transpose D) y v ≤ 0 := hv1
    have hv2' : -(mulVec (transpose D) y v) ≤ 0 := by
      have heq : dotVec (G_r2 v) y = -(mulVec (transpose D) y v) := by
        dsimp [dotVec, G_r2, mulVec, transpose]
        rw [← sumFin_neg]
        apply sumFin_congr; intro e; rat_ring
      rwa [heq] at hv2
    exact Q.le_antisymm hv1' (q_le_of_neg_le_zero hv2')
  have hbox : ∀ e : Fin m, qabs (y e) ≤ w e := by
    intro e
    let r3 : Fin G_rows := ⟨n + (n + e.1), by have := e.isLt; omega⟩
    let r4 : Fin G_rows := ⟨n + (n + (m + e.1)), by have := e.isLt; omega⟩
    have he1 := hy_feas r3
    have he2 := hy_feas r4
    have hGr3 : G_lp r3 = G_r3 e := by
      dsimp [G_lp, r3]
      rw [catMat_rightIdx G_r1 _ ⟨n + e.1, by have := e.isLt; omega⟩,
        catMat_rightIdx G_r2 _ ⟨e.1, Nat.lt_of_lt_of_le e.isLt (Nat.le_add_right m m)⟩,
        catMat_leftIdx G_r3 G_r4 e]
    have hgr3 : g_lp r3 = w e := by
      dsimp [g_lp, r3]
      rw [catVec_rightIdx (vzero : QVec n) _ ⟨n + e.1, by have := e.isLt; omega⟩,
        catVec_rightIdx (vzero : QVec n) _ ⟨e.1, Nat.lt_of_lt_of_le e.isLt (Nat.le_add_right m m)⟩,
        catVec_leftIdx w w e]
    have hGr4 : G_lp r4 = G_r4 e := by
      dsimp [G_lp, r4]
      rw [catMat_rightIdx G_r1 _ ⟨n + (m + e.1), by have := e.isLt; omega⟩,
        catMat_rightIdx G_r2 _ ⟨m + e.1, Nat.add_lt_add_left e.isLt m⟩,
        catMat_rightIdx G_r3 G_r4 e]
    have hgr4 : g_lp r4 = w e := by
      dsimp [g_lp, r4]
      rw [catVec_rightIdx (vzero : QVec n) _ ⟨n + (m + e.1), by have := e.isLt; omega⟩,
        catVec_rightIdx (vzero : QVec n) _ ⟨m + e.1, Nat.add_lt_add_left e.isLt m⟩,
        catVec_rightIdx w w e]
    rw [hGr3, hgr3] at he1
    rw [hGr4, hgr4] at he2
    have hy_le : y e ≤ w e := by
      dsimp [dotVec, G_r3] at he1
      have heq : sumFin (fun e' => (if e' = e then (1 : Q) else 0) * y e') = y e := by
        rw [sumFin_ite_mul e 1 y, Q.one_mul]
      rwa [heq] at he1
    have hny_le : -y e ≤ w e := by
      dsimp [dotVec, G_r4] at he2
      have heq : sumFin (fun e' => (if e' = e then (-1 : Q) else 0) * y e') = -y e := by
        rw [sumFin_ite_mul e (-1) y]
        rat_ring
      rwa [heq] at he2
    have hneg_w : -w e ≤ y e := by
      have h := (Q.neg_le_neg_iff (w e) (-y e)).mpr hny_le
      rwa [Q.neg_neg] at h
    exact (qabs_le_iff_neg_le_and_le (y e) (w e)).mpr ⟨hneg_w, hy_le⟩
  let u_vp : QVec n := leftPart u
  let u_vn : QVec n := leftPart (rightPart u)
  let u_ep : QVec m := leftPart (rightPart (rightPart u))
  let u_en : QVec m := rightPart (rightPart (rightPart u))
  let α : QVec n := fun v => u_vp v - u_vn v
  have hu_ep_nn : ∀ e : Fin m, 0 ≤ u_ep e := fun e =>
    hu_nonneg ⟨n + (n + e.1), by have := e.isLt; omega⟩
  have hu_en_nn : ∀ e : Fin m, 0 ≤ u_en e := fun e =>
    hu_nonneg ⟨n + (n + (m + e.1)), by have := e.isLt; omega⟩
  have h_res_eq : ∀ e : Fin m, ω e - mulVec D α e = u_ep e - u_en e := by
    intro e
    have he := congrFun hu_eq e
    dsimp [mulVec, transpose] at he
    rw [sumFin_split4] at he
    have h1 : sumFin (leftPart (fun i => G_lp i e * u i)) = sumFin (fun v => D e v * u_vp v) := by
      apply sumFin_congr; intro v
      dsimp [leftPart, G_lp, u_vp]
      rw [catMat_leftIdx G_r1 _ v]
    have h2 : sumFin (leftPart (rightPart (fun i => G_lp i e * u i))) =
        -sumFin (fun v => D e v * u_vn v) := by
      rw [← sumFin_neg]
      apply sumFin_congr; intro v
      dsimp [leftPart, rightPart, G_lp, u_vn]
      rw [catMat_rightIdx G_r1 _ ⟨v.1, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right n _)⟩,
        catMat_leftIdx G_r2 _ v]
      dsimp [G_r2]; rat_ring
    have h3 : sumFin (leftPart (rightPart (rightPart (fun i => G_lp i e * u i)))) = u_ep e := by
      have hite : ∀ e0 : Fin m,
          leftPart (rightPart (rightPart (fun i => G_lp i e * u i))) e0 =
            (if e0 = e then (1 : Q) else 0) * u_ep e0 := by
        intro e0
        dsimp [leftPart, rightPart, G_lp, u_ep]
        rw [catMat_rightIdx G_r1 _ ⟨n + e0.1, by have := e0.isLt; omega⟩,
          catMat_rightIdx G_r2 _ ⟨e0.1, Nat.lt_of_lt_of_le e0.isLt (Nat.le_add_right m m)⟩,
          catMat_leftIdx G_r3 G_r4 e0]
        dsimp [G_r3]
        by_cases hee : e = e0
        · subst hee; simp
        · have hee' : e0 ≠ e := fun h => hee h.symm
          simp [hee, hee']
      rw [sumFin_congr hite, sumFin_ite_mul e 1 u_ep, Q.one_mul]
    have h4 : sumFin (rightPart (rightPart (rightPart (fun i => G_lp i e * u i)))) = -u_en e := by
      have hite : ∀ e0 : Fin m,
          rightPart (rightPart (rightPart (fun i => G_lp i e * u i))) e0 =
            (if e0 = e then (-1 : Q) else 0) * u_en e0 := by
        intro e0
        dsimp [rightPart, G_lp, u_en]
        rw [catMat_rightIdx G_r1 _ ⟨n + (m + e0.1), by have := e0.isLt; omega⟩,
          catMat_rightIdx G_r2 _ ⟨m + e0.1, Nat.add_lt_add_left e0.isLt m⟩,
          catMat_rightIdx G_r3 G_r4 e0]
        dsimp [G_r4]
        by_cases hee : e = e0
        · subst hee; simp
        · have hee' : e0 ≠ e := fun h => hee h.symm
          simp [hee, hee']
      rw [sumFin_congr hite, sumFin_ite_mul e (-1) u_en]
      rat_ring
    rw [h1, h2, h3, h4] at he
    have hDα : mulVec D α e =
        sumFin (fun v => D e v * u_vp v) - sumFin (fun v => D e v * u_vn v) := by
      dsimp [mulVec, α]
      rw [← sumFin_sub]
      apply sumFin_congr; intro v; rat_ring
    rw [← he, hDα]
    rat_ring
  have h_cost_le : repairCost (List.finRange m) w (mulVec D) ω α ≤ dotVec y ω := by
    have h_rhs : dotVec g_lp u = sumFin (fun e => w e * (u_ep e + u_en e)) := by
      dsimp [dotVec]
      rw [sumFin_split4]
      have h1 : sumFin (leftPart (fun i => g_lp i * u i)) = 0 := by
        have hz : ∀ v : Fin n, leftPart (fun i => g_lp i * u i) v = 0 := by
          intro v; dsimp [leftPart, g_lp]
          rw [catVec_leftIdx (vzero : QVec n) _ v]; exact Q.zero_mul _
        rw [sumFin_congr hz]; exact sumFin_zero_fn
      have h2 : sumFin (leftPart (rightPart (fun i => g_lp i * u i))) = 0 := by
        have hz : ∀ v : Fin n, leftPart (rightPart (fun i => g_lp i * u i)) v = 0 := by
          intro v; dsimp [leftPart, rightPart, g_lp]
          rw [catVec_rightIdx (vzero : QVec n) _ ⟨v.1, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right n _)⟩,
            catVec_leftIdx (vzero : QVec n) _ v]; exact Q.zero_mul _
        rw [sumFin_congr hz]; exact sumFin_zero_fn
      have h3 : sumFin (leftPart (rightPart (rightPart (fun i => g_lp i * u i)))) =
          sumFin (fun e => w e * u_ep e) := by
        apply sumFin_congr; intro e
        dsimp [leftPart, rightPart, g_lp, u_ep]
        rw [catVec_rightIdx (vzero : QVec n) _ ⟨n + e.1, by have := e.isLt; omega⟩,
          catVec_rightIdx (vzero : QVec n) _ ⟨e.1, Nat.lt_of_lt_of_le e.isLt (Nat.le_add_right m m)⟩,
          catVec_leftIdx w w e]
      have h4 : sumFin (rightPart (rightPart (rightPart (fun i => g_lp i * u i)))) =
          sumFin (fun e => w e * u_en e) := by
        apply sumFin_congr; intro e
        dsimp [rightPart, g_lp, u_en]
        rw [catVec_rightIdx (vzero : QVec n) _ ⟨n + (m + e.1), by have := e.isLt; omega⟩,
          catVec_rightIdx (vzero : QVec n) _ ⟨m + e.1, Nat.add_lt_add_left e.isLt m⟩,
          catVec_rightIdx w w e]
      rw [h1, h2, h3, h4, Q.zero_add, Q.zero_add, ← sumFin_add]
      apply sumFin_congr; intro e; rat_ring
    have h_cost_ub : repairCost (List.finRange m) w (mulVec D) ω α ≤
        sumFin (fun e => w e * (u_ep e + u_en e)) := by
      dsimp [repairCost, weightedL1, sumFin]
      apply sumOver_le
      intro e _
      rw [h_res_eq e]
      exact Q.mul_le_mul_of_nonneg_left
        (qabs_sub_le_add_of_nonneg (hu_ep_nn e) (hu_en_nn e)) (hw e)
    have h_pair_comm : dotVec ω y = dotVec y ω := dotVec_comm ω y
    rw [← h_rhs] at h_cost_ub
    rw [← h_lp_eq, h_pair_comm] at h_cost_ub
    exact h_cost_ub
  have h_weak := weighted_weak_duality_mat D w ω y α hbox hann
  have h_eq : repairCost (List.finRange m) w (mulVec D) ω α = dotVec y ω :=
    Q.le_antisymm h_cost_le h_weak
  refine ⟨α, y, hbox, hann, h_eq, ?_⟩
  refine ⟨?_, ⟨α, h_eq⟩⟩
  intro α'
  exact weighted_weak_duality_mat D w ω y α' hbox hann

/-- Unit-weight `ℓ¹` cochain repair strong duality (`w = 1`), matching the
`GR002.QuotientL1Duality.zero_gap_optimality_sufficient` signature. -/
theorem unit_l1_strong_duality_exists {m n : Nat}
    (D : Mat m n) (ω : QVec m) :
    ∃ α : QVec n, ∃ y : QVec m,
      linfBound y 1 ∧
      mulVec (transpose D) y = vzero ∧
      l1Norm (vsub ω (mulVec D α)) = dotVec y ω ∧
      IsRepairMin (List.finRange m) (fun _ => (1 : Q)) (mulVec D) ω (dotVec y ω) := by
  have hw : ∀ i : Fin m, (0 : Q) ≤ 1 := fun _ => by decide
  rcases weighted_l1_strong_duality_exists D (fun _ => (1 : Q)) ω hw with
    ⟨α, y, hbox, hann, hgap, hmin⟩
  have hl1 : l1Norm (vsub ω (mulVec D α)) =
      repairCost (List.finRange m) (fun _ => (1 : Q)) (mulVec D) ω α := by
    dsimp [l1Norm, repairCost, weightedL1, sumFin, vsub]
    apply sumOver_congr
    intro i _
    exact (Q.one_mul (qabs (ω i - mulVec D α i))).symm
  exact ⟨α, y, hbox, hann, hl1.trans hgap, hmin⟩

/-! ## Section 6: Concrete Rational Witness Sanity Checks -/

private def ratWitnessD : Mat 2 1
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 2

private def ratWitnessOmega : QVec 2
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0

private def ratWitnessY : QVec 2
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -(1 / 2 : Q)

/-- Concrete rational-dual witness check matching `QuotientL1Duality`:
`D = [[1], [2]]`, `ω = [1, 0]` attains minimum `1` at `α = [0]` with `y = [1, -1/2]`,
and `unit_l1_strong_duality_exists` produces an optimal pair `(α, y)` with `dotVec y ω = 1`. -/
theorem ratWitness_strong_duality_check :
    linfBound ratWitnessY 1 ∧
    mulVec (transpose ratWitnessD) ratWitnessY = vzero ∧
    l1Norm (vsub ratWitnessOmega (mulVec ratWitnessD (vzero : QVec 1))) = 1 ∧
    dotVec ratWitnessY ratWitnessOmega = 1 ∧
    ∃ α : QVec 1, ∃ y : QVec 2,
      linfBound y 1 ∧
      mulVec (transpose ratWitnessD) y = vzero ∧
      l1Norm (vsub ratWitnessOmega (mulVec ratWitnessD α)) = 1 ∧
      dotVec y ratWitnessOmega = 1 := by
  have hy : linfBound ratWitnessY 1 := by
    intro i
    match i with
    | ⟨0, _⟩ => dsimp [ratWitnessY]; decide
    | ⟨1, _⟩ => dsimp [ratWitnessY]; decide
  have hD : mulVec (transpose ratWitnessD) ratWitnessY = vzero := by
    funext j
    match j with
    | ⟨0, _⟩ =>
      dsimp [mulVec, transpose, ratWitnessD, ratWitnessY, vzero, sumFin, sumOver]
      decide
  have hl1 : l1Norm (vsub ratWitnessOmega (mulVec ratWitnessD (vzero : QVec 1))) = 1 := by
    dsimp [l1Norm, vsub, ratWitnessOmega, mulVec, ratWitnessD, vzero, sumFin, sumOver]
    decide
  have hdot : dotVec ratWitnessY ratWitnessOmega = 1 := by
    dsimp [dotVec, ratWitnessY, ratWitnessOmega, sumFin, sumOver]
    decide
  rcases unit_l1_strong_duality_exists ratWitnessD ratWitnessOmega with
    ⟨α, y, hy', hD', hgap', hmin'⟩
  have hopt_le : dotVec y ratWitnessOmega ≤ 1 := by
    have h1 := hmin'.1 (vzero : QVec 1)
    have hcost : repairCost (List.finRange 2) (fun _ => (1 : Q))
        (mulVec ratWitnessD) ratWitnessOmega (vzero : QVec 1) = 1 := by
      dsimp [repairCost, weightedL1, mulVec, ratWitnessD, ratWitnessOmega, vzero, sumOver]
      decide
    rwa [hcost] at h1
  have hopt_ge : 1 ≤ dotVec y ratWitnessOmega := by
    have hl1_1 : repairCost (List.finRange 2) (fun _ => (1 : Q))
        (mulVec ratWitnessD) ratWitnessOmega α = dotVec y ratWitnessOmega := by
      rw [← hgap']
      dsimp [l1Norm, repairCost, weightedL1, sumFin, vsub]
      apply sumOver_congr; intro i _; exact Q.one_mul _
    have h2 := weighted_weak_duality_mat ratWitnessD (fun _ => (1 : Q))
      ratWitnessOmega ratWitnessY α hy hD
    rw [hdot] at h2
    have h3 : l1Norm (vsub ratWitnessOmega (mulVec ratWitnessD α)) =
        repairCost (List.finRange 2) (fun _ => (1 : Q))
          (mulVec ratWitnessD) ratWitnessOmega α := by
      dsimp [l1Norm, repairCost, weightedL1, sumFin, vsub]
      apply sumOver_congr; intro i _; exact (Q.one_mul _).symm
    rw [← h3, hgap'] at h2
    exact h2
  have hval : dotVec y ratWitnessOmega = 1 := Q.le_antisymm hopt_le hopt_ge
  refine ⟨hy, hD, hl1, hdot, α, y, hy', hD', ?_, hval⟩
  rwa [hval] at hgap'

private def cycD : Mat 3 3
  | ⟨0, _⟩, ⟨0, _⟩ => -1 | ⟨0, _⟩, ⟨1, _⟩ => 1  | ⟨0, _⟩, ⟨2, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => 0  | ⟨1, _⟩, ⟨1, _⟩ => -1 | ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 1  | ⟨2, _⟩, ⟨1, _⟩ => 0  | ⟨2, _⟩, ⟨2, _⟩ => -1

private def cycH : QVec 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0

private def cycX2 : QVec 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1

private def cycY : QVec 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1

/-- Oriented 3-cycle witness check matching `WeightedL1Duality.ThreeCycleWitness`:
`cycY = (1, 1, 1)` certifies minimum `1` for `cycH = (1, 0, 0)`, attained by both
`vzero` and `cycX2 = (0, 1, 1)`. -/
theorem cyc_strong_duality_check :
    linfBound cycY 1 ∧
    mulVec (transpose cycD) cycY = vzero ∧
    l1Norm (vsub cycH (mulVec cycD (vzero : QVec 3))) = 1 ∧
    l1Norm (vsub cycH (mulVec cycD cycX2)) = 1 ∧
    dotVec cycY cycH = 1 ∧
    IsRepairMin (List.finRange 3) (fun _ => (1 : Q)) (mulVec cycD) cycH 1 := by
  have hy : linfBound cycY 1 := by
    intro i
    match i with
    | ⟨0, _⟩ => dsimp [cycY]; decide
    | ⟨1, _⟩ => dsimp [cycY]; decide
    | ⟨2, _⟩ => dsimp [cycY]; decide
  have hD : mulVec (transpose cycD) cycY = vzero := by
    funext v
    match v with
    | ⟨0, _⟩ => dsimp [mulVec, transpose, cycD, cycY, vzero, sumFin, sumOver]; decide
    | ⟨1, _⟩ => dsimp [mulVec, transpose, cycD, cycY, vzero, sumFin, sumOver]; decide
    | ⟨2, _⟩ => dsimp [mulVec, transpose, cycD, cycY, vzero, sumFin, sumOver]; decide
  have hl1_1 : l1Norm (vsub cycH (mulVec cycD (vzero : QVec 3))) = 1 := by
    dsimp [l1Norm, vsub, cycH, mulVec, cycD, vzero, sumFin, sumOver]; decide
  have hl1_2 : l1Norm (vsub cycH (mulVec cycD cycX2)) = 1 := by
    dsimp [l1Norm, vsub, cycH, mulVec, cycD, cycX2, sumFin, sumOver]; decide
  have hdot : dotVec cycY cycH = 1 := by
    dsimp [dotVec, cycY, cycH, sumFin, sumOver]; decide
  refine ⟨hy, hD, hl1_1, hl1_2, hdot, ?_⟩
  refine ⟨?_, ⟨vzero, ?_⟩⟩
  · intro α
    have h1 := weighted_weak_duality_mat cycD (fun _ => (1 : Q)) cycH cycY α hy hD
    rwa [hdot] at h1
  · dsimp [repairCost, weightedL1]
    have heq : sumOver (List.finRange 3)
        (fun e => (1 : Q) * qabs (cycH e - mulVec cycD (vzero : QVec 3) e)) =
        l1Norm (vsub cycH (mulVec cycD (vzero : QVec 3))) := by
      dsimp [l1Norm, sumFin, vsub]
      apply sumOver_congr; intro i _; exact Q.one_mul _
    rw [heq, hl1_1]

/-- Zero-dimension boundary check: both `m = 0, n = 1` and `m = 2, n = 0` instantiate
`unit_l1_strong_duality_exists` without vacuity or division-by-zero issues. -/
theorem zero_dim_strong_duality_check :
    (∃ α : QVec 1, ∃ y : QVec 0,
      linfBound y 1 ∧
      mulVec (transpose (zeroMat 0 1)) y = vzero ∧
      l1Norm (vsub (vzero : QVec 0) (mulVec (zeroMat 0 1) α)) = dotVec y (vzero : QVec 0)) ∧
    (∃ α : QVec 0, ∃ y : QVec 2,
      linfBound y 1 ∧
      mulVec (transpose (zeroMat 2 0)) y = vzero ∧
      l1Norm (vsub ratWitnessOmega (mulVec (zeroMat 2 0) α)) = dotVec y ratWitnessOmega) := by
  refine ⟨?_, ?_⟩
  · rcases unit_l1_strong_duality_exists (zeroMat 0 1) (vzero : QVec 0) with
      ⟨α, y, hy, hD, hgap, _⟩
    exact ⟨α, y, hy, hD, hgap⟩
  · rcases unit_l1_strong_duality_exists (zeroMat 2 0) ratWitnessOmega with
      ⟨α, y, hy, hD, hgap, _⟩
    exact ⟨α, y, hy, hD, hgap⟩

end GR002.StrongLPDuality
