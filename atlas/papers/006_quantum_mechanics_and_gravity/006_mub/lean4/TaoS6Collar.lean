/-!
# Tao \(S_6\) collar arithmetic, and an abstract \(K_6\) coloring obstruction

The Rust certificate `tao_collar::certify_krawczyk_ball` recomputes a left
inverse of the algebraic Jacobian and multiplies by the Machin bracket
`pi_rational_bounds()`, not by `22/7` or `333/106`. On the canonical exponent
matrix that computation returns an infinity-norm bound `683/168`. This file
does not recompute the inverse and does not store that Machin `κ`.

`22/7` and `333/106` are outer bounds around the Machin bracket. Once the
norm bound `683/168` is assumed, the elementary comparisons checked here are:

* `97^2 = 3·56^2 + 1`, the witness for the rational upper bound `97/56` on `√3`.
* `40 · (22/7) · (683/168) / 1000 = 7513/14700 < 1`. The fraction `7513/14700`
  is an upper comparison for the canonical `κ` at that norm, not the rational
  `kappa_hi` the Rust function stores.
* `7187 = 14700 - 7513` is the cleared numerator of
  `(1 - 7513/14700) · 2 · (333/106) / (683/168) > 1/2`, that is
  `2 · (2 · 7187) · 333 · 168 > 14700 · 106 · 683`. It is not a recomputed
  slope and it does not appear in the Rust source. The stored defect slope
  uses the Machin lower bound on `π`, not `333/106`.

A map `Fin 6 → Fin 5` collides. A proper coloring of every pair by five colors
is therefore impossible. The five atlas rows `1912, 1923, 2206, 2312, 2343`
are not a colored graph here, so this obstruction is not applied to them.
-/

namespace MUB.TaoS6Collar

/-- \(97^2 = 3 · 56^2 + 1\). -/
theorem sqrt3_witness : (97 : Int) ^ 2 = 3 * (56 : Int) ^ 2 + 1 := by
  decide

/-- Cross-multiplication of `40 · (22/7) · (683/168) · (1/1000) = 7513/14700`. -/
theorem kappa_cross_multiply :
    (40 : Int) * 22 * 683 * 14700 = 7513 * 7 * 168 * 1000 := by
  decide

theorem kappa_elementary_lt_one : (7513 : Int) < 14700 := by
  decide

/-- Elementary outer comparison, not the stored Machin slope.
`7187 = 14700 - 7513` clears
`(1 - 7513/14700) · 2 · (333/106) / (683/168) > 1/2`. -/
theorem defect_slope_above_half :
    (14700 : Int) - 7513 = 7187 ∧
      2 * (2 * 7187) * 333 * 168 > 14700 * 106 * 683 := by
  decide

/-- Largest index below `n` at which `p` is `true`, if any. -/
def findNat : (n : Nat) → (Nat → Bool) → Option Nat
  | 0, _ => none
  | k + 1, p => if p k = true then some k else findNat k p

theorem findNat_some {n : Nat} {p : Nat → Bool} {i : Nat} (h : findNat n p = some i) :
    i < n ∧ p i = true := by
  induction n generalizing i with
  | zero =>
    unfold findNat at h
    cases h
  | succ k ih =>
    unfold findNat at h
    split at h
    · cases h
      rename_i hp
      exact ⟨Nat.lt_succ_self k, hp⟩
    · obtain ⟨hlt, hp⟩ := ih h
      exact ⟨Nat.lt_succ_of_lt hlt, hp⟩

theorem findNat_none {n : Nat} {p : Nat → Bool} (h : findNat n p = none) {i : Nat}
    (hi : i < n) : p i = false := by
  induction n generalizing i with
  | zero =>
    exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
    unfold findNat at h
    split at h
    · cases h
    · rename_i hnot
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl hlt =>
        exact ih h hlt
      | inr heq =>
        subst heq
        cases hp : p i with
        | false => rfl
        | true => exact (hnot hp).elim

def embedSucc {m : Nat} (a : Fin m) : Fin (m + 1) :=
  ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩

theorem embedSucc_injective {m : Nat} {a b : Fin m} (h : embedSucc a = embedSucc b) : a = b := by
  apply Fin.ext
  exact congrArg (fun x : Fin (m + 1) => x.val) h

/-- Skip `hole` inside `Fin (n + 2)`. -/
def punch {n : Nat} (hole : Fin (n + 2)) (k : Fin (n + 1)) : Fin (n + 2) :=
  if h : k.val < hole.val then
    ⟨k.val, Nat.lt_trans h hole.isLt⟩
  else
    ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩

theorem punch_injective {n : Nat} (hole : Fin (n + 2)) {k1 k2 : Fin (n + 1)}
    (h : punch hole k1 = punch hole k2) : k1 = k2 := by
  if h1 : k1.val < hole.val then
    if h2 : k2.val < hole.val then
      have hval : (punch hole k1).val = (punch hole k2).val := congrArg Fin.val h
      rw [show (punch hole k1).val = k1.val from by unfold punch; rw [dite_eq_left h1]] at hval
      rw [show (punch hole k2).val = k2.val from by unfold punch; rw [dite_eq_left h2]] at hval
      exact Fin.ext hval
    else
      exfalso
      have hval : (punch hole k1).val = (punch hole k2).val := congrArg Fin.val h
      rw [show (punch hole k1).val = k1.val from by unfold punch; rw [dite_eq_left h1]] at hval
      rw [show (punch hole k2).val = k2.val + 1 from by unfold punch; rw [dite_eq_right h2]] at hval
      have hle : k1.val ≤ k2.val :=
        Nat.le_trans (Nat.le_of_lt h1) (Nat.le_of_not_lt h2)
      exact Nat.ne_of_lt (Nat.lt_succ_of_le hle) hval
  else
    if h2 : k2.val < hole.val then
      exfalso
      have hval : (punch hole k1).val = (punch hole k2).val := congrArg Fin.val h
      rw [show (punch hole k1).val = k1.val + 1 from by unfold punch; rw [dite_eq_right h1]] at hval
      rw [show (punch hole k2).val = k2.val from by unfold punch; rw [dite_eq_left h2]] at hval
      have hle : k2.val ≤ k1.val :=
        Nat.le_trans (Nat.le_of_lt h2) (Nat.le_of_not_lt h1)
      exact Nat.ne_of_lt (Nat.lt_succ_of_le hle) hval.symm
    else
      have hval : (punch hole k1).val = (punch hole k2).val := congrArg Fin.val h
      rw [show (punch hole k1).val = k1.val + 1 from by unfold punch; rw [dite_eq_right h1]] at hval
      rw [show (punch hole k2).val = k2.val + 1 from by unfold punch; rw [dite_eq_right h2]] at hval
      exact Fin.ext (by injection hval)

theorem punch_ne_hole {n : Nat} (hole : Fin (n + 2)) (k : Fin (n + 1)) :
    punch hole k ≠ hole := by
  intro h
  if hlt : k.val < hole.val then
    have hval : (punch hole k).val = hole.val := congrArg Fin.val h
    rw [show (punch hole k).val = k.val from by unfold punch; rw [dite_eq_left hlt]] at hval
    exact Nat.ne_of_lt hlt hval
  else
    have hval : (punch hole k).val = hole.val := congrArg Fin.val h
    rw [show (punch hole k).val = k.val + 1 from by unfold punch; rw [dite_eq_right hlt]] at hval
    have hle : hole.val ≤ k.val := Nat.le_of_not_lt hlt
    have hsucc : k.val + 1 ≤ k.val := Nat.le_trans (Nat.le_of_eq hval) hle
    exact Nat.not_succ_le_self k.val hsucc

theorem val_lt_of_ne_last {n : Nat} {x : Fin (n + 1)} (h : x ≠ Fin.last n) : x.val < n :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ x.isLt) fun hv => h (Fin.ext hv)

theorem color_of_decide_true {n : Nat} (c : Fin (n + 2) → Fin (n + 1)) (i : Nat)
    (hi : i < n + 2)
    (h : (if hk : i < n + 2 then decide (c ⟨i, hk⟩ = Fin.last n) else false) = true) :
    c ⟨i, hi⟩ = Fin.last n := by
  rw [dite_eq_left hi] at h
  exact of_decide_eq_true h

theorem val_lt_of_decide_false {n : Nat} (c : Fin (n + 2) → Fin (n + 1)) (k : Nat)
    (hk : k < n + 2)
    (h : (if hk : k < n + 2 then decide (c ⟨k, hk⟩ = Fin.last n) else false) = false) :
    (c ⟨k, hk⟩).val < n := by
  rw [dite_eq_left hk] at h
  exact val_lt_of_ne_last (of_decide_eq_false h)

/-- Two distinct inputs of `Fin (n + 1) → Fin n` with the same value. -/
def collSigma :
    (n : Nat) → (c : Fin (n + 1) → Fin n) → Σ' (i j : Fin (n + 1)), i ≠ j ∧ c i = c j
  | 0, c => Fin.elim0 (c 0)
  | n + 1, c => by
    let top : Fin (n + 1) := Fin.last n
    let p : Nat → Bool := fun k =>
      if hk : k < n + 2 then decide (c ⟨k, hk⟩ = top) else false
    match h1 : findNat (n + 2) p with
    | some i =>
      have hiLt : i < n + 2 := (findNat_some h1).1
      have hiP : p i = true := (findNat_some h1).2
      have hiColor : c ⟨i, hiLt⟩ = top := by
        unfold p at hiP
        exact color_of_decide_true c i hiLt hiP
      let q : Nat → Bool := fun j => if j = i then false else p j
      match h2 : findNat (n + 2) q with
      | some j =>
        have hjLt : j < n + 2 := (findNat_some h2).1
        have hjQ : q j = true := (findNat_some h2).2
        have hjNe : j ≠ i := by
          intro heq
          have hqfalse : q j = false := by
            subst heq
            unfold q
            rw [ite_eq_left rfl]
          exact Bool.noConfusion (hjQ.symm.trans hqfalse)
        have hjP : p j = true := by
          unfold q at hjQ
          rw [ite_eq_right hjNe] at hjQ
          exact hjQ
        have hjColor : c ⟨j, hjLt⟩ = top := by
          unfold p at hjP
          exact color_of_decide_true c j hjLt hjP
        exact ⟨⟨i, hiLt⟩, ⟨j, hjLt⟩, by
          intro hEq
          apply hjNe
          have hv := congrArg (fun x : Fin (n + 2) => x.val) hEq
          rw [show (⟨i, hiLt⟩ : Fin (n + 2)).val = i from rfl,
            show (⟨j, hjLt⟩ : Fin (n + 2)).val = j from rfl] at hv
          exact hv.symm, hiColor.trans hjColor.symm⟩
      | none =>
        let hole : Fin (n + 2) := ⟨i, hiLt⟩
        let c' : Fin (n + 1) → Fin n := fun k =>
          ⟨(c (punch hole k)).val, by
            have hvalNe : (punch hole k).val ≠ i := by
              intro hv
              exact punch_ne_hole hole k (Fin.ext hv)
            have hqfalse : q (punch hole k).val = false :=
              findNat_none h2 (punch hole k).isLt
            have hpfalse : p (punch hole k).val = false := by
              unfold q at hqfalse
              rw [ite_eq_right hvalNe] at hqfalse
              exact hqfalse
            unfold p at hpfalse
            exact val_lt_of_decide_false c (punch hole k).val (punch hole k).isLt hpfalse⟩
        let w := collSigma n c'
        have hne : punch hole w.1 ≠ punch hole w.2.1 := fun h => w.2.2.1 (punch_injective hole h)
        have hcolor : c (punch hole w.1) = c (punch hole w.2.1) := by
          apply Fin.ext
          have heq : (c' w.1).val = (c' w.2.1).val :=
            congrArg (fun x : Fin n => x.val) w.2.2.2
          unfold c' at heq
          exact heq
        exact ⟨punch hole w.1, punch hole w.2.1, hne, hcolor⟩
    | none =>
      let c' : Fin (n + 1) → Fin n := fun t =>
        ⟨(c (embedSucc t)).val, by
          have hpfalse : p (embedSucc t).val = false := findNat_none h1 (embedSucc t).isLt
          unfold p at hpfalse
          exact val_lt_of_decide_false c (embedSucc t).val (embedSucc t).isLt hpfalse⟩
      let w := collSigma n c'
      have hne : embedSucc w.1 ≠ embedSucc w.2.1 := fun h => w.2.2.1 (embedSucc_injective h)
      have hcolor : c (embedSucc w.1) = c (embedSucc w.2.1) := by
        apply Fin.ext
        have heq : (c' w.1).val = (c' w.2.1).val :=
          congrArg (fun x : Fin n => x.val) w.2.2.2
        unfold c' at heq
        exact heq
      exact ⟨embedSucc w.1, embedSucc w.2.1, hne, hcolor⟩

/-- Every map `Fin 6 → Fin 5` sends two distinct inputs to one color. -/
theorem every_fin6_to_fin5_collides (color : Fin 6 → Fin 5) :
    ∃ i j : Fin 6, i ≠ j ∧ color i = color j := by
  let w := collSigma 5 color
  exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2⟩

/-- Six vertices cannot be properly colored by five colors when every pair is an edge. -/
theorem k6_not_properly_five_colored (color : Fin 6 → Fin 5)
    (proper : ∀ i j : Fin 6, i ≠ j → color i ≠ color j) : False := by
  obtain ⟨i, j, hne, heq⟩ := every_fin6_to_fin5_collides color
  exact proper i j hne heq

/-- A proper 5-coloring of `edge` admits no embedded `K_6`.
The five atlas ids are not this graph. -/
theorem proper_five_coloring_excludes_k6 {n : Nat} (edge : Fin n → Fin n → Prop)
    (color : Fin n → Fin 5) (proper : ∀ i j : Fin n, i ≠ j → edge i j → color i ≠ color j)
    (embed : Fin 6 → Fin n) (embed_injective : Function.Injective embed)
    (clique : ∀ i j : Fin 6, i ≠ j → edge (embed i) (embed j)) : False := by
  refine k6_not_properly_five_colored (fun i => color (embed i)) ?_
  intro i j h_ne h_color
  have h_vertices : embed i ≠ embed j := fun h_eq => h_ne (embed_injective h_eq)
  exact proper (embed i) (embed j) h_vertices (clique i j h_ne) h_color

/-- The five strict-seed ids are five increasing numbers. They are not a graph. -/
theorem strict_seed_ids_are_five :
    ([1912, 1923, 2206, 2312, 2343] : List Nat).length = 5 ∧
      (1912 : Nat) < 1923 ∧ 1923 < 2206 ∧ 2206 < 2312 ∧ 2312 < 2343 := by
  decide

#print axioms sqrt3_witness
#print axioms kappa_cross_multiply
#print axioms kappa_elementary_lt_one
#print axioms defect_slope_above_half
#print axioms findNat_some
#print axioms findNat_none
#print axioms embedSucc_injective
#print axioms punch_injective
#print axioms punch_ne_hole
#print axioms val_lt_of_ne_last
#print axioms color_of_decide_true
#print axioms val_lt_of_decide_false
#print axioms collSigma
#print axioms every_fin6_to_fin5_collides
#print axioms k6_not_properly_five_colored
#print axioms proper_five_coloring_excludes_k6
#print axioms strict_seed_ids_are_five

end MUB.TaoS6Collar
