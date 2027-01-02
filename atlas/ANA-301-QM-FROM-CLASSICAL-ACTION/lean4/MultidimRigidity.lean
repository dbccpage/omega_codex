/-
  ANA-301 — Rigidity via the Laplacian recurrence (Derivation I of the
  PR #2022 review), mechanized for bivariate monomial-list polynomials.

  Extends `MultidimObstruction.lean` with: falling factorials, derivative
  words as monomial maps, commutation of the formal derivatives,
  coefficient extraction at the origin, the coefficient function of a
  product as a convolution, the coefficient-level product rule for the
  formal Laplacian `Phi` on convolutions, the one-step contraction
  identities, and the recurrence iteration. The headline theorems are
  `polynomial_rigidity`, `harmonic_rigidity`, and
  `laplacian_polynomial_rigidity`, all under formal coefficient
  hypotheses (the formal `Delta^2` and the formal obstruction
  combination vanish coefficientwise). The bridge from the analytic
  hypotheses of the paper to those formal hypotheses is the polynomial
  identity theorem and is NOT mechanized here. Lean core only; no
  `sorry`. See the claim ledger (CAW-20, CAW-21, CAW-23) for exactly
  which statements are mechanized and at what evidence level.
-/

import MultidimObstruction

namespace ANA301.MultidimRigidity

open ANA301.MultidimObstruction

/-- Factorial in `Nat`. -/
def factN : Nat → Nat
  | 0 => 1
  | a + 1 => (a + 1) * factN a

/-- Factorial over `Rat`. -/
def fact (a : Nat) : Rat := (factN a : Rat)

theorem factN_pos : ∀ (a : Nat), 0 < factN a := by
  intro a
  induction a with
  | zero => exact Nat.one_pos
  | succ a ih => exact Nat.mul_pos (Nat.succ_pos a) ih

theorem cast_pos : ∀ {n : Nat}, 0 < n → (0 : Rat) < (n : Rat) := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (Nat.not_lt_zero 0)
  | succ n ih =>
    intro _
    have e : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by grind
    rw [e]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · have hz : ((n : Rat)) = 0 := by rw [hn]; grind
      rw [hz]; grind
    · have h2 := ih hn; grind

theorem fact_ne_zero (a : Nat) : fact a ≠ 0 := by
  have hp : (0 : Rat) < fact a := cast_pos (factN_pos a)
  intro hh
  rw [hh] at hp
  grind

theorem fact_succ (a : Nat) : fact (a + 1) = ((a + 1 : Nat) : Rat) * fact a := by
  have h : factN (a + 1) = (a + 1) * factN a := rfl
  simp only [fact, h]
  grind

/-- Falling factorial `i (i-1) ... (i-a+1)` over `Rat`, by recursion on `a`. -/
def fall (i : Nat) : Nat → Rat
  | 0 => 1
  | a + 1 => fall i a * ((i - a : Nat) : Rat)

theorem fall_succ (i a : Nat) : fall i (a + 1) = fall i a * ((i - a : Nat) : Rat) := rfl

/-- `fall i a = 0` when `a > i`: the product contains the factor `i - i = 0`. -/
theorem fall_eq_zero_of_gt : ∀ {a i : Nat}, i < a → fall i a = 0 := by
  intro a
  induction a with
  | zero => intro i h; exact absurd h (Nat.not_lt_zero i)
  | succ a ih =>
    intro i h
    rw [fall_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · rw [ih h]; grind
    · subst h
      have hz : ((i - i : Nat) : Rat) = 0 := by simp only [Nat.sub_self]; grind
      rw [hz]; grind

/-- Shift identity: `fall i (a+1) = i * fall (i-1) a`. -/
theorem fall_succ_shift : ∀ (i a : Nat), fall i (a + 1) = (i : Rat) * fall (i - 1) a := by
  intro i a
  induction a with
  | zero => simp only [fall]; grind
  | succ a ih =>
    rw [fall_succ, ih, fall_succ]
    have hcast : ((i - 1 - a : Nat) : Rat) = ((i - (a + 1) : Nat) : Rat) := by
      congr 1; omega
    rw [hcast]; grind

/-- `fall a a = a!`. -/
theorem fall_self : ∀ (a : Nat), fall a a = fact a := by
  intro a
  induction a with
  | zero => rfl
  | succ a ih =>
    have h := fall_succ_shift (a + 1) a
    rw [h]
    show ((a + 1 : Nat) : Rat) * fall a a = fact (a + 1)
    rw [ih, fact_succ]

/-- Addition of derivative counts: `fall i (a+c) = fall i a * fall (i-a) c`. -/
theorem fall_add : ∀ (i a c : Nat), fall i (a + c) = fall i a * fall (i - a) c := by
  intro i a c
  induction c with
  | zero =>
    show fall i a = fall i a * 1
    grind
  | succ c ih =>
    have e1 : a + (c + 1) = (a + c) + 1 := by omega
    have e2 : i - (a + c) = (i - a) - c := by omega
    rw [e1, fall_succ, ih, fall_succ, e2]; grind

/-- Pointwise equality of monomial maps gives equality of mapped lists. -/
theorem map_ext_in {α β : Type} {f g : α → β} (l : List α)
    (h : ∀ m ∈ l, f m = g m) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

/-- Pointwise equality of summands gives equality of sums. -/
theorem sum_map_ext_in {α : Type} {f g : α → Rat} (l : List α)
    (h : ∀ m ∈ l, f m = g m) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      h a (by simp), ih (fun b hb => h b (by simp [hb]))]

/-- One monomial under `a` x-derivatives and `b` y-derivatives. -/
def dmono (a b : Nat) (m : Mono) : Mono :=
  (m.1 - a, m.2.1 - b, m.2.2 * fall m.1 a * fall m.2.1 b)

/-- The derivative word `x^a y^b` applied to a polynomial, as a monomial map. -/
def dword (a b : Nat) (p : Poly2) : Poly2 := p.map (dmono a b)

theorem dword_append (a b : Nat) (p q : Poly2) :
    dword a b (p ++ q) = dword a b p ++ dword a b q :=
  List.map_append

/-- Evaluation of a mapped polynomial. -/
theorem eval_map (f : Mono → Mono) (p : Poly2) (x y : Rat) :
    eval (p.map f) x y = (p.map fun m => evalMono (f m) x y).sum := by
  simp only [eval, List.map_map]
  apply sum_map_ext_in
  intro m _
  rfl

/-- Evaluation of a derivative word, as a sum over the monomials of `p`. -/
theorem eval_dword (a b : Nat) (p : Poly2) (x y : Rat) :
    eval (dword a b p) x y
      = (p.map fun m => m.2.2 * fall m.1 a * fall m.2.1 b
          * x ^ (m.1 - a) * y ^ (m.2.1 - b)).sum := by
  rw [dword, eval_map]
  apply sum_map_ext_in
  intro m _
  simp only [evalMono, dmono]

/-- A sum of zeros is zero. -/
theorem sum_eq_zero_of_forall {α : Type} (l : List α) (f : α → Rat)
    (h : ∀ a ∈ l, f a = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]
    exact Rat.add_zero 0

/-- Vanishing of high derivative words: if every monomial of `p` has total
    degree `< a + b`, the `(a, b)` derivative word evaluates to `0` everywhere. -/
theorem eval_dword_eq_zero_of_deg_lt (p : Poly2) (a b : Nat)
    (h : ∀ m ∈ p, m.1 + m.2.1 < a + b) (x y : Rat) :
    eval (dword a b p) x y = 0 := by
  rw [eval_dword]
  apply sum_eq_zero_of_forall
  intro m hm
  have hlt := h m hm
  rcases Nat.lt_or_ge m.1 a with ha | ha
  · rw [fall_eq_zero_of_gt ha]; grind
  · have hb : m.2.1 < b := by omega
    rw [fall_eq_zero_of_gt hb]; grind

/-- The formal derivatives commute. -/
theorem derivX_derivY (p : Poly2) : derivX (derivY p) = derivY (derivX p) := by
  simp only [derivX, derivY, List.map_map]
  apply map_ext_in
  intro m _
  obtain ⟨i, j, c⟩ := m
  simp only [Function.comp_apply, Prod.mk.injEq]
  refine ⟨by (first | omega | trivial), by (first | omega | trivial), ?_⟩
  grind

/-- One more x-derivative after a word. -/
theorem derivX_dword (a b : Nat) (p : Poly2) :
    derivX (dword a b p) = dword (a + 1) b p := by
  simp only [dword, derivX, List.map_map]
  apply map_ext_in
  intro m _
  obtain ⟨i, j, c⟩ := m
  simp only [Function.comp_apply]
  dsimp only [dmono]
  simp only [Prod.mk.injEq]
  refine ⟨by (first | omega | trivial), by (first | omega | trivial), ?_⟩
  rw [fall_succ]; grind

/-- One more y-derivative after a word. -/
theorem derivY_dword (a b : Nat) (p : Poly2) :
    derivY (dword a b p) = dword a (b + 1) p := by
  simp only [dword, derivY, List.map_map]
  apply map_ext_in
  intro m _
  obtain ⟨i, j, c⟩ := m
  simp only [Function.comp_apply]
  dsimp only [dmono]
  simp only [Prod.mk.injEq]
  refine ⟨by (first | omega | trivial), by (first | omega | trivial), ?_⟩
  rw [fall_succ]; grind

/-- A word after one x-derivative. -/
theorem dword_derivX (a b : Nat) (p : Poly2) :
    dword a b (derivX p) = dword (a + 1) b p := by
  simp only [dword, derivX, List.map_map]
  apply map_ext_in
  intro m _
  obtain ⟨i, j, c⟩ := m
  simp only [Function.comp_apply]
  dsimp only [dmono]
  simp only [Prod.mk.injEq]
  refine ⟨by (first | omega | trivial), by (first | omega | trivial), ?_⟩
  rw [fall_succ_shift]; grind

/-- A word after one y-derivative. -/
theorem dword_derivY (a b : Nat) (p : Poly2) :
    dword a b (derivY p) = dword a (b + 1) p := by
  simp only [dword, derivY, List.map_map]
  apply map_ext_in
  intro m _
  obtain ⟨i, j, c⟩ := m
  simp only [Function.comp_apply]
  dsimp only [dmono]
  simp only [Prod.mk.injEq]
  refine ⟨by (first | omega | trivial), by (first | omega | trivial), ?_⟩
  rw [fall_succ_shift]; grind

/-- Composition of derivative words adds the counts. -/
theorem dword_dword (a b c d : Nat) (p : Poly2) :
    dword a b (dword c d p) = dword (a + c) (b + d) p := by
  simp only [dword, List.map_map]
  apply map_ext_in
  intro m _
  obtain ⟨i, j, cc⟩ := m
  simp only [Function.comp_apply]
  dsimp only [dmono]
  simp only [Prod.mk.injEq]
  refine ⟨by (first | omega | trivial), by (first | omega | trivial), ?_⟩
  have h1 : fall i (a + c) = fall i c * fall (i - c) a := by
    have hh := fall_add i c a
    rwa [Nat.add_comm c a] at hh
  have h2 : fall j (b + d) = fall j d * fall (j - d) b := by
    have hh := fall_add j d b
    rwa [Nat.add_comm d b] at hh
  rw [h1, h2]; grind

/-- The Laplacian commutes with derivative words. -/
theorem lap_dword (a b : Nat) (p : Poly2) :
    lap (dword a b p) = dword a b (lap p) := by
  simp only [lap]
  rw [dword_append, derivX_dword, derivX_dword, derivY_dword, derivY_dword,
    dword_derivX, dword_derivX, dword_derivY, dword_derivY]

/-- Coefficient of `x^i y^j`: sum of coefficients of monomials with those exponents. -/
def coeff (p : Poly2) (i j : Nat) : Rat :=
  ((p.filter fun m => decide (m.1 = i ∧ m.2.1 = j)).map fun m => m.2.2).sum

theorem coeff_cons (m : Mono) (p : Poly2) (i j : Nat) :
    coeff (m :: p) i j
      = (if m.1 = i ∧ m.2.1 = j then m.2.2 else 0) + coeff p i j := by
  by_cases h : m.1 = i ∧ m.2.1 = j
  · have hd : (decide (m.1 = i ∧ m.2.1 = j)) = true := by simp [h]
    simp only [coeff, List.filter_cons, hd, if_pos h]
    rw [if_pos trivial, List.map_cons, List.sum_cons]
  · have hd : (decide (m.1 = i ∧ m.2.1 = j)) = false := by simp [h]
    simp only [coeff, List.filter_cons, hd, if_neg h]
    grind

/-- Extraction at the origin: the `(a, b)` derivative word at `(0, 0)` is
    `a! b!` times the coefficient of `x^a y^b`. -/
theorem eval_dword_zero (a b : Nat) (p : Poly2) :
    eval (dword a b p) 0 0 = (fact a * fact b) * coeff p a b := by
  induction p with
  | nil => simp [dword, eval, coeff]
  | cons m p ih =>
    obtain ⟨i, j, c⟩ := m
    rw [dword, List.map_cons, eval]
    simp only [List.map_cons, List.sum_cons]
    have hterm : evalMono (dmono a b (i, j, c)) 0 0
        = (fact a * fact b) * (if i = a ∧ j = b then c else 0) := by
      simp only [evalMono, dmono]
      by_cases h : i = a ∧ j = b
      · obtain ⟨rfl, rfl⟩ := h
        rw [fall_self, fall_self, Nat.sub_self, Nat.sub_self]
        grind
      · rw [if_neg h]
        have hz : c * fall i a * fall j b * (0 : Rat) ^ (i - a) * (0 : Rat) ^ (j - b) = 0 := by
          rcases Nat.lt_trichotomy i a with hi | hi | hi
          · rw [fall_eq_zero_of_gt hi]; grind
          · rcases Nat.lt_trichotomy j b with hj | hj | hj
            · rw [fall_eq_zero_of_gt hj]; grind
            · exact absurd ⟨hi, hj⟩ h
            · have hp : (0 : Rat) ^ (j - b) = 0 := by
                obtain ⟨n, hn⟩ : ∃ n, j - b = n + 1 := ⟨j - b - 1, by omega⟩
                rw [hn]; grind
              rw [hp]; grind
          · have hp : (0 : Rat) ^ (i - a) = 0 := by
              obtain ⟨n, hn⟩ : ∃ n, i - a = n + 1 := ⟨i - a - 1, by omega⟩
              rw [hn]; grind
            rw [hp]; grind
        exact hz.trans (by grind)
    have tail : (List.map (fun m => evalMono m 0 0) (List.map (dmono a b) p)).sum
        = (fact a * fact b) * coeff p a b := by
      rw [List.map_map]
      have h2 := ih
      rw [dword, eval_map] at h2
      rw [← h2]
      apply sum_map_ext_in
      intro m _
      rfl
    rw [hterm, tail, coeff_cons]
    grind

/-- Nonnegativity of a square over `Rat`. -/
theorem sq_nonneg_rat (z : Rat) : 0 ≤ z * z := by
  have htot : z ≤ 0 ∨ 0 ≤ z := Rat.le_total
  rcases htot with h | h
  · have h2 : (0 : Rat) ≤ (-z) * (-z) :=
      Rat.mul_nonneg (by grind) (by grind)
    have e : (-z) * (-z) = z * z := by grind
    rwa [e] at h2
  · exact Rat.mul_nonneg h h

/-- A sum of nonnegative rationals is nonnegative. -/
theorem sum_nonneg_of_forall {l : List Rat} (hl : ∀ a ∈ l, 0 ≤ a) : 0 ≤ l.sum := by
  induction l with
  | nil => grind
  | cons b l ih =>
    rw [List.sum_cons]
    have hb : 0 ≤ b := hl b (by simp)
    have hr := ih (fun x hx => hl x (by simp [hx]))
    grind

/-- A sum of nonnegative rationals that vanishes has every term zero. -/
theorem sum_eq_zero_of_nonneg {l : List Rat} (hl : ∀ a ∈ l, 0 ≤ a)
    (h : l.sum = 0) : ∀ a ∈ l, a = 0 := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons b l ih =>
    intro a ha
    rw [List.sum_cons] at h
    have hb : 0 ≤ b := hl b (by simp)
    have hr : 0 ≤ l.sum := sum_nonneg_of_forall (fun x hx => hl x (by simp [hx]))
    have hb0 : b = 0 := by grind
    have hsum0 : l.sum = 0 := by grind
    simp at ha
    rcases ha with rfl | ha
    · exact hb0
    · exact ih (fun x hx => hl x (by simp [hx])) hsum0 a ha

/-- Cancellation of a nonzero rational factor on the left. -/
theorem cancel_mul_left (u : Rat) (hu : u ≠ 0) {X Y : Rat}
    (h : u * X = u * Y) : X = Y := by
  have h2 : u * (X - Y) = 0 := by grind
  rcases Rat.mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 hu
  · grind

theorem fact_mul_ne_zero (a b : Nat) : fact a * fact b ≠ 0 := by
  intro h
  rcases Rat.mul_eq_zero.mp h with h1 | h1
  · exact fact_ne_zero a h1
  · exact fact_ne_zero b h1

/-- `fact (i + a) = fact i * fall (i + a) a`. -/
theorem fact_add_fall : ∀ (i a : Nat), fact (i + a) = fact i * fall (i + a) a := by
  intro i a
  induction a with
  | zero =>
    show fact i = fact i * 1
    grind
  | succ a ih =>
    have e1 : i + (a + 1) = (i + a) + 1 := by omega
    have e2 : fall (i + a + 1) (a + 1) = ((i + a + 1 : Nat) : Rat) * fall (i + a) a :=
      fall_succ_shift (i + a + 1) a
    rw [e1, fact_succ, ih, e2]
    grind

/-- Maximal x-exponent occurring in `p`. -/
def maxI (p : Poly2) : Nat := p.foldr (fun m acc => max m.1 acc) 0

/-- Maximal y-exponent occurring in `p`. -/
def maxJ (p : Poly2) : Nat := p.foldr (fun m acc => max m.2.1 acc) 0

theorem le_maxI (p : Poly2) (m : Mono) (hm : m ∈ p) : m.1 ≤ maxI p := by
  induction p with
  | nil => simp at hm
  | cons m' p ih =>
    simp only [maxI, List.foldr_cons]
    simp at hm
    rcases hm with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

theorem le_maxJ (p : Poly2) (m : Mono) (hm : m ∈ p) : m.2.1 ≤ maxJ p := by
  induction p with
  | nil => simp at hm
  | cons m' p ih =>
    simp only [maxJ, List.foldr_cons]
    simp at hm
    rcases hm with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

/-- Coefficients above the maximal x-exponent vanish. -/
theorem coeff_eq_zero_of_gt_maxI (p : Poly2) (i j : Nat) (h : maxI p < i) :
    coeff p i j = 0 := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    rw [coeff_cons]
    have hmi : m.1 < i := by
      have h1 := le_maxI (m :: p) m (by simp)
      omega
    have hne : ¬ (m.1 = i ∧ m.2.1 = j) := fun hh => by omega
    rw [if_neg hne]
    have hmax : maxI p ≤ maxI (m :: p) := by
      simp only [maxI, List.foldr_cons]
      exact Nat.le_max_right _ _
    have hlt : maxI p < i := by omega
    rw [ih hlt]
    exact Rat.zero_add 0

/-- Splitting a sum of sums of pointwise sums. -/
theorem sum_map_add {α : Type} (l : List α) (f g : α → Rat) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => grind
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons, ih]
    grind

/-- One-dimensional delta extraction over a range. -/
theorem sum_range_ite_eq (n a : Nat) (v : Rat) (ha : a ≤ n) :
    ((List.range (n + 1)).map fun i => if i = a then v else 0).sum = v := by
  induction n with
  | zero =>
    have : a = 0 := by omega
    subst this
    rw [List.range_one]
    show v + 0 = v
    grind
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.sum_cons]
    rcases Nat.lt_or_ge a (n + 1) with hlt | hge
    · have hne : ¬ (n + 1 = a) := by omega
      rw [if_neg hne]
      have h1 : ((List.range (n + 1)).map fun i => if i = a then v else 0).sum = v :=
        ih (by omega)
      rw [h1]
      grind
    · have haa : a = n + 1 := by omega
      subst haa
      have h1 : ((List.range (n + 1)).map fun i => if i = n + 1 then v else (0 : Rat)).sum = 0 := by
        apply sum_eq_zero_of_forall
        intro i hi
        have hne : ¬ (i = n + 1) := by
          have : i ∈ List.range (n + 1) := hi
          have h2 : i < n + 1 := List.mem_range.mp this
          omega
        rw [if_neg hne]
      rw [h1, if_pos rfl]
      grind

/-- Two-dimensional delta extraction over ranges. -/
theorem sum_range2_ite_eq (I J a b : Nat) (v : Rat) (ha : a ≤ I) (hb : b ≤ J) :
    ((List.range (I + 1)).map fun i =>
      ((List.range (J + 1)).map fun j => if i = a ∧ j = b then v else 0).sum).sum = v := by
  have hinner : ∀ i : Nat,
      ((List.range (J + 1)).map fun j => if i = a ∧ j = b then v else 0).sum
        = (if i = a then v else 0) := by
    intro i
    by_cases hi : i = a
    · have heq : ((List.range (J + 1)).map fun j => if i = a ∧ j = b then v else (0 : Rat)).sum
          = ((List.range (J + 1)).map fun j => if j = b then v else 0).sum := by
        apply sum_map_ext_in
        intro j _
        by_cases hj : j = b
        · rw [if_pos ⟨hi, hj⟩, if_pos hj]
        · rw [if_neg (fun hh => hj hh.2), if_neg hj]
      rw [heq, sum_range_ite_eq J b v hb, if_pos hi]
    · have hz : ((List.range (J + 1)).map fun j => if i = a ∧ j = b then v else (0 : Rat)).sum = 0 := by
        apply sum_eq_zero_of_forall
        intro j _
        rw [if_neg (fun hh => hi hh.1)]
      rw [hz, if_neg hi]
  rw [sum_map_ext_in _ (fun i _ => hinner i)]
  exact sum_range_ite_eq I a v ha

/-- The grouped evaluation formula: a sum that is linear in the monomial
    coefficients equals the double sum of `G` against the coefficient function,
    over any bounds covering the exponents of `p`. -/
theorem sum_linear_coeff (p : Poly2) (G : Nat → Nat → Rat) (I J : Nat)
    (hI : maxI p ≤ I) (hJ : maxJ p ≤ J) :
    (p.map fun m => G m.1 m.2.1 * m.2.2).sum
      = ((List.range (I + 1)).map fun i =>
          ((List.range (J + 1)).map fun j => G i j * coeff p i j).sum).sum := by
  induction p with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm
    apply sum_eq_zero_of_forall
    intro i _
    apply sum_eq_zero_of_forall
    intro j _
    simp [coeff]
  | cons m p ih =>
    have hmI : m.1 ≤ I := Nat.le_trans (le_maxI (m :: p) m (by simp)) hI
    have hmJ : m.2.1 ≤ J := Nat.le_trans (le_maxJ (m :: p) m (by simp)) hJ
    have hpI : maxI p ≤ I := Nat.le_trans (by
      simp only [maxI, List.foldr_cons]; exact Nat.le_max_right _ _) hI
    have hpJ : maxJ p ≤ J := Nat.le_trans (by
      simp only [maxJ, List.foldr_cons]; exact Nat.le_max_right _ _) hJ
    rw [List.map_cons, List.sum_cons, ih hpI hpJ]
    have hsplit : ∀ i : Nat,
        ((List.range (J + 1)).map fun j => G i j * coeff (m :: p) i j).sum
          = ((List.range (J + 1)).map fun j =>
              G i j * (if m.1 = i ∧ m.2.1 = j then m.2.2 else 0)).sum
            + ((List.range (J + 1)).map fun j => G i j * coeff p i j).sum := by
      intro i
      have hpt : ∀ j : Nat, G i j * coeff (m :: p) i j
          = G i j * (if m.1 = i ∧ m.2.1 = j then m.2.2 else 0) + G i j * coeff p i j := by
        intro j
        rw [coeff_cons]
        grind
      rw [← sum_map_add]
      exact sum_map_ext_in _ (fun j _ => hpt j)
    rw [sum_map_ext_in _ (fun i _ => hsplit i), sum_map_add]
    have hdelta : ((List.range (I + 1)).map fun i =>
        ((List.range (J + 1)).map fun j =>
          G i j * (if m.1 = i ∧ m.2.1 = j then m.2.2 else 0)).sum).sum
        = G m.1 m.2.1 * m.2.2 := by
      have hpt : ∀ i : Nat,
          ((List.range (J + 1)).map fun j =>
            G i j * (if m.1 = i ∧ m.2.1 = j then m.2.2 else 0)).sum
            = (if i = m.1 then G m.1 m.2.1 * m.2.2 else 0) := by
        intro i
        by_cases hi : i = m.1
        · subst hi
          have heq : ((List.range (J + 1)).map fun j =>
                G m.1 j * (if m.1 = m.1 ∧ m.2.1 = j then m.2.2 else (0 : Rat))).sum
              = ((List.range (J + 1)).map fun j =>
                  if j = m.2.1 then G m.1 m.2.1 * m.2.2 else 0).sum := by
            apply sum_map_ext_in
            intro j _
            by_cases hj : m.2.1 = j
            · subst hj
              rw [if_pos ⟨rfl, rfl⟩, if_pos rfl]
            · rw [if_neg (fun hh => hj hh.2), if_neg (fun hh => hj hh.symm)]
              grind
          rw [heq, sum_range_ite_eq J m.2.1 (G m.1 m.2.1 * m.2.2) hmJ, if_pos rfl]
        · have hz : ((List.range (J + 1)).map fun j =>
              G i j * (if m.1 = i ∧ m.2.1 = j then m.2.2 else (0 : Rat))).sum = 0 := by
            apply sum_eq_zero_of_forall
            intro j _
            rw [if_neg (fun hh => hi hh.1.symm)]
            grind
          rw [hz, if_neg hi]
      have hpt_rw := sum_map_ext_in (List.range (I + 1)) (fun i _ => hpt i)
      rw [hpt_rw]
      have hfin : ((List.range (I + 1)).map fun i =>
          if i = m.1 then G m.1 m.2.1 * m.2.2 else (0 : Rat)).sum
          = G m.1 m.2.1 * m.2.2 := by
        have hpt2 : ∀ i : Nat, (if i = m.1 then G m.1 m.2.1 * m.2.2 else (0 : Rat))
            = (if i = m.1 then (G m.1 m.2.1 * m.2.2) else 0) := fun i => rfl
        exact sum_range_ite_eq I m.1 (G m.1 m.2.1 * m.2.2) hmI
      exact hfin
    rw [hdelta]

/-- Evaluation of `p` from its coefficient function. -/
theorem eval_eq_grouped (p : Poly2) (x y : Rat) :
    eval p x y
      = ((List.range (maxI p + 1)).map fun i =>
          ((List.range (maxJ p + 1)).map fun j =>
            x ^ i * y ^ j * coeff p i j).sum).sum := by
  have h := sum_linear_coeff p (fun i j => x ^ i * y ^ j) (maxI p) (maxJ p)
    (Nat.le_refl _) (Nat.le_refl _)
  rw [← h]
  apply sum_map_ext_in
  intro m _
  simp only [evalMono]
  grind

/-- If every coefficient of `q` vanishes, every derivative word of `q`
    evaluates to zero everywhere. -/
theorem eval_dword_eq_zero_of_coeff_zero (q : Poly2)
    (h : ∀ i j, coeff q i j = 0) (a b : Nat) (x y : Rat) :
    eval (dword a b q) x y = 0 := by
  rw [eval_dword]
  have h1 : (q.map fun m => m.2.2 * fall m.1 a * fall m.2.1 b
        * x ^ (m.1 - a) * y ^ (m.2.1 - b)).sum
      = (q.map fun m => (fall m.1 a * fall m.2.1 b
          * x ^ (m.1 - a) * y ^ (m.2.1 - b)) * m.2.2).sum := by
    apply sum_map_ext_in
    intro m _
    grind
  rw [h1, sum_linear_coeff q (fun i j => fall i a * fall j b
    * x ^ (i - a) * y ^ (j - b)) (maxI q) (maxJ q) (Nat.le_refl _) (Nat.le_refl _)]
  apply sum_eq_zero_of_forall
  intro i _
  apply sum_eq_zero_of_forall
  intro j _
  rw [h i j]
  grind

/-- Coefficients of a derivative word, from extraction at the origin. -/
theorem coeff_dword (a b : Nat) (q : Poly2) (i j : Nat) :
    coeff (dword a b q) i j
      = fall (i + a) a * fall (j + b) b * coeff q (i + a) (j + b) := by
  have h1 : (fact i * fact j) * coeff (dword a b q) i j
      = (fact (i + a) * fact (j + b)) * coeff q (i + a) (j + b) := by
    have e1 : eval (dword i j (dword a b q)) 0 0
        = (fact i * fact j) * coeff (dword a b q) i j := eval_dword_zero i j _
    have e2 : eval (dword (i + a) (j + b) q) 0 0
        = (fact (i + a) * fact (j + b)) * coeff q (i + a) (j + b) :=
      eval_dword_zero (i + a) (j + b) _
    have e3 : dword i j (dword a b q) = dword (i + a) (j + b) q := dword_dword i j a b q
    rw [e3] at e1
    rw [e1] at e2
    exact e2
  rw [fact_add_fall i a, fact_add_fall j b] at h1
  have h2 : (fact i * fact j) * coeff (dword a b q) i j
      = (fact i * fact j) * (fall (i + a) a * fall (j + b) b * coeff q (i + a) (j + b)) := by
    grind
  exact cancel_mul_left _ (fact_mul_ne_zero i j) h2

/-- `dword 1 0` is the x-derivative. -/
theorem dword_one_zero (q : Poly2) : dword 1 0 q = derivX q := by
  simp only [dword, derivX]
  apply map_ext_in
  intro m _
  obtain ⟨i, j, c⟩ := m
  dsimp only [dmono]
  simp only [Prod.mk.injEq]
  refine ⟨by (first | omega | trivial), by (first | omega | trivial), ?_⟩
  have e1 : fall i 1 = (i : Rat) := by
    show fall i 0 * ((i - 0 : Nat) : Rat) = (i : Rat)
    simp only [fall]
    grind
  have e2 : fall j 0 = 1 := rfl
  rw [e1, e2]
  grind

/-- `dword 0 1` is the y-derivative. -/
theorem dword_zero_one (q : Poly2) : dword 0 1 q = derivY q := by
  simp only [dword, derivY]
  apply map_ext_in
  intro m _
  obtain ⟨i, j, c⟩ := m
  dsimp only [dmono]
  simp only [Prod.mk.injEq]
  refine ⟨by (first | omega | trivial), by (first | omega | trivial), ?_⟩
  have e1 : fall i 0 = 1 := rfl
  have e2 : fall j 1 = (j : Rat) := by
    show fall j 0 * ((j - 0 : Nat) : Rat) = (j : Rat)
    simp only [fall]
    grind
  rw [e1, e2]
  grind

/-- Coefficients of a concatenation. -/
theorem coeff_append (p q : Poly2) (i j : Nat) :
    coeff (p ++ q) i j = coeff p i j + coeff q i j := by
  simp [coeff, List.filter_append, List.map_append, List.sum_append]

/-- Coefficients of the Laplacian, from `coeff_dword`. -/
theorem coeff_lap (q : Poly2) (i j : Nat) :
    coeff (lap q) i j
      = ((i + 2 : Nat) : Rat) * ((i + 1 : Nat) : Rat) * coeff q (i + 2) j
        + ((j + 2 : Nat) : Rat) * ((j + 1 : Nat) : Rat) * coeff q i (j + 2) := by
  have hxx : derivX (derivX q) = dword 2 0 q := by
    rw [← dword_one_zero (derivX q), ← dword_one_zero q, dword_dword]
  have hyy : derivY (derivY q) = dword 0 2 q := by
    rw [← dword_zero_one (derivY q), ← dword_zero_one q, dword_dword]
  simp only [lap]
  rw [coeff_append, hxx, hyy, coeff_dword, coeff_dword]
  have f1 : fall (i + 2) 2 = ((i + 2 : Nat) : Rat) * ((i + 1 : Nat) : Rat) := by
    show fall (i + 2) 1 * ((i + 2 - 1 : Nat) : Rat) = _
    rw [show fall (i + 2) 1 = ((i + 2 : Nat) : Rat) by
      show fall (i + 2) 0 * ((i + 2 - 0 : Nat) : Rat) = _
      simp only [fall]
      grind]
    rw [show i + 2 - 1 = i + 1 from by omega]
  have f2 : fall (j + 2) 2 = ((j + 2 : Nat) : Rat) * ((j + 1 : Nat) : Rat) := by
    show fall (j + 2) 1 * ((j + 2 - 1 : Nat) : Rat) = _
    rw [show fall (j + 2) 1 = ((j + 2 : Nat) : Rat) by
      show fall (j + 2) 0 * ((j + 2 - 0 : Nat) : Rat) = _
      simp only [fall]
      grind]
    rw [show j + 2 - 1 = j + 1 from by omega]
  have e1 : fall (j + 0) 0 = 1 := rfl
  have e2 : fall (i + 0) 0 = 1 := rfl
  rw [f1, f2, e1, e2]
  simp only [Nat.add_zero]
  grind

/-- Cast of a Nat subtraction, under the order hypothesis. -/
theorem cast_sub_rat {m n : Nat} (h : m ≤ n) :
    ((n - m : Nat) : Rat) = (n : Rat) - (m : Rat) := by
  have e : n - m + m = n := by omega
  have e2 : (((n - m) + m : Nat) : Rat) = (n : Rat) := by rw [e]
  have e3 : (((n - m : Nat)) : Rat) + (m : Rat) = (((n - m) + m : Nat) : Rat) := by grind
  rw [← e3] at e2
  grind

/-- Nonnegativity of Nat casts. -/
theorem cast_nonneg_rat (d : Nat) : (0 : Rat) ≤ (d : Rat) := by
  induction d with
  | zero => grind
  | succ d ih =>
    have e : (((d + 1 : Nat)) : Rat) = (d : Rat) + 1 := by grind
    rw [e]
    grind

/-- Monotonicity of Nat casts. -/
theorem cast_le_rat {m n : Nat} (h : m ≤ n) : (m : Rat) ≤ (n : Rat) := by
  obtain ⟨d, hd⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  rw [hd]
  have e : (((m + d : Nat)) : Rat) = (m : Rat) + (d : Rat) := by grind
  rw [e]
  have := cast_nonneg_rat d
  grind

/-- Words over the two directions. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | r + 1 => (words r).flatMap fun w => [true :: w, false :: w]

/-- Derivative word as a fold over a direction list. -/
def dwordW : List Bool → Poly2 → Poly2
  | [], p => p
  | (true :: w), p => derivX (dwordW w p)
  | (false :: w), p => derivY (dwordW w p)

/-- Number of `true` directions in a word. -/
def countT : List Bool → Nat
  | [] => 0
  | (true :: w) => countT w + 1
  | (false :: w) => countT w

/-- Number of `false` directions in a word. -/
def countF : List Bool → Nat
  | [] => 0
  | (true :: w) => countF w
  | (false :: w) => countF w + 1

theorem countT_cons_true (w : List Bool) : countT (true :: w) = countT w + 1 := rfl
theorem countT_cons_false (w : List Bool) : countT (false :: w) = countT w := rfl
theorem countF_cons_true (w : List Bool) : countF (true :: w) = countF w := rfl
theorem countF_cons_false (w : List Bool) : countF (false :: w) = countF w + 1 := rfl

/-- The empty word is the identity. -/
theorem dword_zero_zero (p : Poly2) : dword 0 0 p = p := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    obtain ⟨i, j, c⟩ := m
    simp only [dword, List.map_cons, ih]
    congr 1
    simp only [dmono]
    have e1 : fall i 0 = 1 := rfl
    have e2 : fall j 0 = 1 := rfl
    rw [e1, e2]
    simp only [Prod.mk.injEq]
    refine ⟨by omega, by omega, ?_⟩
    grind

/-- A derivative word is the corresponding `dword` of its direction counts. -/
theorem dwordW_eq_dword (w : List Bool) (p : Poly2) :
    dwordW w p = dword (countT w) (countF w) p := by
  induction w with
  | nil =>
    simp only [dwordW, countT, countF]
    exact (dword_zero_zero p).symm
  | cons b w ih =>
    cases b with
    | true =>
      simp only [dwordW, countT_cons_true, countF_cons_true]
      rw [ih, derivX_dword]
    | false =>
      simp only [dwordW, countT_cons_false, countF_cons_false]
      rw [ih, derivY_dword]

/-- Coefficients of the x-derivative. -/
theorem coeff_derivX (q : Poly2) (i j : Nat) :
    coeff (derivX q) i j = ((i + 1 : Nat) : Rat) * coeff q (i + 1) j := by
  rw [← dword_one_zero q]
  rw [coeff_dword]
  have e1 : fall (i + 1) 1 = ((i + 1 : Nat) : Rat) := by
    show fall (i + 1) 0 * ((i + 1 - 0 : Nat) : Rat) = _
    simp only [fall]
    grind
  have e2 : fall (j + 0) 0 = 1 := rfl
  rw [e1, e2]
  simp only [Nat.add_zero]
  grind

/-- Coefficients of the y-derivative. -/
theorem coeff_derivY (q : Poly2) (i j : Nat) :
    coeff (derivY q) i j = ((j + 1 : Nat) : Rat) * coeff q i (j + 1) := by
  rw [← dword_zero_one q]
  rw [coeff_dword]
  have e1 : fall (i + 0) 0 = 1 := rfl
  have e2 : fall (j + 1) 1 = ((j + 1 : Nat) : Rat) := by
    show fall (j + 1) 0 * ((j + 1 - 0 : Nat) : Rat) = _
    simp only [fall]
    grind
  rw [e1, e2]
  simp only [Nat.add_zero]
  grind

/-- The Laplacian of a derivative word. -/
theorem lap_dwordW (w : List Bool) (p : Poly2) :
    lap (dwordW w p) = dwordW w (lap p) := by
  rw [dwordW_eq_dword, dwordW_eq_dword, lap_dword]

/-- Coefficients of a flattened list of polynomials. -/
theorem coeff_flatten (L : List Poly2) (i j : Nat) :
    coeff L.flatten i j = (L.map fun q => coeff q i j).sum := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    rw [List.flatten_cons, coeff_append, ih, List.map_cons, List.sum_cons]

/-- Coefficients of a flatMap. -/
theorem coeff_flatMap {α : Type} (l : List α) (f : α → Poly2) (i j : Nat) :
    coeff (l.flatMap f) i j = (l.map fun a => coeff (f a) i j).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, coeff_append, ih, List.map_cons, List.sum_cons]

/-- Product of monomials. -/
def monoMul (m n : Mono) : Mono := (m.1 + n.1, m.2.1 + n.2.1, m.2.2 * n.2.2)

/-- Product of polynomials (list form). -/
def mul (p q : Poly2) : Poly2 := p.flatMap fun m => q.map (monoMul m)

theorem monoMul_fst (m n : Mono) : (monoMul m n).1 = m.1 + n.1 := rfl
theorem monoMul_snd_fst (m n : Mono) : (monoMul m n).2.1 = m.2.1 + n.2.1 := rfl
theorem monoMul_snd_snd (m n : Mono) : (monoMul m n).2.2 = m.2.2 * n.2.2 := rfl

/-- Coefficients of a monomial-shifted polynomial. -/
theorem coeff_map_monoMul (m : Mono) (v : Poly2) (i j : Nat) :
    coeff (v.map (monoMul m)) i j
      = if m.1 ≤ i ∧ m.2.1 ≤ j then m.2.2 * coeff v (i - m.1) (j - m.2.1) else 0 := by
  induction v with
  | nil =>
    by_cases h : m.1 ≤ i ∧ m.2.1 ≤ j
    · rw [if_pos h]
      simp [coeff]
    · rw [if_neg h]
      simp [coeff]
  | cons n v ih =>
    rw [List.map_cons, coeff_cons, ih]
    by_cases hcond : m.1 ≤ i ∧ m.2.1 ≤ j
    · rw [if_pos hcond]
      have hhead : (monoMul m n).1 = i ∧ (monoMul m n).2.1 = j
          ↔ (n.1 = i - m.1 ∧ n.2.1 = j - m.2.1) := by
        show (m.1 + n.1 = i ∧ m.2.1 + n.2.1 = j)
          ↔ (n.1 = i - m.1 ∧ n.2.1 = j - m.2.1)
        constructor
        · intro hh
          exact ⟨by omega, by omega⟩
        · intro hh
          exact ⟨by omega, by omega⟩
      by_cases hinner : n.1 = i - m.1 ∧ n.2.1 = j - m.2.1
      · rw [if_pos (hhead.mpr hinner)]
        rw [coeff_cons, if_pos hinner, monoMul_snd_snd]
        grind
      · rw [if_neg (fun hh => hinner (hhead.mp hh))]
        rw [coeff_cons, if_neg hinner, if_pos hcond]
        grind
    · rw [if_neg hcond]
      have hne : ¬ ((monoMul m n).1 = i ∧ (monoMul m n).2.1 = j) := by
        show ¬ (m.1 + n.1 = i ∧ m.2.1 + n.2.1 = j)
        omega
      rw [if_neg hne]
      grind

/-- A range sum is unchanged when all terms above a bound vanish. -/
theorem sum_range_eq_of_forall_zero_above (H : Nat → Rat) (M N : Nat)
    (hMN : M ≤ N) (hz : ∀ a, M < a → a ≤ N → H a = 0) :
    ((List.range (N + 1)).map H).sum = ((List.range (M + 1)).map H).sum := by
  induction N with
  | zero =>
    have : M = 0 := by omega
    subst this
    rfl
  | succ N ih =>
    rcases Nat.lt_or_ge M (N + 1) with hlt | hge
    · rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.sum_cons]
      have hterm : H (N + 1) = 0 := hz (N + 1) hlt (by omega)
      rw [hterm]
      have h2 := ih (by omega) (fun a ha1 ha2 => hz a ha1 (by omega))
      rw [h2]
      grind
    · have hMN2 : M = N + 1 := by omega
      subst hMN2
      rfl

/-- The convolution of two coefficient functions. -/
def Conv (A B : Nat → Nat → Rat) (i j : Nat) : Rat :=
  ((List.range (i + 1)).map fun a =>
    ((List.range (j + 1)).map fun b => A a b * B (i - a) (j - b)).sum).sum

/-- A double sum of the grouped form. -/
def dsum (F : Nat → Nat → Rat) (I J : Nat) : Rat :=
  ((List.range (I + 1)).map fun a =>
    ((List.range (J + 1)).map fun b => F a b).sum).sum

/-- Inner restriction of a double sum. -/
theorem dsum_inner_restrict (F : Nat → Nat → Rat) (I J J₀ : Nat)
    (hJ : J₀ ≤ J) (hz : ∀ a b, J₀ < b → F a b = 0) :
    dsum F I J = dsum F I J₀ := by
  simp only [dsum]
  apply sum_map_ext_in
  intro a _
  have hz' : ∀ b, J₀ < b → b ≤ J → (fun b => F a b) b = 0 :=
    fun b hb1 _ => hz a b hb1
  exact sum_range_eq_of_forall_zero_above (fun b => F a b) J₀ J hJ hz'

/-- Outer restriction of a double sum. -/
theorem dsum_outer_restrict (F : Nat → Nat → Rat) (I I₀ J : Nat)
    (hI : I₀ ≤ I) (hz : ∀ a b, I₀ < a → F a b = 0) :
    dsum F I J = dsum F I₀ J := by
  have hz' : ∀ a, I₀ < a → a ≤ I →
      ((List.range (J + 1)).map fun b => F a b).sum = 0 := by
    intro a ha1 _
    apply sum_eq_zero_of_forall
    intro b _
    exact hz a b ha1
  simp only [dsum]
  exact sum_range_eq_of_forall_zero_above
    (fun a => ((List.range (J + 1)).map fun b => F a b).sum) I₀ I hI hz'

/-- Two double sums with the same support rectangle agree. -/
theorem dsum_eq_of_support (F : Nat → Nat → Rat) (I J I' J' I₀ J₀ : Nat)
    (hI : I₀ ≤ I) (hI' : I₀ ≤ I') (hJ : J₀ ≤ J) (hJ' : J₀ ≤ J')
    (hsupp : ∀ a b, F a b ≠ 0 → a ≤ I₀ ∧ b ≤ J₀) :
    dsum F I J = dsum F I' J' := by
  have hzI : ∀ a b, I₀ < a → F a b = 0 := by
    intro a b ha
    by_cases h : F a b = 0
    · exact h
    · exact absurd (hsupp a b h).1 (by omega)
  have hzJ : ∀ a b, J₀ < b → F a b = 0 := by
    intro a b hb
    by_cases h : F a b = 0
    · exact h
    · exact absurd (hsupp a b h).2 (by omega)
  rw [dsum_inner_restrict F I J J₀ hJ hzJ, dsum_outer_restrict F I I₀ J₀ hI hzI,
    dsum_inner_restrict F I' J' J₀ hJ' hzJ, dsum_outer_restrict F I' I₀ J₀ hI' hzI]

/-- Coefficients above the maximal y-exponent vanish. -/
theorem coeff_eq_zero_of_gt_maxJ (p : Poly2) (i j : Nat) (h : maxJ p < j) :
    coeff p i j = 0 := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    rw [coeff_cons]
    have hmj : m.2.1 < j := by
      have h1 := le_maxJ (m :: p) m (by simp)
      omega
    have hne : ¬ (m.1 = i ∧ m.2.1 = j) := fun hh => by omega
    rw [if_neg hne]
    have hmax : maxJ p ≤ maxJ (m :: p) := by
      simp only [maxJ, List.foldr_cons]
      exact Nat.le_max_right _ _
    have hlt : maxJ p < j := by omega
    rw [ih hlt]
    exact Rat.zero_add 0

/-- Coefficients of a product are the convolution of the coefficients. -/
theorem coeff_mul_conv (u v : Poly2) (i j : Nat) :
    coeff (mul u v) i j = Conv (coeff u) (coeff v) i j := by
  have step1 : coeff (mul u v) i j
      = (u.map fun m => (if m.1 ≤ i ∧ m.2.1 ≤ j
          then m.2.2 * coeff v (i - m.1) (j - m.2.1) else 0)).sum := by
    simp only [mul]
    rw [coeff_flatMap]
    apply sum_map_ext_in
    intro m _
    exact coeff_map_monoMul m v i j
  rw [step1]
  have step2 : (u.map fun m => (if m.1 ≤ i ∧ m.2.1 ≤ j
        then m.2.2 * coeff v (i - m.1) (j - m.2.1) else 0)).sum
      = (u.map fun m => (fun a b => if a ≤ i ∧ b ≤ j
          then coeff v (i - a) (j - b) else 0) m.1 m.2.1 * m.2.2).sum := by
    apply sum_map_ext_in
    intro m _
    by_cases h : m.1 ≤ i ∧ m.2.1 ≤ j
    · show (if m.1 ≤ i ∧ m.2.1 ≤ j then m.2.2 * coeff v (i - m.1) (j - m.2.1)
          else 0)
        = (if m.1 ≤ i ∧ m.2.1 ≤ j then coeff v (i - m.1) (j - m.2.1) else 0)
          * m.2.2
      rw [if_pos h, if_pos h]
      grind
    · show (if m.1 ≤ i ∧ m.2.1 ≤ j then m.2.2 * coeff v (i - m.1) (j - m.2.1)
          else 0)
        = (if m.1 ≤ i ∧ m.2.1 ≤ j then coeff v (i - m.1) (j - m.2.1) else 0)
          * m.2.2
      rw [if_neg h, if_neg h]
      grind
  rw [step2, sum_linear_coeff u (fun a b => if a ≤ i ∧ b ≤ j
    then coeff v (i - a) (j - b) else 0) (maxI u) (maxJ u) (Nat.le_refl _) (Nat.le_refl _)]
  have hsupp : ∀ a b, (if a ≤ i ∧ b ≤ j then coeff v (i - a) (j - b) else 0)
      * coeff u a b ≠ 0 → a ≤ min (maxI u) i ∧ b ≤ min (maxJ u) j := by
    intro a b hne
    have h1 : coeff u a b ≠ 0 := by
      intro hz
      rw [hz] at hne
      grind
    have h2 : (if a ≤ i ∧ b ≤ j then coeff v (i - a) (j - b) else (0 : Rat)) ≠ 0 := by
      intro hz
      rw [hz] at hne
      grind
    have hai : a ≤ i := by
      by_cases hle : a ≤ i
      · exact hle
      · rw [if_neg (fun hh => absurd hh.1 (by omega))] at h2
        exact (h2 rfl).elim
    have hbj : b ≤ j := by
      by_cases hle : b ≤ j
      · exact hle
      · rw [if_neg (fun hh => absurd hh.2 (by omega))] at h2
        exact (h2 rfl).elim
    have haM : a ≤ maxI u := by
      by_cases hle : a ≤ maxI u
      · exact hle
      · exact absurd (coeff_eq_zero_of_gt_maxI u a b (by omega)) h1
    have hbM : b ≤ maxJ u := by
      by_cases hle : b ≤ maxJ u
      · exact hle
      · exact absurd (coeff_eq_zero_of_gt_maxJ u a b (by omega)) h1
    exact ⟨by omega, by omega⟩
  have step3 : ((List.range (maxI u + 1)).map fun a =>
        ((List.range (maxJ u + 1)).map fun b => (if a ≤ i ∧ b ≤ j
          then coeff v (i - a) (j - b) else 0) * coeff u a b).sum).sum
      = ((List.range (i + 1)).map fun a =>
        ((List.range (j + 1)).map fun b => (if a ≤ i ∧ b ≤ j
          then coeff v (i - a) (j - b) else 0) * coeff u a b).sum).sum :=
    dsum_eq_of_support _ (maxI u) (maxJ u) i j (min (maxI u) i) (min (maxJ u) j)
      (by omega) (by omega) (by omega) (by omega) hsupp
  rw [step3]
  show ((List.range (i + 1)).map fun a =>
        ((List.range (j + 1)).map fun b => (if a ≤ i ∧ b ≤ j
          then coeff v (i - a) (j - b) else 0) * coeff u a b).sum).sum
      = ((List.range (i + 1)).map fun a =>
        ((List.range (j + 1)).map fun b =>
          coeff u a b * coeff v (i - a) (j - b)).sum).sum
  apply sum_map_ext_in
  intro a ha
  apply sum_map_ext_in
  intro b hb
  have hai : a ≤ i := by
    have : a ∈ List.range (i + 1) := ha
    have := List.mem_range.mp this
    omega
  have hbj : b ≤ j := by
    have : b ∈ List.range (j + 1) := hb
    have := List.mem_range.mp this
    omega
  rw [if_pos ⟨hai, hbj⟩]
  grind

/-- One-dimensional convolution over a range. -/
def conv1 (F G : Nat → Rat) (n : Nat) : Rat :=
  ((List.range (n + 1)).map fun a => F a * G (n - a)).sum

/-- Reflection of a range sum. -/
theorem sum_range_reflect (F : Nat → Rat) (n : Nat) :
    ((List.range (n + 1)).map F).sum
      = ((List.range (n + 1)).map fun a => F (n - a)).sum := by
  induction n generalizing F with
  | zero =>
    rw [List.range_one]
    simp
  | succ n ih =>
    have hA : ((List.range (n + 2)).map F).sum
        = ((List.range (n + 1)).map F).sum + F (n + 1) := by
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      grind
    have hB : ((List.range (n + 2)).map F).sum
        = F 0 + ((List.range (n + 1)).map fun a => F (a + 1)).sum := by
      have hr : List.range (n + 2) = 0 :: (List.range (n + 1)).map Nat.succ :=
        List.range_succ_eq_map
      rw [hr, List.map_cons, List.sum_cons, List.map_map]
      apply congrArg
      apply sum_map_ext_in
      intro a _
      rfl
    have hR : ((List.range (n + 2)).map fun a => F (n + 1 - a)).sum
        = ((List.range (n + 1)).map fun a => F (n + 1 - a)).sum + F 0 := by
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.sum_cons]
      have e : n + 1 - (n + 1) = 0 := by omega
      rw [e]
      grind
    have hD : ((List.range (n + 1)).map fun a => F (n + 1 - a)).sum
        = ((List.range (n + 1)).map fun a => F (a + 1)).sum := by
      have h1 : ((List.range (n + 1)).map fun a => F (n + 1 - a)).sum
          = ((List.range (n + 1)).map fun a => (fun a => F (a + 1)) (n - a)).sum := by
        apply sum_map_ext_in
        intro a ha
        have ha2 : a ≤ n := by
          have : a ∈ List.range (n + 1) := ha
          have := List.mem_range.mp this
          omega
        have e : n + 1 - a = (n - a) + 1 := by omega
        rw [e]
      rw [h1]
      exact (ih (fun a => F (a + 1))).symm
    rw [hA, hR, hD, ← hA, hB]
    grind

/-- A range-1 sum is a single term. -/
theorem sum_range_one (H : Nat → Rat) :
    ((List.range 1).map H).sum = H 0 := by
  rw [List.range_one]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  grind

/-- Swapping a double sum over ranges. -/
theorem dsum_swap (F : Nat → Nat → Rat) (I J : Nat) :
    ((List.range (I + 1)).map fun a =>
      ((List.range (J + 1)).map fun b => F a b).sum).sum
    = ((List.range (J + 1)).map fun b =>
      ((List.range (I + 1)).map fun a => F a b).sum).sum := by
  induction I with
  | zero =>
    show ((List.range 1).map fun a =>
        ((List.range (J + 1)).map fun b => F a b).sum).sum
      = ((List.range (J + 1)).map fun b =>
        ((List.range 1).map fun a => F a b).sum).sum
    rw [sum_range_one]
    apply sum_map_ext_in
    intro b _
    exact (sum_range_one (fun a => F a b)).symm
  | succ I ih =>
    have hrs : List.range (I + 1 + 1) = List.range (I + 1) ++ [I + 1] :=
      List.range_succ
    have hL : ((List.range (I + 2)).map fun a =>
          ((List.range (J + 1)).map fun b => F a b).sum).sum
        = ((List.range (I + 1)).map fun a =>
          ((List.range (J + 1)).map fun b => F a b).sum).sum
          + ((List.range (J + 1)).map fun b => F (I + 1) b).sum := by
      rw [hrs, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      grind
    have hR : ((List.range (J + 1)).map fun b =>
          ((List.range (I + 2)).map fun a => F a b).sum).sum
        = ((List.range (J + 1)).map fun b =>
          ((List.range (I + 1)).map fun a => F a b).sum).sum
          + ((List.range (J + 1)).map fun b => F (I + 1) b).sum := by
      have hpt : ∀ b : Nat, ((List.range (I + 2)).map fun a => F a b).sum
          = ((List.range (I + 1)).map fun a => F a b).sum + F (I + 1) b := by
        intro b
        rw [hrs, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        grind
      rw [sum_map_ext_in _ (fun b _ => hpt b), sum_map_add]
    rw [hL, hR, ih]

/-- Convolution is commutative. -/
theorem Conv_comm (A B : Nat → Nat → Rat) (i j : Nat) :
    Conv A B i j = Conv B A i j := by
  have step1 : Conv A B i j
      = ((List.range (i + 1)).map fun a =>
          ((List.range (j + 1)).map fun b => A (i - a) b * B a (j - b)).sum).sum := by
    simp only [Conv]
    have h := sum_range_reflect
      (fun a => ((List.range (j + 1)).map fun b => A a b * B (i - a) (j - b)).sum) i
    rw [h]
    apply sum_map_ext_in
    intro a ha
    have hai : a ≤ i := by
      have : a ∈ List.range (i + 1) := ha
      have := List.mem_range.mp this
      omega
    apply sum_map_ext_in
    intro b _
    have e : i - (i - a) = a := by omega
    rw [e]
  have step2 : ((List.range (i + 1)).map fun a =>
        ((List.range (j + 1)).map fun b => A (i - a) b * B a (j - b)).sum).sum
      = Conv B A i j := by
    simp only [Conv]
    apply sum_map_ext_in
    intro a _
    have h := sum_range_reflect (fun b => A (i - a) b * B a (j - b)) j
    rw [h]
    apply sum_map_ext_in
    intro b hb
    have hbj : b ≤ j := by
      have : b ∈ List.range (j + 1) := hb
      have := List.mem_range.mp this
      omega
    have e : j - (j - b) = b := by omega
    rw [e]
    grind
  rw [step1, step2]

/-- Shifting a one-dimensional convolution by two. -/
theorem conv1_shift2 (F G : Nat → Rat) (h0 : F 0 = 0) (h1 : F 1 = 0) (n : Nat) :
    conv1 F G (n + 2) = conv1 (fun a => F (a + 2)) G n := by
  have hr : List.range (n + 3)
      = 0 :: 1 :: (List.range (n + 1)).map (· + 2) := by
    have h1' : List.range (n + 3) = 0 :: (List.range (n + 2)).map Nat.succ :=
      List.range_succ_eq_map
    have h2' : List.range (n + 2) = 0 :: (List.range (n + 1)).map Nat.succ :=
      List.range_succ_eq_map
    rw [h1', h2']
    congr 1
    rw [List.map_cons, List.map_map]
    congr 1
  have hpt : ∀ a : Nat, F (a + 2) * G (n + 2 - (a + 2))
      = F (a + 2) * G (n - a) := by
    intro a
    have e : n + 2 - (a + 2) = n - a := by omega
    rw [e]
  have htail : (((List.range (n + 1)).map (· + 2)).map
        fun a => F a * G (n + 2 - a)).sum
      = ((List.range (n + 1)).map fun a => F (a + 2) * G (n - a)).sum := by
    rw [List.map_map]
    apply sum_map_ext_in
    intro a _
    exact hpt a
  simp only [conv1]
  rw [hr, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, h0, h1,
    htail]
  grind

/-- Shifting a one-dimensional convolution by one. -/
theorem conv1_shift1 (F G : Nat → Rat) (h0 : F 0 = 0) (n : Nat) :
    conv1 F G (n + 1) = conv1 (fun a => F (a + 1)) G n := by
  have hr : List.range (n + 2)
      = 0 :: (List.range (n + 1)).map (· + 1) := by
    have h1' : List.range (n + 2) = 0 :: (List.range (n + 1)).map Nat.succ :=
      List.range_succ_eq_map
    rw [h1']
  have hpt : ∀ a : Nat, F (a + 1) * G (n + 1 - (a + 1))
      = F (a + 1) * G (n - a) := by
    intro a
    have e : n + 1 - (a + 1) = n - a := by omega
    rw [e]
  have htail : (((List.range (n + 1)).map (· + 1)).map
        fun a => F a * G (n + 1 - a)).sum
      = ((List.range (n + 1)).map fun a => F (a + 1) * G (n - a)).sum := by
    rw [List.map_map]
    apply sum_map_ext_in
    intro a _
    exact hpt a
  simp only [conv1]
  rw [hr, List.map_cons, List.sum_cons, h0, htail]
  grind

/-- `range (n + 3)` decomposed for two-step shifts. -/
theorem range_add_two (n : Nat) :
    List.range (n + 3) = 0 :: 1 :: (List.range (n + 1)).map (· + 2) := by
  have h1' : List.range (n + 3) = 0 :: (List.range (n + 2)).map Nat.succ :=
    List.range_succ_eq_map
  have h2' : List.range (n + 2) = 0 :: (List.range (n + 1)).map Nat.succ :=
    List.range_succ_eq_map
  rw [h1', h2']
  congr 1
  rw [List.map_cons, List.map_map]
  congr 1

/-- `range (n + 2)` decomposed for one-step shifts. -/
theorem range_add_one (n : Nat) :
    List.range (n + 2) = 0 :: (List.range (n + 1)).map (· + 1) := by
  have h1' : List.range (n + 2) = 0 :: (List.range (n + 1)).map Nat.succ :=
    List.range_succ_eq_map
  rw [h1']

/-- Pulling a constant factor out of a range sum. -/
theorem sum_map_const_mul {α : Type} (l : List α) (c : Rat) (F : α → Rat) :
    (l.map fun a => c * F a).sum = c * (l.map F).sum := by
  induction l with
  | nil => grind
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    grind

/-- Double sums split pointwise sums. -/
theorem dsum_add (F G : Nat → Nat → Rat) (I J : Nat) :
    dsum (fun a b => F a b + G a b) I J = dsum F I J + dsum G I J := by
  simp only [dsum]
  rw [← sum_map_add]
  apply sum_map_ext_in
  intro a _
  exact sum_map_add _ _ _

/-- Bounded congruence for double sums. -/
theorem dsum_congr (F G : Nat → Nat → Rat) (I J : Nat)
    (h : ∀ a b, a ≤ I → b ≤ J → F a b = G a b) :
    dsum F I J = dsum G I J := by
  simp only [dsum]
  apply sum_map_ext_in
  intro a ha
  have hai : a ≤ I := by
    have : a ∈ List.range (I + 1) := ha
    have := List.mem_range.mp this
    omega
  apply sum_map_ext_in
  intro b hb
  have hbj : b ≤ J := by
    have : b ∈ List.range (J + 1) := hb
    have := List.mem_range.mp this
    omega
  exact h a b hai hbj

/-- Pulling a constant factor out of a double sum. -/
theorem dsum_const_mul (c : Rat) (F : Nat → Nat → Rat) (I J : Nat) :
    dsum (fun a b => c * F a b) I J = c * dsum F I J := by
  simp only [dsum]
  rw [← sum_map_const_mul]
  apply sum_map_ext_in
  intro a _
  exact sum_map_const_mul _ _ _

/-- Two-step shift of a range sum. -/
theorem sum_range_shift2 (F : Nat → Rat) (h0 : F 0 = 0) (h1 : F 1 = 0) (n : Nat) :
    ((List.range (n + 3)).map F).sum
      = ((List.range (n + 1)).map fun b => F (b + 2)).sum := by
  rw [range_add_two, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
    h0, h1, List.map_map]
  have hpt : ∀ a : Nat, (F ∘ (· + 2)) a = F (a + 2) := fun a => rfl
  rw [sum_map_ext_in _ (fun a _ => hpt a)]
  grind

/-- One-step shift of a range sum. -/
theorem sum_range_shift1 (F : Nat → Rat) (h0 : F 0 = 0) (n : Nat) :
    ((List.range (n + 2)).map F).sum
      = ((List.range (n + 1)).map fun b => F (b + 1)).sum := by
  rw [range_add_one, List.map_cons, List.sum_cons, h0, List.map_map]
  have hpt : ∀ a : Nat, (F ∘ (· + 1)) a = F (a + 1) := fun a => rfl
  rw [sum_map_ext_in _ (fun a _ => hpt a)]
  grind

/-- Two-step shift in the first index of a double sum. -/
theorem dsum_shift2_a (F : Nat → Nat → Rat) (I J : Nat)
    (h0 : ∀ b, F 0 b = 0) (h1 : ∀ b, F 1 b = 0) :
    dsum F (I + 2) J = dsum (fun a b => F (a + 2) b) I J := by
  simp only [dsum]
  have h := sum_range_shift2 (fun a => ((List.range (J + 1)).map fun b => F a b).sum)
    (by apply sum_eq_zero_of_forall; intro b _; exact h0 b)
    (by apply sum_eq_zero_of_forall; intro b _; exact h1 b) I
  rw [h]

/-- One-step shift in the first index of a double sum. -/
theorem dsum_shift1_a (F : Nat → Nat → Rat) (I J : Nat)
    (h0 : ∀ b, F 0 b = 0) :
    dsum F (I + 1) J = dsum (fun a b => F (a + 1) b) I J := by
  simp only [dsum]
  have h := sum_range_shift1 (fun a => ((List.range (J + 1)).map fun b => F a b).sum)
    (by apply sum_eq_zero_of_forall; intro b _; exact h0 b) I
  rw [h]

/-- Two-step shift in the second index of a double sum. -/
theorem dsum_shift2_b (F : Nat → Nat → Rat) (I J : Nat)
    (h0 : ∀ a, F a 0 = 0) (h1 : ∀ a, F a 1 = 0) :
    dsum F I (J + 2) = dsum (fun a b => F a (b + 2)) I J := by
  simp only [dsum]
  apply sum_map_ext_in
  intro a _
  exact sum_range_shift2 (fun b => F a b) (h0 a) (h1 a) J

/-- One-step shift in the second index of a double sum. -/
theorem dsum_shift1_b (F : Nat → Nat → Rat) (I J : Nat)
    (h0 : ∀ a, F a 0 = 0) :
    dsum F I (J + 1) = dsum (fun a b => F a (b + 1)) I J := by
  simp only [dsum]
  apply sum_map_ext_in
  intro a _
  exact sum_range_shift1 (fun b => F a b) (h0 a) J

/-- The coefficient-level Laplacian operator. -/
def Phi (C : Nat → Nat → Rat) (i j : Nat) : Rat :=
  ((i + 2 : Nat) : Rat) * ((i + 1 : Nat) : Rat) * C (i + 2) j
    + ((j + 2 : Nat) : Rat) * ((j + 1 : Nat) : Rat) * C i (j + 2)

/-- The coefficient-level x-shift operator. -/
def shiftX (C : Nat → Nat → Rat) (i j : Nat) : Rat :=
  ((i + 1 : Nat) : Rat) * C (i + 1) j

/-- The coefficient-level y-shift operator. -/
def shiftY (C : Nat → Nat → Rat) (i j : Nat) : Rat :=
  ((j + 1 : Nat) : Rat) * C i (j + 1)

/-- The Laplacian on coefficients is `Phi`. -/
theorem coeff_lap_phi (q : Poly2) (i j : Nat) :
    coeff (lap q) i j = Phi (coeff q) i j :=
  coeff_lap q i j

/-- The x-derivative on coefficients is `shiftX`. -/
theorem coeff_derivX_shiftX (q : Poly2) (i j : Nat) :
    coeff (derivX q) i j = shiftX (coeff q) i j :=
  coeff_derivX q i j

/-- The y-derivative on coefficients is `shiftY`. -/
theorem coeff_derivY_shiftY (q : Poly2) (i j : Nat) :
    coeff (derivY q) i j = shiftY (coeff q) i j :=
  coeff_derivY q i j

/-- `Phi` commutes with `shiftX`. -/
theorem Phi_shiftX_comm (C : Nat → Nat → Rat) (i j : Nat) :
    Phi (shiftX C) i j = shiftX (Phi C) i j := by
  show ((i + 2 : Nat) : Rat) * ((i + 1 : Nat) : Rat)
        * (((i + 2 + 1 : Nat) : Rat) * C (i + 2 + 1) j)
      + ((j + 2 : Nat) : Rat) * ((j + 1 : Nat) : Rat)
        * (((i + 1 : Nat) : Rat) * C (i + 1) (j + 2))
    = ((i + 1 : Nat) : Rat) * ((((i + 1 + 2 : Nat) : Rat)
        * ((i + 1 + 1 : Nat) : Rat) * C (i + 1 + 2) j)
      + ((j + 2 : Nat) : Rat) * ((j + 1 : Nat) : Rat) * C (i + 1) (j + 2))
  have e1 : i + 2 + 1 = i + 1 + 2 := by omega
  have e2 : i + 1 + 1 = i + 2 := by omega
  rw [e1, e2]
  grind

/-- `Phi` commutes with `shiftY`. -/
theorem Phi_shiftY_comm (C : Nat → Nat → Rat) (i j : Nat) :
    Phi (shiftY C) i j = shiftY (Phi C) i j := by
  show ((i + 2 : Nat) : Rat) * ((i + 1 : Nat) : Rat)
        * (((j + 1 : Nat) : Rat) * C (i + 2) (j + 1))
      + ((j + 2 : Nat) : Rat) * ((j + 1 : Nat) : Rat)
        * (((j + 2 + 1 : Nat) : Rat) * C i (j + 2 + 1))
    = ((j + 1 : Nat) : Rat) * ((((i + 2 : Nat) : Rat)
        * ((i + 1 : Nat) : Rat) * C (i + 2) (j + 1))
      + ((j + 1 + 2 : Nat) : Rat) * ((j + 1 + 1 : Nat) : Rat) * C i (j + 1 + 2))
  have e1 : j + 2 + 1 = j + 1 + 2 := by omega
  have e2 : j + 1 + 1 = j + 2 := by omega
  rw [e1, e2]
  grind

/-- The second-difference split: for `a ≤ s + 2`,
    `(s+2)(s+1) = a(a-1) + (s+2-a)(s+1-a) + 2a(s+2-a)` in `Rat`,
    with Nat-truncated subtraction. -/
theorem key_split (s a : Nat) (ha : a ≤ s + 2) :
    ((s + 2 : Nat) : Rat) * ((s + 1 : Nat) : Rat)
      = ((a : Nat) : Rat) * ((a - 1 : Nat) : Rat)
        + ((s + 2 - a : Nat) : Rat) * ((s + 1 - a : Nat) : Rat)
        + 2 * ((a : Nat) : Rat) * ((s + 2 - a : Nat) : Rat) := by
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = s + 2 ∨ a = s + 1 ∨ (2 ≤ a ∧ a ≤ s))
    with h | h | h | h | h
  · subst h
    rw [show (0 : Nat) - 1 = 0 from rfl, show s + 2 - 0 = s + 2 from rfl,
      show s + 1 - 0 = s + 1 from rfl]
    have c4 : ((s + 2 : Nat) : Rat) = (s : Rat) + 2 := by grind
    have c5 : ((s + 1 : Nat) : Rat) = (s : Rat) + 1 := by grind
    rw [c4, c5]
    grind
  · subst h
    rw [show (1 : Nat) - 1 = 0 from rfl, show s + 2 - 1 = s + 1 from by omega,
      show s + 1 - 1 = s from by omega]
    have c4 : ((s + 2 : Nat) : Rat) = (s : Rat) + 2 := by grind
    have c5 : ((s + 1 : Nat) : Rat) = (s : Rat) + 1 := by grind
    rw [c4, c5]
    grind
  · rw [show s + 2 - a = 0 from by omega, show s + 1 - a = 0 from by omega,
      show a - 1 = s + 1 from by omega]
    have ca : ((a : Nat) : Rat) = (s : Rat) + 2 := by
      rw [h]
      grind
    have c5 : ((s + 1 : Nat) : Rat) = (s : Rat) + 1 := by grind
    rw [ca, c5]
    grind
  · rw [show s + 2 - a = 1 from by omega, show s + 1 - a = 0 from by omega,
      show a - 1 = s from by omega]
    have ca : ((a : Nat) : Rat) = (s : Rat) + 1 := by
      rw [h]
      grind
    have c4 : ((s + 2 : Nat) : Rat) = (s : Rat) + 2 := by grind
    rw [ca, c4]
    grind
  · have c1 : ((a - 1 : Nat) : Rat) = (a : Rat) - 1 := cast_sub_rat (by omega)
    have c2 : ((s + 2 - a : Nat) : Rat) = ((s + 2 : Nat) : Rat) - (a : Rat) :=
      cast_sub_rat (by omega)
    have c3 : ((s + 1 - a : Nat) : Rat) = ((s + 1 : Nat) : Rat) - (a : Rat) :=
      cast_sub_rat (by omega)
    have c4 : ((s + 2 : Nat) : Rat) = (s : Rat) + 2 := by grind
    have c5 : ((s + 1 : Nat) : Rat) = (s : Rat) + 1 := by grind
    rw [c1, c2, c3, c4, c5]
    grind

/-- Pointwise split of the x-scaled summand. -/
theorem splitX (A B : Nat → Nat → Rat) (i j a b : Nat) (ha : a ≤ i + 2) :
    ((i + 2 : Nat) : Rat) * ((i + 1 : Nat) : Rat) * (A a b * B (i + 2 - a) (j - b))
      = ((a : Nat) : Rat) * ((a - 1 : Nat) : Rat) * (A a b * B (i + 2 - a) (j - b))
        + A a b * (((i + 2 - a : Nat) : Rat) * ((i + 1 - a : Nat) : Rat)
            * B (i + 2 - a) (j - b))
        + 2 * (((a : Nat) : Rat) * A a b
            * (((i + 2 - a : Nat) : Rat) * B (i + 2 - a) (j - b))) := by
  have e : ((i + 2 : Nat) : Rat) * ((i + 1 : Nat) : Rat)
        * (A a b * B (i + 2 - a) (j - b))
      = (((a : Nat) : Rat) * ((a - 1 : Nat) : Rat)
          + ((i + 2 - a : Nat) : Rat) * ((i + 1 - a : Nat) : Rat)
          + 2 * ((a : Nat) : Rat) * ((i + 2 - a : Nat) : Rat))
        * (A a b * B (i + 2 - a) (j - b)) := by
    rw [key_split i a ha]
  rw [e]
  grind

/-- Pointwise split of the y-scaled summand. -/
theorem splitY (A B : Nat → Nat → Rat) (i j a b : Nat) (hb : b ≤ j + 2) :
    ((j + 2 : Nat) : Rat) * ((j + 1 : Nat) : Rat) * (A a b * B (i - a) (j + 2 - b))
      = ((b : Nat) : Rat) * ((b - 1 : Nat) : Rat) * (A a b * B (i - a) (j + 2 - b))
        + A a b * (((j + 2 - b : Nat) : Rat) * ((j + 1 - b : Nat) : Rat)
            * B (i - a) (j + 2 - b))
        + 2 * (((b : Nat) : Rat) * A a b
            * (((j + 2 - b : Nat) : Rat) * B (i - a) (j + 2 - b))) := by
  have e : ((j + 2 : Nat) : Rat) * ((j + 1 : Nat) : Rat)
        * (A a b * B (i - a) (j + 2 - b))
      = (((b : Nat) : Rat) * ((b - 1 : Nat) : Rat)
          + ((j + 2 - b : Nat) : Rat) * ((j + 1 - b : Nat) : Rat)
          + 2 * ((b : Nat) : Rat) * ((j + 2 - b : Nat) : Rat))
        * (A a b * B (i - a) (j + 2 - b)) := by
    rw [key_split j b hb]
  rw [e]
  grind

/-- `Conv` as a `dsum`. -/
theorem Conv_eq_dsum (A B : Nat → Nat → Rat) (s t : Nat) :
    Conv A B s t = dsum (fun a b => A a b * B (s - a) (t - b)) s t := rfl

/-- The Laplacian of a convolution: `Phi (Conv A B)` decomposes into the two
    pure terms and the two mixed shift terms. This is the coefficient-level
    product rule behind the contraction identities of Derivation I. -/
theorem Phi_conv (A B : Nat → Nat → Rat) (i j : Nat) :
    Phi (Conv A B) i j
      = Conv (Phi A) B i j + Conv A (Phi B) i j
        + 2 * Conv (shiftX A) (shiftX B) i j
        + 2 * Conv (shiftY A) (shiftY B) i j := by
  have hX1 : dsum (fun a b => ((a : Nat) : Rat) * ((a - 1 : Nat) : Rat)
        * (A a b * B (i + 2 - a) (j - b))) (i + 2) j
      = dsum (fun a b => ((a + 2 : Nat) : Rat) * ((a + 1 : Nat) : Rat)
          * A (a + 2) b * B (i - a) (j - b)) i j := by
    have hz0 : ∀ b, ((0 : Nat) : Rat) * ((0 - 1 : Nat) : Rat)
        * (A 0 b * B (i + 2 - 0) (j - b)) = 0 := by
      intro b
      grind
    have hz1 : ∀ b, ((1 : Nat) : Rat) * ((1 - 1 : Nat) : Rat)
        * (A 1 b * B (i + 2 - 1) (j - b)) = 0 := by
      intro b
      grind
    rw [dsum_shift2_a (fun a b => ((a : Nat) : Rat) * ((a - 1 : Nat) : Rat)
      * (A a b * B (i + 2 - a) (j - b))) i j hz0 hz1]
    apply dsum_congr
    intro a b _ _
    show ((a + 2 : Nat) : Rat) * (((a + 2) - 1 : Nat) : Rat)
        * (A (a + 2) b * B (i + 2 - (a + 2)) (j - b))
      = ((a + 2 : Nat) : Rat) * ((a + 1 : Nat) : Rat)
        * A (a + 2) b * B (i - a) (j - b)
    rw [show (a + 2) - 1 = a + 1 from by omega,
      show i + 2 - (a + 2) = i - a from by omega]
    grind
  have hX2 : dsum (fun a b => A a b * (((i + 2 - a : Nat) : Rat)
        * ((i + 1 - a : Nat) : Rat) * B (i + 2 - a) (j - b))) (i + 2) j
      = dsum (fun a b => A a b * (((i - a + 2 : Nat) : Rat)
          * ((i - a + 1 : Nat) : Rat) * B (i - a + 2) (j - b))) i j := by
    have hz : ∀ a b, i < a → A a b * (((i + 2 - a : Nat) : Rat)
        * ((i + 1 - a : Nat) : Rat) * B (i + 2 - a) (j - b)) = 0 := by
      intro a b _
      have e : i + 1 - a = 0 := by omega
      rw [e]
      grind
    rw [dsum_outer_restrict (fun a b => A a b * (((i + 2 - a : Nat) : Rat)
      * ((i + 1 - a : Nat) : Rat) * B (i + 2 - a) (j - b))) (i + 2) i j
      (by omega) hz]
    apply dsum_congr
    intro a b ha _
    show A a b * (((i + 2 - a : Nat) : Rat) * ((i + 1 - a : Nat) : Rat)
        * B (i + 2 - a) (j - b))
      = A a b * (((i - a + 2 : Nat) : Rat) * ((i - a + 1 : Nat) : Rat)
        * B (i - a + 2) (j - b))
    rw [show i + 2 - a = i - a + 2 from by omega,
      show i + 1 - a = i - a + 1 from by omega]
  have hX3 : dsum (fun a b => 2 * (((a : Nat) : Rat) * A a b
        * (((i + 2 - a : Nat) : Rat) * B (i + 2 - a) (j - b)))) (i + 2) j
      = 2 * Conv (shiftX A) (shiftX B) i j := by
    have hz0 : ∀ b, 2 * (((0 : Nat) : Rat) * A 0 b
        * (((i + 2 - 0 : Nat) : Rat) * B (i + 2 - 0) (j - b))) = 0 := by
      intro b
      grind
    have step1 : dsum (fun a b => 2 * (((a : Nat) : Rat) * A a b
          * (((i + 2 - a : Nat) : Rat) * B (i + 2 - a) (j - b)))) (i + 2) j
        = dsum (fun a b => 2 * (((a + 1 : Nat) : Rat) * A (a + 1) b
          * (((i + 2 - (a + 1) : Nat) : Rat) * B (i + 2 - (a + 1)) (j - b)))) (i + 1) j :=
      dsum_shift1_a _ (i + 1) j hz0
    have hz : ∀ a b, i < a → 2 * (((a + 1 : Nat) : Rat) * A (a + 1) b
        * (((i + 2 - (a + 1) : Nat) : Rat) * B (i + 2 - (a + 1)) (j - b))) = 0 := by
      intro a b ha
      have e : i + 2 - (a + 1) = 0 := by omega
      rw [e]
      grind
    have step2 : dsum (fun a b => 2 * (((a + 1 : Nat) : Rat) * A (a + 1) b
          * (((i + 2 - (a + 1) : Nat) : Rat) * B (i + 2 - (a + 1)) (j - b)))) (i + 1) j
        = dsum (fun a b => 2 * (((a + 1 : Nat) : Rat) * A (a + 1) b
          * (((i + 2 - (a + 1) : Nat) : Rat) * B (i + 2 - (a + 1)) (j - b)))) i j :=
      dsum_outer_restrict _ (i + 1) i j (by omega) hz
    have step3 : dsum (fun a b => 2 * (((a + 1 : Nat) : Rat) * A (a + 1) b
          * (((i + 2 - (a + 1) : Nat) : Rat) * B (i + 2 - (a + 1)) (j - b)))) i j
        = 2 * Conv (shiftX A) (shiftX B) i j := by
      have e : dsum (fun a b => 2 * (((a + 1 : Nat) : Rat) * A (a + 1) b
            * (((i + 2 - (a + 1) : Nat) : Rat) * B (i + 2 - (a + 1)) (j - b)))) i j
          = dsum (fun a b => 2 * (shiftX A a b * shiftX B (i - a) (j - b))) i j := by
        apply dsum_congr
        intro a b _ _
        show 2 * (((a + 1 : Nat) : Rat) * A (a + 1) b
            * (((i + 2 - (a + 1) : Nat) : Rat) * B (i + 2 - (a + 1)) (j - b)))
          = 2 * ((((a + 1 : Nat) : Rat) * A (a + 1) b)
            * ((((i - a) + 1 : Nat) : Rat) * B ((i - a) + 1) (j - b)))
        rw [show i + 2 - (a + 1) = i - a + 1 from by omega]
      rw [e, dsum_const_mul]
      congr 1
    exact step1.trans (step2.trans step3)
  have hY1 : dsum (fun a b => ((b : Nat) : Rat) * ((b - 1 : Nat) : Rat)
        * (A a b * B (i - a) (j + 2 - b))) i (j + 2)
      = dsum (fun a b => ((b + 2 : Nat) : Rat) * ((b + 1 : Nat) : Rat)
          * A a (b + 2) * B (i - a) (j - b)) i j := by
    have hz0 : ∀ a, ((0 : Nat) : Rat) * ((0 - 1 : Nat) : Rat)
        * (A a 0 * B (i - a) (j + 2 - 0)) = 0 := by
      intro a
      grind
    have hz1 : ∀ a, ((1 : Nat) : Rat) * ((1 - 1 : Nat) : Rat)
        * (A a 1 * B (i - a) (j + 2 - 1)) = 0 := by
      intro a
      grind
    rw [dsum_shift2_b (fun a b => ((b : Nat) : Rat) * ((b - 1 : Nat) : Rat)
      * (A a b * B (i - a) (j + 2 - b))) i j hz0 hz1]
    apply dsum_congr
    intro a b _ _
    show ((b + 2 : Nat) : Rat) * (((b + 2) - 1 : Nat) : Rat)
        * (A a (b + 2) * B (i - a) (j + 2 - (b + 2)))
      = ((b + 2 : Nat) : Rat) * ((b + 1 : Nat) : Rat)
        * A a (b + 2) * B (i - a) (j - b)
    rw [show (b + 2) - 1 = b + 1 from by omega,
      show j + 2 - (b + 2) = j - b from by omega]
    grind
  have hY2 : dsum (fun a b => A a b * (((j + 2 - b : Nat) : Rat)
        * ((j + 1 - b : Nat) : Rat) * B (i - a) (j + 2 - b))) i (j + 2)
      = dsum (fun a b => A a b * (((j - b + 2 : Nat) : Rat)
          * ((j - b + 1 : Nat) : Rat) * B (i - a) (j - b + 2))) i j := by
    have hz : ∀ a b, j < b → A a b * (((j + 2 - b : Nat) : Rat)
        * ((j + 1 - b : Nat) : Rat) * B (i - a) (j + 2 - b)) = 0 := by
      intro a b _
      have e : j + 1 - b = 0 := by omega
      rw [e]
      grind
    rw [dsum_inner_restrict (fun a b => A a b * (((j + 2 - b : Nat) : Rat)
      * ((j + 1 - b : Nat) : Rat) * B (i - a) (j + 2 - b))) i (j + 2) j
      (by omega) hz]
    apply dsum_congr
    intro a b _ hb
    show A a b * (((j + 2 - b : Nat) : Rat) * ((j + 1 - b : Nat) : Rat)
        * B (i - a) (j + 2 - b))
      = A a b * (((j - b + 2 : Nat) : Rat) * ((j - b + 1 : Nat) : Rat)
        * B (i - a) (j - b + 2))
    rw [show j + 2 - b = j - b + 2 from by omega,
      show j + 1 - b = j - b + 1 from by omega]
  have hY3 : dsum (fun a b => 2 * (((b : Nat) : Rat) * A a b
        * (((j + 2 - b : Nat) : Rat) * B (i - a) (j + 2 - b)))) i (j + 2)
      = 2 * Conv (shiftY A) (shiftY B) i j := by
    have hz0 : ∀ a, 2 * (((0 : Nat) : Rat) * A a 0
        * (((j + 2 - 0 : Nat) : Rat) * B (i - a) (j + 2 - 0))) = 0 := by
      intro a
      grind
    have step1 : dsum (fun a b => 2 * (((b : Nat) : Rat) * A a b
          * (((j + 2 - b : Nat) : Rat) * B (i - a) (j + 2 - b)))) i (j + 2)
        = dsum (fun a b => 2 * (((b + 1 : Nat) : Rat) * A a (b + 1)
          * (((j + 2 - (b + 1) : Nat) : Rat) * B (i - a) (j + 2 - (b + 1))))) i (j + 1) :=
      dsum_shift1_b _ i (j + 1) hz0
    have hz : ∀ a b, j < b → 2 * (((b + 1 : Nat) : Rat) * A a (b + 1)
        * (((j + 2 - (b + 1) : Nat) : Rat) * B (i - a) (j + 2 - (b + 1)))) = 0 := by
      intro a b hb
      have e : j + 2 - (b + 1) = 0 := by omega
      rw [e]
      grind
    have step2 : dsum (fun a b => 2 * (((b + 1 : Nat) : Rat) * A a (b + 1)
          * (((j + 2 - (b + 1) : Nat) : Rat) * B (i - a) (j + 2 - (b + 1))))) i (j + 1)
        = dsum (fun a b => 2 * (((b + 1 : Nat) : Rat) * A a (b + 1)
          * (((j + 2 - (b + 1) : Nat) : Rat) * B (i - a) (j + 2 - (b + 1))))) i j :=
      dsum_inner_restrict _ i (j + 1) j (by omega) hz
    have step3 : dsum (fun a b => 2 * (((b + 1 : Nat) : Rat) * A a (b + 1)
          * (((j + 2 - (b + 1) : Nat) : Rat) * B (i - a) (j + 2 - (b + 1))))) i j
        = 2 * Conv (shiftY A) (shiftY B) i j := by
      have e : dsum (fun a b => 2 * (((b + 1 : Nat) : Rat) * A a (b + 1)
            * (((j + 2 - (b + 1) : Nat) : Rat) * B (i - a) (j + 2 - (b + 1))))) i j
          = dsum (fun a b => 2 * (shiftY A a b * shiftY B (i - a) (j - b))) i j := by
        apply dsum_congr
        intro a b _ _
        show 2 * (((b + 1 : Nat) : Rat) * A a (b + 1)
            * (((j + 2 - (b + 1) : Nat) : Rat) * B (i - a) (j + 2 - (b + 1))))
          = 2 * ((((b + 1 : Nat) : Rat) * A a (b + 1))
            * ((((j - b) + 1 : Nat) : Rat) * B (i - a) ((j - b) + 1)))
        rw [show j + 2 - (b + 1) = j - b + 1 from by omega]
      rw [e, dsum_const_mul]
      congr 1
    exact step1.trans (step2.trans step3)
  have hX : ((i + 2 : Nat) : Rat) * ((i + 1 : Nat) : Rat) * Conv A B (i + 2) j
      = dsum (fun a b => ((a + 2 : Nat) : Rat) * ((a + 1 : Nat) : Rat)
            * A (a + 2) b * B (i - a) (j - b)) i j
        + dsum (fun a b => A a b * (((i - a + 2 : Nat) : Rat)
            * ((i - a + 1 : Nat) : Rat) * B (i - a + 2) (j - b))) i j
        + 2 * Conv (shiftX A) (shiftX B) i j := by
    have e1 : ((i + 2 : Nat) : Rat) * ((i + 1 : Nat) : Rat) * Conv A B (i + 2) j
        = dsum (fun a b => ((i + 2 : Nat) : Rat) * ((i + 1 : Nat) : Rat)
            * (A a b * B (i + 2 - a) (j - b))) (i + 2) j := by
      rw [Conv_eq_dsum A B (i + 2) j]
      exact (dsum_const_mul _ _ _ _).symm
    have e2 : dsum (fun a b => ((i + 2 : Nat) : Rat) * ((i + 1 : Nat) : Rat)
          * (A a b * B (i + 2 - a) (j - b))) (i + 2) j
        = dsum (fun a b => ((a : Nat) : Rat) * ((a - 1 : Nat) : Rat)
            * (A a b * B (i + 2 - a) (j - b))) (i + 2) j
          + dsum (fun a b => A a b * (((i + 2 - a : Nat) : Rat)
              * ((i + 1 - a : Nat) : Rat) * B (i + 2 - a) (j - b))) (i + 2) j
          + dsum (fun a b => 2 * (((a : Nat) : Rat) * A a b
              * (((i + 2 - a : Nat) : Rat) * B (i + 2 - a) (j - b)))) (i + 2) j := by
      rw [← dsum_add, ← dsum_add]
      apply dsum_congr
      intro a b ha _
      exact splitX A B i j a b ha
    rw [e1, e2, hX1, hX2, hX3]
  have hY : ((j + 2 : Nat) : Rat) * ((j + 1 : Nat) : Rat) * Conv A B i (j + 2)
      = dsum (fun a b => ((b + 2 : Nat) : Rat) * ((b + 1 : Nat) : Rat)
            * A a (b + 2) * B (i - a) (j - b)) i j
        + dsum (fun a b => A a b * (((j - b + 2 : Nat) : Rat)
            * ((j - b + 1 : Nat) : Rat) * B (i - a) (j - b + 2))) i j
        + 2 * Conv (shiftY A) (shiftY B) i j := by
    have e1 : ((j + 2 : Nat) : Rat) * ((j + 1 : Nat) : Rat) * Conv A B i (j + 2)
        = dsum (fun a b => ((j + 2 : Nat) : Rat) * ((j + 1 : Nat) : Rat)
            * (A a b * B (i - a) (j + 2 - b))) i (j + 2) := by
      rw [Conv_eq_dsum A B i (j + 2)]
      exact (dsum_const_mul _ _ _ _).symm
    have e2 : dsum (fun a b => ((j + 2 : Nat) : Rat) * ((j + 1 : Nat) : Rat)
          * (A a b * B (i - a) (j + 2 - b))) i (j + 2)
        = dsum (fun a b => ((b : Nat) : Rat) * ((b - 1 : Nat) : Rat)
            * (A a b * B (i - a) (j + 2 - b))) i (j + 2)
          + dsum (fun a b => A a b * (((j + 2 - b : Nat) : Rat)
              * ((j + 1 - b : Nat) : Rat) * B (i - a) (j + 2 - b))) i (j + 2)
          + dsum (fun a b => 2 * (((b : Nat) : Rat) * A a b
              * (((j + 2 - b : Nat) : Rat) * B (i - a) (j + 2 - b)))) i (j + 2) := by
      rw [← dsum_add, ← dsum_add]
      apply dsum_congr
      intro a b _ hb
      exact splitY A B i j a b hb
    rw [e1, e2, hY1, hY2, hY3]
  have hConvPhiA : Conv (Phi A) B i j
      = dsum (fun a b => ((a + 2 : Nat) : Rat) * ((a + 1 : Nat) : Rat)
            * A (a + 2) b * B (i - a) (j - b)) i j
        + dsum (fun a b => ((b + 2 : Nat) : Rat) * ((b + 1 : Nat) : Rat)
            * A a (b + 2) * B (i - a) (j - b)) i j := by
    rw [Conv_eq_dsum, ← dsum_add]
    apply dsum_congr
    intro a b _ _
    show Phi A a b * B (i - a) (j - b)
      = ((a + 2 : Nat) : Rat) * ((a + 1 : Nat) : Rat) * A (a + 2) b
          * B (i - a) (j - b)
        + ((b + 2 : Nat) : Rat) * ((b + 1 : Nat) : Rat) * A a (b + 2)
          * B (i - a) (j - b)
    show (((a + 2 : Nat) : Rat) * ((a + 1 : Nat) : Rat) * A (a + 2) b
        + ((b + 2 : Nat) : Rat) * ((b + 1 : Nat) : Rat) * A a (b + 2))
        * B (i - a) (j - b)
      = ((a + 2 : Nat) : Rat) * ((a + 1 : Nat) : Rat) * A (a + 2) b
          * B (i - a) (j - b)
        + ((b + 2 : Nat) : Rat) * ((b + 1 : Nat) : Rat) * A a (b + 2)
          * B (i - a) (j - b)
    grind
  have hConvPhiB : Conv A (Phi B) i j
      = dsum (fun a b => A a b * (((i - a + 2 : Nat) : Rat)
            * ((i - a + 1 : Nat) : Rat) * B (i - a + 2) (j - b))) i j
        + dsum (fun a b => A a b * (((j - b + 2 : Nat) : Rat)
            * ((j - b + 1 : Nat) : Rat) * B (i - a) (j - b + 2))) i j := by
    rw [Conv_eq_dsum, ← dsum_add]
    apply dsum_congr
    intro a b _ _
    show A a b * Phi B (i - a) (j - b)
      = A a b * (((i - a + 2 : Nat) : Rat) * ((i - a + 1 : Nat) : Rat)
          * B (i - a + 2) (j - b))
        + A a b * (((j - b + 2 : Nat) : Rat) * ((j - b + 1 : Nat) : Rat)
          * B (i - a) (j - b + 2))
    show A a b * (((i - a + 2 : Nat) : Rat) * ((i - a + 1 : Nat) : Rat)
          * B (i - a + 2) (j - b)
        + ((j - b + 2 : Nat) : Rat) * ((j - b + 1 : Nat) : Rat)
          * B (i - a) (j - b + 2))
      = A a b * (((i - a + 2 : Nat) : Rat) * ((i - a + 1 : Nat) : Rat)
          * B (i - a + 2) (j - b))
        + A a b * (((j - b + 2 : Nat) : Rat) * ((j - b + 1 : Nat) : Rat)
          * B (i - a) (j - b + 2))
    grind
  have hPhi : Phi (Conv A B) i j
      = ((i + 2 : Nat) : Rat) * ((i + 1 : Nat) : Rat) * Conv A B (i + 2) j
        + ((j + 2 : Nat) : Rat) * ((j + 1 : Nat) : Rat) * Conv A B i (j + 2) := rfl
  rw [hPhi, hX, hY, hConvPhiA, hConvPhiB]
  grind

/-- Scalar multiple of a polynomial (list form). -/
def scale (c : Rat) (p : Poly2) : Poly2 := p.map fun m => (m.1, m.2.1, c * m.2.2)

/-- The x/y derivative word lists behind the contraction forms. -/
def Tlist (r : Nat) (p : Poly2) : Poly2 :=
  (words r).flatMap fun w => mul (dwordW w p) (dwordW w (lap p))

/-- The squared-derivative word lists. -/
def Ulist (r : Nat) (p : Poly2) : Poly2 :=
  (words r).flatMap fun w => mul (dwordW w p) (dwordW w p)

/-- The transposed contraction lists. -/
def Tlist' (r : Nat) (p : Poly2) : Poly2 :=
  (words r).flatMap fun w => mul (dwordW w (lap p)) (dwordW w p)

/-- The Laplacian-side squared lists. -/
def Wlist (r : Nat) (p : Poly2) : Poly2 := Ulist r (lap p)

/-- The reduced fourth-order obstruction list: `24 • T₂ + 6 • U₃ + 17 • W₁`. -/
def Rlist (p : Poly2) : Poly2 :=
  scale 24 (Tlist 2 p) ++ scale 6 (Ulist 3 p) ++ scale 17 (Wlist 1 p)

/-- Evaluation of a scaled polynomial. -/
theorem eval_scale (c : Rat) (q : Poly2) (x y : Rat) :
    eval (scale c q) x y = c * eval q x y := by
  simp only [scale, eval, List.map_map]
  rw [← sum_map_const_mul]
  apply sum_map_ext_in
  intro m _
  show evalMono (m.1, m.2.1, c * m.2.2) x y = c * evalMono m x y
  simp only [evalMono]
  grind

/-- A derivative word of a scaled polynomial. -/
theorem dword_scale (a b : Nat) (c : Rat) (q : Poly2) :
    dword a b (scale c q) = scale c (dword a b q) := by
  simp only [dword, scale]
  rw [List.map_map, List.map_map]
  apply map_ext_in
  intro m _
  obtain ⟨i, j, cc⟩ := m
  show (i - a, j - b, (c * cc) * fall i a * fall j b)
    = (i - a, j - b, c * (cc * fall i a * fall j b))
  simp only [Prod.mk.injEq]
  refine ⟨by (first | omega | trivial), by (first | omega | trivial), ?_⟩
  grind

/-- Coefficients of a scaled polynomial, by extraction. -/
theorem coeff_scale (c : Rat) (q : Poly2) (i j : Nat) :
    coeff (scale c q) i j = c * coeff q i j := by
  have h1 : (fact i * fact j) * coeff (scale c q) i j
      = (fact i * fact j) * (c * coeff q i j) := by
    have e1 : eval (dword i j (scale c q)) 0 0
        = (fact i * fact j) * coeff (scale c q) i j := eval_dword_zero i j _
    have e2 : eval (dword i j q) 0 0
        = (fact i * fact j) * coeff q i j := eval_dword_zero i j _
    rw [dword_scale] at e1
    rw [eval_scale] at e1
    rw [e2] at e1
    rw [← e1]
    grind
  exact cancel_mul_left _ (fact_mul_ne_zero i j) h1

/-- Coefficients of a derivative word, from `coeff_dword`. -/
theorem coeff_dwordW (w : List Bool) (q : Poly2) (i j : Nat) :
    coeff (dwordW w q) i j
      = fall (i + countT w) (countT w) * fall (j + countF w) (countF w)
        * coeff q (i + countT w) (j + countF w) := by
  rw [dwordW_eq_dword]
  exact coeff_dword _ _ _ _ _

/-- Extraction of a derivative word at the origin. -/
theorem extr_dwordW (w : List Bool) (q : Poly2) :
    coeff (dwordW w q) 0 0
      = fact (countT w) * fact (countF w) * coeff q (countT w) (countF w) := by
  have h := coeff_dwordW w q 0 0
  simpa [fall_self] using h

/-- The counts of a word sum to its length. -/
theorem countT_add_countF (w : List Bool) : countT w + countF w = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | true => simp only [countT_cons_true, countF_cons_true, List.length_cons]; omega
    | false => simp only [countT_cons_false, countF_cons_false, List.length_cons]; omega

/-- Words in `words r` have length `r`. -/
theorem words_length {r : Nat} {w : List Bool} (hw : w ∈ words r) : w.length = r := by
  induction r generalizing w with
  | zero =>
    simp only [words] at hw
    simp at hw
    subst hw
    rfl
  | succ r ih =>
    have hdef : words (r + 1)
        = (words r).flatMap fun w => [true :: w, false :: w] := rfl
    rw [hdef, List.mem_flatMap] at hw
    obtain ⟨w', hw', hmem⟩ := hw
    simp at hmem
    rcases hmem with rfl | rfl
    · rw [List.length_cons, ih hw']
    · rw [List.length_cons, ih hw']

/-- Convolution with a zero right factor vanishes. -/
theorem Conv_zero_right (A B : Nat → Nat → Rat) (hB : ∀ i j, B i j = 0) (i j : Nat) :
    Conv A B i j = 0 := by
  simp only [Conv]
  apply sum_eq_zero_of_forall
  intro a _
  apply sum_eq_zero_of_forall
  intro b _
  rw [hB]
  grind

/-- Convolution at the origin. -/
theorem Conv_zero_zero (A B : Nat → Nat → Rat) :
    Conv A B 0 0 = A 0 0 * B 0 0 := by
  simp only [Conv, List.range_one, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  grind

/-- Coefficients of `Tlist`. -/
theorem coeff_Tlist (r : Nat) (p : Poly2) (i j : Nat) :
    coeff (Tlist r p) i j
      = ((words r).map fun w =>
          Conv (coeff (dwordW w p)) (coeff (dwordW w (lap p))) i j).sum := by
  simp only [Tlist]
  rw [coeff_flatMap]
  apply sum_map_ext_in
  intro w _
  exact coeff_mul_conv _ _ _ _

/-- Coefficients of `Ulist`. -/
theorem coeff_Ulist (r : Nat) (p : Poly2) (i j : Nat) :
    coeff (Ulist r p) i j
      = ((words r).map fun w =>
          Conv (coeff (dwordW w p)) (coeff (dwordW w p)) i j).sum := by
  simp only [Ulist]
  rw [coeff_flatMap]
  apply sum_map_ext_in
  intro w _
  exact coeff_mul_conv _ _ _ _

/-- Coefficients of `Tlist'`. -/
theorem coeff_Tlist' (r : Nat) (p : Poly2) (i j : Nat) :
    coeff (Tlist' r p) i j
      = ((words r).map fun w =>
          Conv (coeff (dwordW w (lap p))) (coeff (dwordW w p)) i j).sum := by
  simp only [Tlist']
  rw [coeff_flatMap]
  apply sum_map_ext_in
  intro w _
  exact coeff_mul_conv _ _ _ _

/-- Coefficients of `Wlist`. -/
theorem coeff_Wlist (r : Nat) (p : Poly2) (i j : Nat) :
    coeff (Wlist r p) i j
      = ((words r).map fun w =>
          Conv (coeff (dwordW w (lap p))) (coeff (dwordW w (lap p))) i j).sum :=
  coeff_Ulist r (lap p) i j

/-- Coefficients of the obstruction list. -/
theorem coeff_Rlist (p : Poly2) (i j : Nat) :
    coeff (Rlist p) i j
      = 24 * coeff (Tlist 2 p) i j + 6 * coeff (Ulist 3 p) i j
        + 17 * coeff (Wlist 1 p) i j := by
  simp only [Rlist]
  rw [coeff_append, coeff_append, coeff_scale, coeff_scale, coeff_scale]

/-- The transposed contraction has the same coefficients as `Tlist`. -/
theorem coeff_Tlist'_eq (r : Nat) (p : Poly2) (i j : Nat) :
    coeff (Tlist' r p) i j = coeff (Tlist r p) i j := by
  rw [coeff_Tlist', coeff_Tlist]
  apply sum_map_ext_in
  intro w _
  exact Conv_comm _ _ _ _

/-- Extraction of `Tlist` coefficients at the origin. -/
theorem coeff_Tlist_zero_zero (r : Nat) (p : Poly2) :
    coeff (Tlist r p) 0 0
      = ((words r).map fun w =>
          (fact (countT w) * fact (countF w) * coeff p (countT w) (countF w))
          * (fact (countT w) * fact (countF w)
            * coeff (lap p) (countT w) (countF w))).sum := by
  rw [coeff_Tlist]
  apply sum_map_ext_in
  intro w _
  rw [Conv_zero_zero, extr_dwordW, extr_dwordW]

/-- Extraction of `Ulist` coefficients at the origin. -/
theorem coeff_Ulist_zero_zero (r : Nat) (p : Poly2) :
    coeff (Ulist r p) 0 0
      = ((words r).map fun w =>
          (fact (countT w) * fact (countF w) * coeff p (countT w) (countF w))
          * (fact (countT w) * fact (countF w)
            * coeff p (countT w) (countF w))).sum := by
  rw [coeff_Ulist]
  apply sum_map_ext_in
  intro w _
  rw [Conv_zero_zero, extr_dwordW]

/-- Extraction of `Wlist` coefficients at the origin. -/
theorem coeff_Wlist_zero_zero (r : Nat) (p : Poly2) :
    coeff (Wlist r p) 0 0
      = ((words r).map fun w =>
          (fact (countT w) * fact (countF w)
            * coeff (lap p) (countT w) (countF w))
          * (fact (countT w) * fact (countF w)
            * coeff (lap p) (countT w) (countF w))).sum :=
  coeff_Ulist_zero_zero r (lap p)

/-- The all-false word is in `words`. -/
theorem replicate_false_mem (b : Nat) :
    List.replicate b false ∈ words b := by
  induction b with
  | zero => simp [words]
  | succ b ih =>
    have hdef : words (b + 1)
        = (words b).flatMap fun w => [true :: w, false :: w] := rfl
    rw [hdef, List.mem_flatMap]
    exact ⟨List.replicate b false, ih, by simp [List.replicate_succ]⟩

/-- The word with prescribed direction counts is in `words`. -/
theorem word_counts_mem (a b : Nat) :
    (List.replicate a true) ++ (List.replicate b false) ∈ words (a + b) := by
  induction a with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.zero_add]
    exact replicate_false_mem b
  | succ a ih =>
    have heq : (a + 1) + b = (a + b) + 1 := by omega
    rw [heq]
    have hdef : words ((a + b) + 1)
        = (words (a + b)).flatMap fun w => [true :: w, false :: w] := rfl
    rw [hdef, List.mem_flatMap]
    refine ⟨(List.replicate a true) ++ (List.replicate b false), ih, ?_⟩
    simp [List.replicate_succ]

/-- `countT` over appends. -/
theorem countT_append (l1 l2 : List Bool) :
    countT (l1 ++ l2) = countT l1 + countT l2 := by
  induction l1 with
  | nil =>
    show countT l2 = 0 + countT l2
    exact (Nat.zero_add _).symm
  | cons b l1 ih =>
    cases b with
    | true => simp only [List.cons_append, countT_cons_true, ih]; omega
    | false => simp only [List.cons_append, countT_cons_false, ih]

/-- `countF` over appends. -/
theorem countF_append (l1 l2 : List Bool) :
    countF (l1 ++ l2) = countF l1 + countF l2 := by
  induction l1 with
  | nil =>
    show countF l2 = 0 + countF l2
    exact (Nat.zero_add _).symm
  | cons b l1 ih =>
    cases b with
    | true => simp only [List.cons_append, countF_cons_true, ih]
    | false => simp only [List.cons_append, countF_cons_false, ih]; omega

/-- `countT` of a constant word. -/
theorem countT_replicate_true (a : Nat) :
    countT (List.replicate a true) = a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [List.replicate_succ, countT_cons_true, ih]

/-- `countF` of a constant word. -/
theorem countF_replicate_false (b : Nat) :
    countF (List.replicate b false) = b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [List.replicate_succ, countF_cons_false, ih]

/-- `countT` of a constant false word. -/
theorem countT_replicate_false (b : Nat) :
    countT (List.replicate b false) = 0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [List.replicate_succ, countT_cons_false, ih]

/-- `countF` of a constant true word. -/
theorem countF_replicate_true (a : Nat) :
    countF (List.replicate a true) = 0 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [List.replicate_succ, countF_cons_true, ih]

/-- Counts of the prescribed-count word. -/
theorem counts_word (a b : Nat) :
    countT ((List.replicate a true) ++ (List.replicate b false)) = a
    ∧ countF ((List.replicate a true) ++ (List.replicate b false)) = b := by
  rw [countT_append, countF_append, countT_replicate_true, countT_replicate_false,
    countF_replicate_true, countF_replicate_false]
  omega

/-- Sums over a flatMap split into inner sums. -/
theorem sum_flatMap_map {α β : Type} (l : List α) (f : α → List β) (g : β → Rat) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons]

/-- Coefficients of a word applied to `lap p`. -/
theorem coeff_dwordW_lap (w : List Bool) (p : Poly2) :
    coeff (dwordW w (lap p)) = Phi (coeff (dwordW w p)) := by
  funext a b
  rw [← lap_dwordW]
  exact coeff_lap_phi _ _ _

/-- Coefficients of an x-extended word. -/
theorem coeff_dwordW_cons_true (w : List Bool) (p : Poly2) :
    coeff (dwordW (true :: w) p) = shiftX (coeff (dwordW w p)) := by
  funext a b
  exact coeff_derivX_shiftX _ _ _

/-- Coefficients of a y-extended word. -/
theorem coeff_dwordW_cons_false (w : List Bool) (p : Poly2) :
    coeff (dwordW (false :: w) p) = shiftY (coeff (dwordW w p)) := by
  funext a b
  exact coeff_derivY_shiftY _ _ _

/-- `Phi` of a word-indexed sum of coefficient functions. -/
theorem Phi_sum_map (l : List (List Bool)) (F : List Bool → Nat → Nat → Rat)
    (i j : Nat) :
    Phi (fun i j => (l.map fun w => F w i j).sum) i j
      = (l.map fun w => Phi (F w) i j).sum := by
  show ((i + 2 : Nat) : Rat) * ((i + 1 : Nat) : Rat)
        * ((l.map fun w => F w (i + 2) j).sum)
      + ((j + 2 : Nat) : Rat) * ((j + 1 : Nat) : Rat)
        * ((l.map fun w => F w i (j + 2)).sum)
      = (l.map fun w => Phi (F w) i j).sum
  rw [← sum_map_const_mul, ← sum_map_const_mul, ← sum_map_add]
  apply sum_map_ext_in
  intro w _
  rfl

/-- `Phi` is linear in its function argument (three terms). -/
theorem Phi_linear3 (c1 c2 c3 : Rat) (F1 F2 F3 : Nat → Nat → Rat) (i j : Nat) :
    Phi (fun i j => c1 * F1 i j + c2 * F2 i j + c3 * F3 i j) i j
      = c1 * Phi F1 i j + c2 * Phi F2 i j + c3 * Phi F3 i j := by
  simp only [Phi]
  grind

/-- `Phi` commutes with constant multiples. -/
theorem Phi_const_mul (c : Rat) (F : Nat → Nat → Rat) (i j : Nat) :
    Phi (fun i j => c * F i j) i j = c * Phi F i j := by
  simp only [Phi]
  grind

/-- One-step identity for `Tlist`: `Phi` of the `T` coefficients is the
    `W` coefficients plus twice the next `T` coefficients, under the
    biharmonic hypothesis. -/
theorem Phi_Tlist (r : Nat) (p : Poly2)
    (hBih : ∀ i j, coeff (lap (lap p)) i j = 0) (i j : Nat) :
    Phi (coeff (Tlist r p)) i j
      = coeff (Wlist r p) i j + 2 * coeff (Tlist (r + 1) p) i j := by
  have hC : ∀ w, ∀ a b, coeff (dwordW w (lap (lap p))) a b = 0 := by
    intro w a b
    rw [coeff_dwordW, hBih]
    grind
  have step1 : Phi (coeff (Tlist r p)) i j
      = ((words r).map fun w =>
          Phi (Conv (coeff (dwordW w p)) (coeff (dwordW w (lap p)))) i j).sum := by
    have hfun : coeff (Tlist r p) = fun i j =>
        ((words r).map fun w =>
          Conv (coeff (dwordW w p)) (coeff (dwordW w (lap p))) i j).sum :=
      funext (fun i => funext (fun j => coeff_Tlist r p i j))
    rw [hfun]
    exact Phi_sum_map _ _ _ _
  have step2 : ((words r).map fun w =>
        Phi (Conv (coeff (dwordW w p)) (coeff (dwordW w (lap p)))) i j).sum
      = ((words r).map fun w =>
          Conv (coeff (dwordW w (lap p))) (coeff (dwordW w (lap p))) i j
          + 2 * Conv (coeff (dwordW (true :: w) p))
              (coeff (dwordW (true :: w) (lap p))) i j
          + 2 * Conv (coeff (dwordW (false :: w) p))
              (coeff (dwordW (false :: w) (lap p))) i j).sum := by
    apply sum_map_ext_in
    intro w _
    have e1 : coeff (dwordW w (lap p)) = Phi (coeff (dwordW w p)) :=
      coeff_dwordW_lap w p
    have e2 : coeff (dwordW w (lap (lap p))) = Phi (coeff (dwordW w (lap p))) :=
      coeff_dwordW_lap w (lap p)
    have hzero : Conv (coeff (dwordW w p)) (Phi (coeff (dwordW w (lap p)))) i j
        = 0 := by
      rw [← e2]
      exact Conv_zero_right _ _ (hC w) _ _
    have e3 : shiftX (coeff (dwordW w p)) = coeff (dwordW (true :: w) p) :=
      (coeff_dwordW_cons_true w p).symm
    have e4 : shiftX (coeff (dwordW w (lap p)))
        = coeff (dwordW (true :: w) (lap p)) :=
      (coeff_dwordW_cons_true w (lap p)).symm
    have e5 : shiftY (coeff (dwordW w p)) = coeff (dwordW (false :: w) p) :=
      (coeff_dwordW_cons_false w p).symm
    have e6 : shiftY (coeff (dwordW w (lap p)))
        = coeff (dwordW (false :: w) (lap p)) :=
      (coeff_dwordW_cons_false w (lap p)).symm
    rw [Phi_conv, ← e1, hzero, e3, e4, e5, e6]
    grind
  have step3 : ((words r).map fun w =>
          Conv (coeff (dwordW w (lap p))) (coeff (dwordW w (lap p))) i j
          + 2 * Conv (coeff (dwordW (true :: w) p))
              (coeff (dwordW (true :: w) (lap p))) i j
          + 2 * Conv (coeff (dwordW (false :: w) p))
              (coeff (dwordW (false :: w) (lap p))) i j).sum
      = coeff (Wlist r p) i j + 2 * coeff (Tlist (r + 1) p) i j := by
    have hwords : ((words (r + 1)).map fun w' =>
          Conv (coeff (dwordW w' p)) (coeff (dwordW w' (lap p))) i j).sum
        = ((words r).map fun w =>
            Conv (coeff (dwordW (true :: w) p))
                (coeff (dwordW (true :: w) (lap p))) i j
            + Conv (coeff (dwordW (false :: w) p))
                (coeff (dwordW (false :: w) (lap p))) i j).sum := by
      have hdef : words (r + 1)
          = (words r).flatMap fun w => [true :: w, false :: w] := rfl
      rw [hdef, sum_flatMap_map]
      apply sum_map_ext_in
      intro w _
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      grind
    rw [coeff_Wlist, coeff_Tlist, hwords]
    have hsplit : ∀ w : List Bool,
        (Conv (coeff (dwordW w (lap p))) (coeff (dwordW w (lap p))) i j
          + 2 * Conv (coeff (dwordW (true :: w) p))
              (coeff (dwordW (true :: w) (lap p))) i j
          + 2 * Conv (coeff (dwordW (false :: w) p))
              (coeff (dwordW (false :: w) (lap p))) i j)
        = Conv (coeff (dwordW w (lap p))) (coeff (dwordW w (lap p))) i j
          + (2 * Conv (coeff (dwordW (true :: w) p))
              (coeff (dwordW (true :: w) (lap p))) i j
            + 2 * Conv (coeff (dwordW (false :: w) p))
              (coeff (dwordW (false :: w) (lap p))) i j) := fun w => by grind
    rw [sum_map_ext_in _ (fun w _ => hsplit w), sum_map_add]
    congr 1
    rw [← sum_map_const_mul]
    apply sum_map_ext_in
    intro w _
    grind
  rw [step1, step2, step3]

/-- One-step identity for `Ulist`: `Phi` of the `U` coefficients is twice
    the `T` coefficients plus twice the next `U` coefficients. -/
theorem Phi_Ulist (r : Nat) (p : Poly2) (i j : Nat) :
    Phi (coeff (Ulist r p)) i j
      = 2 * coeff (Tlist r p) i j + 2 * coeff (Ulist (r + 1) p) i j := by
  have step1 : Phi (coeff (Ulist r p)) i j
      = ((words r).map fun w =>
          Phi (Conv (coeff (dwordW w p)) (coeff (dwordW w p))) i j).sum := by
    have hfun : coeff (Ulist r p) = fun i j =>
        ((words r).map fun w =>
          Conv (coeff (dwordW w p)) (coeff (dwordW w p)) i j).sum :=
      funext (fun i => funext (fun j => coeff_Ulist r p i j))
    rw [hfun]
    exact Phi_sum_map _ _ _ _
  have step2 : ((words r).map fun w =>
        Phi (Conv (coeff (dwordW w p)) (coeff (dwordW w p))) i j).sum
      = ((words r).map fun w =>
          2 * Conv (coeff (dwordW w p)) (coeff (dwordW w (lap p))) i j
          + 2 * Conv (coeff (dwordW (true :: w) p)) (coeff (dwordW (true :: w) p)) i j
          + 2 * Conv (coeff (dwordW (false :: w) p))
              (coeff (dwordW (false :: w) p)) i j).sum := by
    apply sum_map_ext_in
    intro w _
    have e1 : coeff (dwordW w (lap p)) = Phi (coeff (dwordW w p)) :=
      coeff_dwordW_lap w p
    have e3 : shiftX (coeff (dwordW w p)) = coeff (dwordW (true :: w) p) :=
      (coeff_dwordW_cons_true w p).symm
    have e5 : shiftY (coeff (dwordW w p)) = coeff (dwordW (false :: w) p) :=
      (coeff_dwordW_cons_false w p).symm
    have hcomm : Conv (Phi (coeff (dwordW w p))) (coeff (dwordW w p)) i j
        = Conv (coeff (dwordW w p)) (coeff (dwordW w (lap p))) i j := by
      rw [← e1]
      exact Conv_comm _ _ _ _
    rw [Phi_conv, hcomm, ← e1, e3, e5]
    grind
  have step3 : ((words r).map fun w =>
          2 * Conv (coeff (dwordW w p)) (coeff (dwordW w (lap p))) i j
          + 2 * Conv (coeff (dwordW (true :: w) p)) (coeff (dwordW (true :: w) p)) i j
          + 2 * Conv (coeff (dwordW (false :: w) p))
              (coeff (dwordW (false :: w) p)) i j).sum
      = 2 * coeff (Tlist r p) i j + 2 * coeff (Ulist (r + 1) p) i j := by
    have hwords : ((words (r + 1)).map fun w' =>
          Conv (coeff (dwordW w' p)) (coeff (dwordW w' p)) i j).sum
        = ((words r).map fun w =>
            Conv (coeff (dwordW (true :: w) p)) (coeff (dwordW (true :: w) p)) i j
            + Conv (coeff (dwordW (false :: w) p))
                (coeff (dwordW (false :: w) p)) i j).sum := by
      have hdef : words (r + 1)
          = (words r).flatMap fun w => [true :: w, false :: w] := rfl
      rw [hdef, sum_flatMap_map]
      apply sum_map_ext_in
      intro w _
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      grind
    rw [coeff_Tlist, coeff_Ulist, hwords]
    have hsplit : ∀ w : List Bool,
        (2 * Conv (coeff (dwordW w p)) (coeff (dwordW w (lap p))) i j
          + 2 * Conv (coeff (dwordW (true :: w) p)) (coeff (dwordW (true :: w) p)) i j
          + 2 * Conv (coeff (dwordW (false :: w) p))
              (coeff (dwordW (false :: w) p)) i j)
        = 2 * Conv (coeff (dwordW w p)) (coeff (dwordW w (lap p))) i j
          + (2 * Conv (coeff (dwordW (true :: w) p)) (coeff (dwordW (true :: w) p)) i j
            + 2 * Conv (coeff (dwordW (false :: w) p))
                (coeff (dwordW (false :: w) p)) i j) := fun w => by grind
    rw [sum_map_ext_in _ (fun w _ => hsplit w)]
    have e1 : ((words r).map fun w =>
          2 * Conv (coeff (dwordW w p)) (coeff (dwordW w (lap p))) i j
          + (2 * Conv (coeff (dwordW (true :: w) p)) (coeff (dwordW (true :: w) p)) i j
            + 2 * Conv (coeff (dwordW (false :: w) p))
                (coeff (dwordW (false :: w) p)) i j)).sum
        = ((words r).map fun w =>
            2 * Conv (coeff (dwordW w p)) (coeff (dwordW w (lap p))) i j).sum
          + ((words r).map fun w =>
            2 * (Conv (coeff (dwordW (true :: w) p)) (coeff (dwordW (true :: w) p)) i j
              + Conv (coeff (dwordW (false :: w) p))
                  (coeff (dwordW (false :: w) p)) i j)).sum := by
      rw [← sum_map_add]
      apply sum_map_ext_in
      intro w _
      grind
    rw [e1, sum_map_const_mul, sum_map_const_mul]
  rw [step1, step2, step3]

/-- One-step identity for `Wlist`, under the biharmonic hypothesis. -/
theorem Phi_Wlist (r : Nat) (p : Poly2)
    (hBih : ∀ i j, coeff (lap (lap p)) i j = 0) (i j : Nat) :
    Phi (coeff (Wlist r p)) i j = 2 * coeff (Wlist (r + 1) p) i j := by
  have h1 : Phi (coeff (Wlist r p)) i j
      = 2 * coeff (Tlist r (lap p)) i j
        + 2 * coeff (Ulist (r + 1) (lap p)) i j :=
    Phi_Ulist r (lap p) i j
  have h2 : coeff (Tlist r (lap p)) i j = 0 := by
    rw [coeff_Tlist]
    apply sum_eq_zero_of_forall
    intro w _
    apply Conv_zero_right
    intro a b
    rw [coeff_dwordW, hBih]
    grind
  rw [h1, h2]
  show 2 * 0 + 2 * coeff (Ulist (r + 1) (lap p)) i j
    = 2 * coeff (Ulist (r + 1) (lap p)) i j
  grind

/-- The `W`-coefficient sequence of the recurrence: `c₀ = 17`,
    `c_{k+1} = c_k + 12 + 3k` (this is `17 + 12k + 3·C(k,2)`). -/
def wcoeff : Nat → Rat
  | 0 => 17
  | (k + 1) => wcoeff k + 12 + 3 * (k : Rat)

theorem wcoeff_succ (k : Nat) :
    wcoeff (k + 1) = wcoeff k + 12 + 3 * (k : Rat) := rfl

theorem wcoeff_ge (k : Nat) : (17 : Rat) ≤ wcoeff k := by
  induction k with
  | zero =>
    show (17 : Rat) ≤ 17
    grind
  | succ k ih =>
    rw [wcoeff_succ]
    have h2 := cast_nonneg_rat k
    grind

/-- Powers of two as a scalar sequence. -/
def twopow : Nat → Rat
  | 0 => 1
  | (k + 1) => twopow k * 2

theorem twopow_succ (k : Nat) : twopow (k + 1) = twopow k * 2 := rfl

theorem twopow_ne_zero (k : Nat) : twopow k ≠ 0 := by
  induction k with
  | zero =>
    have h : twopow 0 = 1 := rfl
    rw [h]
    exact by decide
  | succ k ih =>
    rw [twopow_succ]
    intro hcon
    rcases Rat.mul_eq_zero.mp hcon with h1 | h1
    · exact ih h1
    · exact absurd h1 (by decide)

/-- The `k`-th normalized Laplacian of the obstruction, as a combination of
    the contraction coefficient functions. -/
def PsiC (k : Nat) (p : Poly2) (i j : Nat) : Rat :=
  (24 + 6 * (k : Rat)) * coeff (Tlist (k + 2) p) i j
    + 6 * coeff (Ulist (k + 3) p) i j
    + wcoeff k * coeff (Wlist (k + 1) p) i j

/-- At `k = 0` the combination is the obstruction list itself. -/
theorem PsiC_zero (p : Poly2) (i j : Nat) :
    PsiC 0 p i j = coeff (Rlist p) i j := by
  rw [coeff_Rlist]
  show (24 + 6 * ((0 : Nat) : Rat)) * coeff (Tlist (0 + 2) p) i j
      + 6 * coeff (Ulist (0 + 3) p) i j
      + wcoeff 0 * coeff (Wlist (0 + 1) p) i j
    = 24 * coeff (Tlist 2 p) i j + 6 * coeff (Ulist 3 p) i j
      + 17 * coeff (Wlist 1 p) i j
  rw [show (0 : Nat) + 2 = 2 from rfl, show (0 : Nat) + 3 = 3 from rfl,
    show (0 : Nat) + 1 = 1 from rfl, show wcoeff 0 = 17 from rfl]
  grind

/-- The recurrence step: `Phi` of the `k`-th combination is twice the
    `(k+1)`-th, under the biharmonic hypothesis. -/
theorem Phi_PsiC (k : Nat) (p : Poly2)
    (hBih : ∀ i j, coeff (lap (lap p)) i j = 0) (i j : Nat) :
    Phi (PsiC k p) i j = 2 * PsiC (k + 1) p i j := by
  have hw : wcoeff (k + 1) = wcoeff k + 12 + 3 * (k : Rat) := wcoeff_succ k
  have ck : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
  show Phi (fun i j => (24 + 6 * (k : Rat)) * coeff (Tlist (k + 2) p) i j
      + 6 * coeff (Ulist (k + 3) p) i j
      + wcoeff k * coeff (Wlist (k + 1) p) i j) i j
    = 2 * PsiC (k + 1) p i j
  have e := Phi_linear3 (24 + 6 * (k : Rat)) 6 (wcoeff k)
    (coeff (Tlist (k + 2) p)) (coeff (Ulist (k + 3) p))
    (coeff (Wlist (k + 1) p)) i j
  rw [e, Phi_Tlist _ _ hBih, Phi_Ulist, Phi_Wlist _ _ hBih]
  show (24 + 6 * (k : Rat)) * (coeff (Wlist (k + 2) p) i j
        + 2 * coeff (Tlist (k + 2 + 1) p) i j)
      + 6 * (2 * coeff (Tlist (k + 3) p) i j
        + 2 * coeff (Ulist (k + 3 + 1) p) i j)
      + wcoeff k * (2 * coeff (Wlist (k + 1 + 1) p) i j)
    = 2 * ((24 + 6 * ((k + 1 : Nat) : Rat)) * coeff (Tlist (k + 1 + 2) p) i j
      + 6 * coeff (Ulist (k + 1 + 3) p) i j
      + wcoeff (k + 1) * coeff (Wlist (k + 1 + 1) p) i j)
  rw [show k + 2 + 1 = k + 3 from by omega, show k + 3 + 1 = k + 4 from by omega,
    show k + 1 + 1 = k + 2 from by omega, show k + 1 + 2 = k + 3 from by omega,
    show k + 1 + 3 = k + 4 from by omega, ck, hw]
  grind

/-- Iterated list Laplacian. -/
def lapIter : Nat → Poly2 → Poly2
  | 0, q => q
  | (k + 1), q => lap (lapIter k q)

/-- Iterates of a coefficientwise-zero list stay coefficientwise zero. -/
theorem lapIter_coeff_zero (q : Poly2) (h : ∀ i j, coeff q i j = 0) (k : Nat) :
    ∀ i j, coeff (lapIter k q) i j = 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro i j
    show coeff (lap (lapIter k q)) i j = 0
    rw [coeff_lap_phi]
    show ((i + 2 : Nat) : Rat) * ((i + 1 : Nat) : Rat)
        * coeff (lapIter k q) (i + 2) j
      + ((j + 2 : Nat) : Rat) * ((j + 1 : Nat) : Rat)
        * coeff (lapIter k q) i (j + 2) = 0
    rw [ih, ih]
    grind

/-- The iterated Laplacian of the obstruction list is the `PsiC`
    combination, scaled by `2^k`. -/
theorem iter_PsiC (p : Poly2)
    (hBih : ∀ i j, coeff (lap (lap p)) i j = 0) (k : Nat) :
    ∀ i j, coeff (lapIter k (Rlist p)) i j = twopow k * PsiC k p i j := by
  induction k with
  | zero =>
    intro i j
    show coeff (Rlist p) i j = twopow 0 * PsiC 0 p i j
    rw [PsiC_zero]
    have h : twopow 0 = 1 := rfl
    rw [h]
    grind
  | succ k ih =>
    intro i j
    show coeff (lap (lapIter k (Rlist p))) i j = twopow (k + 1) * PsiC (k + 1) p i j
    rw [coeff_lap_phi]
    have hfun : coeff (lapIter k (Rlist p))
        = fun i j => twopow k * PsiC k p i j :=
      funext (fun i => funext (fun j => ih i j))
    rw [hfun, Phi_const_mul, Phi_PsiC _ _ hBih, twopow_succ]
    grind

/-- Vanishing of the obstruction combination at every level. -/
theorem PsiC_eq_zero (p : Poly2)
    (hBih : ∀ i j, coeff (lap (lap p)) i j = 0)
    (hR : ∀ i j, coeff (Rlist p) i j = 0) (k : Nat) :
    ∀ i j, PsiC k p i j = 0 := by
  intro i j
  have h2 := lapIter_coeff_zero (Rlist p) hR k i j
  rw [iter_PsiC p hBih k i j] at h2
  rcases Rat.mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 (twopow_ne_zero k)
  · exact h3

/-- The `PsiC` combination, unfolded. -/
theorem PsiC_eq (k : Nat) (p : Poly2) (i j : Nat) :
    PsiC k p i j
      = (24 + 6 * (k : Rat)) * coeff (Tlist (k + 2) p) i j
        + 6 * coeff (Ulist (k + 3) p) i j
        + wcoeff k * coeff (Wlist (k + 1) p) i j := rfl

/-- If the `Ulist` extraction at the origin vanishes at total degree
    `a + b`, the coefficient `coeff p a b` vanishes. -/
theorem coeff_eq_zero_of_Ulist_zero (p : Poly2) (a b : Nat)
    (hU : coeff (Ulist (a + b) p) 0 0 = 0) : coeff p a b = 0 := by
  rw [coeff_Ulist_zero_zero] at hU
  have hnonneg : ∀ x ∈ (words (a + b)).map (fun w =>
      (fact (countT w) * fact (countF w) * coeff p (countT w) (countF w))
      * (fact (countT w) * fact (countF w) * coeff p (countT w) (countF w))),
      0 ≤ x := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    exact sq_nonneg_rat _
  have hw := word_counts_mem a b
  have hcounts := counts_word a b
  have hmem : (fact (countT ((List.replicate a true) ++ (List.replicate b false)))
        * fact (countF ((List.replicate a true) ++ (List.replicate b false)))
        * coeff p (countT ((List.replicate a true) ++ (List.replicate b false)))
          (countF ((List.replicate a true) ++ (List.replicate b false))))
      * (fact (countT ((List.replicate a true) ++ (List.replicate b false)))
        * fact (countF ((List.replicate a true) ++ (List.replicate b false)))
        * coeff p (countT ((List.replicate a true) ++ (List.replicate b false)))
          (countF ((List.replicate a true) ++ (List.replicate b false))))
      ∈ (words (a + b)).map (fun w =>
        (fact (countT w) * fact (countF w) * coeff p (countT w) (countF w))
        * (fact (countT w) * fact (countF w) * coeff p (countT w) (countF w))) := by
    rw [List.mem_map]
    exact ⟨(List.replicate a true) ++ (List.replicate b false), hw, rfl⟩
  have hzero := sum_eq_zero_of_nonneg hnonneg hU _ hmem
  rw [hcounts.1, hcounts.2] at hzero
  rcases Rat.mul_eq_zero.mp hzero with h4 | h4
  · rcases Rat.mul_eq_zero.mp h4 with h5 | h5
    · rcases Rat.mul_eq_zero.mp h5 with h6 | h6
      · exact absurd h6 (fact_ne_zero a)
      · exact absurd h6 (fact_ne_zero b)
    · exact h5
  · rcases Rat.mul_eq_zero.mp h4 with h5 | h5
    · rcases Rat.mul_eq_zero.mp h5 with h6 | h6
      · exact absurd h6 (fact_ne_zero a)
      · exact absurd h6 (fact_ne_zero b)
    · exact h5

/-- Top-slice vanishing: under the degree bound, the biharmonic
    hypothesis, and the vanishing of the obstruction list, the top
    homogeneous slice of `p` vanishes. -/
theorem top_slice_zero (p : Poly2) (N : Nat) (hN3 : 3 ≤ N)
    (hdeg : ∀ i j, N < i + j → coeff p i j = 0)
    (hBih : ∀ i j, coeff (lap (lap p)) i j = 0)
    (hR : ∀ i j, coeff (Rlist p) i j = 0) :
    ∀ a, a ≤ N → coeff p a (N - a) = 0 := by
  have hPsi := PsiC_eq_zero p hBih hR (N - 3) 0 0
  rw [PsiC_eq] at hPsi
  rw [show N - 3 + 2 = N - 1 from by omega, show N - 3 + 3 = N from by omega,
    show N - 3 + 1 = N - 2 from by omega] at hPsi
  have hT : coeff (Tlist (N - 1) p) 0 0 = 0 := by
    rw [coeff_Tlist_zero_zero]
    apply sum_eq_zero_of_forall
    intro w hw
    have hlen : countT w + countF w = N - 1 := by
      rw [countT_add_countF, words_length hw]
    have hlap : coeff (lap p) (countT w) (countF w) = 0 := by
      have e : coeff (lap p) (countT w) (countF w)
          = Phi (coeff p) (countT w) (countF w) := coeff_lap_phi _ _ _
      rw [e]
      show ((countT w + 2 : Nat) : Rat) * ((countT w + 1 : Nat) : Rat)
          * coeff p (countT w + 2) (countF w)
        + ((countF w + 2 : Nat) : Rat) * ((countF w + 1 : Nat) : Rat)
          * coeff p (countT w) (countF w + 2) = 0
      rw [hdeg _ _ (by omega), hdeg _ _ (by omega)]
      grind
    rw [hlap]
    grind
  have hU : 0 ≤ coeff (Ulist N p) 0 0 := by
    rw [coeff_Ulist_zero_zero]
    apply sum_nonneg_of_forall
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    exact sq_nonneg_rat _
  have hW : 0 ≤ coeff (Wlist (N - 2) p) 0 0 := by
    rw [coeff_Wlist_zero_zero]
    apply sum_nonneg_of_forall
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    exact sq_nonneg_rat _
  have hU0 : coeff (Ulist N p) 0 0 = 0 := by
    rw [hT] at hPsi
    have h1 : (0 : Rat) ≤ 6 * coeff (Ulist N p) 0 0 :=
      Rat.mul_nonneg (by grind) hU
    have h2 : (0 : Rat) ≤ wcoeff (N - 3) * coeff (Wlist (N - 2) p) 0 0 :=
      Rat.mul_nonneg (by
        have := wcoeff_ge (N - 3)
        grind) hW
    have h3 : 6 * coeff (Ulist N p) 0 0 = 0 := by grind
    grind
  intro a ha
  have hUN : coeff (Ulist (a + (N - a)) p) 0 0 = 0 := by
    rw [show a + (N - a) = N from by omega]
    exact hU0
  exact coeff_eq_zero_of_Ulist_zero p a (N - a) hUN

/-- Polynomial rigidity, by descent on the degree bound: a polynomial
    list whose Laplacian is biharmonic and whose obstruction list
    vanishes has no coefficients in total degree `≥ 3`. -/
theorem polynomial_rigidity_aux (p : Poly2) : ∀ (k N : Nat), N ≤ k →
    (∀ i j, N < i + j → coeff p i j = 0) →
    (∀ i j, coeff (lap (lap p)) i j = 0) →
    (∀ i j, coeff (Rlist p) i j = 0) →
    ∀ i j, 3 ≤ i + j → coeff p i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro N hN hdeg _ _ i j hij
    exact hdeg i j (by omega)
  | succ k ih =>
    intro N hN hdeg hBih hR i j hij
    by_cases hN3 : N < 3
    · exact hdeg i j (by omega)
    · have htop := top_slice_zero p N (by omega) hdeg hBih hR
      have hdeg' : ∀ i' j', (N - 1) < i' + j' → coeff p i' j' = 0 := by
        intro i' j' h'
        by_cases hcase : N < i' + j'
        · exact hdeg i' j' hcase
        · have hi' : i' ≤ N := by omega
          have hj' : j' = N - i' := by omega
          rw [hj']
          exact htop i' hi'
      exact ih (N - 1) (by omega) hdeg' hBih hR i j hij

/-- Polynomial rigidity (Derivation I), formal-hypothesis form. -/
theorem polynomial_rigidity (p : Poly2) (N : Nat)
    (hdeg : ∀ i j, N < i + j → coeff p i j = 0)
    (hBih : ∀ i j, coeff (lap (lap p)) i j = 0)
    (hR : ∀ i j, coeff (Rlist p) i j = 0) :
    ∀ i j, 3 ≤ i + j → coeff p i j = 0 :=
  polynomial_rigidity_aux p N N (Nat.le_refl N) hdeg hBih hR

/-- Harmonic rigidity: a harmonic polynomial list whose obstruction
    list vanishes has no coefficients in total degree `≥ 3`. -/
theorem harmonic_rigidity (p : Poly2)
    (hHarm : ∀ i j, coeff (lap p) i j = 0)
    (hR : ∀ i j, coeff (Rlist p) i j = 0) :
    ∀ i j, 3 ≤ i + j → coeff p i j = 0 := by
  have hBih : ∀ i j, coeff (lap (lap p)) i j = 0 := by
    intro i j
    rw [coeff_lap_phi]
    show ((i + 2 : Nat) : Rat) * ((i + 1 : Nat) : Rat) * coeff (lap p) (i + 2) j
      + ((j + 2 : Nat) : Rat) * ((j + 1 : Nat) : Rat) * coeff (lap p) i (j + 2)
      = 0
    rw [hHarm, hHarm]
    grind
  intro i j hij
  have hT : ∀ r a b, coeff (Tlist r p) a b = 0 := by
    intro r a b
    rw [coeff_Tlist]
    apply sum_eq_zero_of_forall
    intro w _
    apply Conv_zero_right
    intro a' b'
    rw [coeff_dwordW, hHarm]
    grind
  have hW : ∀ r a b, coeff (Wlist r p) a b = 0 := by
    intro r a b
    rw [coeff_Wlist]
    apply sum_eq_zero_of_forall
    intro w _
    apply Conv_zero_right
    intro a' b'
    rw [coeff_dwordW, hHarm]
    grind
  have hPsi := PsiC_eq_zero p hBih hR (i + j - 3) 0 0
  rw [PsiC_eq] at hPsi
  rw [hT, hW] at hPsi
  have e3 : i + j - 3 + 3 = i + j := by omega
  rw [e3] at hPsi
  have hU : coeff (Ulist (i + j) p) 0 0 = 0 := by grind
  exact coeff_eq_zero_of_Ulist_zero p i j hU

/-- Polynomial-Laplacian rigidity (the stronger corollary of
    Derivation I): if `Δp` has finite coefficient support, `Δ²p`
    vanishes coefficientwise, and the obstruction list vanishes, then
    `p` has no coefficients in total degree `≥ 3`. -/
theorem laplacian_polynomial_rigidity (p : Poly2) (M : Nat)
    (hdegQ : ∀ i j, M < i + j → coeff (lap p) i j = 0)
    (hBih : ∀ i j, coeff (lap (lap p)) i j = 0)
    (hR : ∀ i j, coeff (Rlist p) i j = 0) :
    ∀ i j, 3 ≤ i + j → coeff p i j = 0 := by
  have hdegp : ∀ i j, (M + 2) < i + j → coeff p i j = 0 := by
    intro i j hij
    have hPsi := PsiC_eq_zero p hBih hR (i + j - 3) 0 0
    rw [PsiC_eq] at hPsi
    have hT : coeff (Tlist (i + j - 3 + 2) p) 0 0 = 0 := by
      rw [coeff_Tlist_zero_zero]
      apply sum_eq_zero_of_forall
      intro w hw
      have hlen : countT w + countF w = i + j - 3 + 2 := by
        rw [countT_add_countF, words_length hw]
      have hlap : coeff (lap p) (countT w) (countF w) = 0 :=
        hdegQ _ _ (by omega)
      rw [hlap]
      grind
    have hW : coeff (Wlist (i + j - 3 + 1) p) 0 0 = 0 := by
      rw [coeff_Wlist_zero_zero]
      apply sum_eq_zero_of_forall
      intro w hw
      have hlen : countT w + countF w = i + j - 3 + 1 := by
        rw [countT_add_countF, words_length hw]
      have hlap : coeff (lap p) (countT w) (countF w) = 0 :=
        hdegQ _ _ (by omega)
      rw [hlap]
      grind
    rw [hT, hW] at hPsi
    have e3 : i + j - 3 + 3 = i + j := by omega
    rw [e3] at hPsi
    have hU : coeff (Ulist (i + j) p) 0 0 = 0 := by grind
    exact coeff_eq_zero_of_Ulist_zero p i j hU
  exact polynomial_rigidity p (M + 2) hdegp hBih hR

end ANA301.MultidimRigidity
