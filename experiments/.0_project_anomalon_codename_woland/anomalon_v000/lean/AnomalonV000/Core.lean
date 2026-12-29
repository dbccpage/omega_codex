import Init

set_option autoImplicit false

/-!
# AnomalonV000.Core

AuthorityEffect: None.
Terms: pure Lean core (`Init` only). Zero Mathlib, zero `sorry`, zero `admit`,
zero custom axioms, zero `native_decide`, zero `unsafe`.

Shared finite substrate replacing duplicated helper definitions from pass 1:
- `BitSet n := Fin n → Bool` with extensionality, Boolean algebra, cardinality,
  additive weight, and complete enumeration `allSubsets n`.
- Generic extremal-element lemma `exists_extremal_list` (replaces copy-pasted
  `exists_max_card` and `exists_min_card`).
- `QFrac`: exact cross-multiplied rationals with decidable order and field ops.
- Generic Galois polarity (`F308`, `F421`) for arbitrary `V : X → T → Prop`.
- Generic executable finite least fixed point `lfpFin` proved monotone,
  stabilizing in at most `n` steps, least among closed sets, and monotone in
  the operator. Powers `F313`, `F322`, `F353`, `F367`, and `F451`.
-/

namespace AnomalonV000.Core

/-! ## 1. Finite Boolean subsets (`BitSet n`) -/

abbrev BitSet (n : Nat) := Fin n → Bool

namespace BitSet

def empty {n : Nat} : BitSet n := fun _ => false
def univ {n : Nat} : BitSet n := fun _ => true
def singleton {n : Nat} (i : Fin n) : BitSet n := fun j => decide (j = i)
def insert {n : Nat} (i : Fin n) (A : BitSet n) : BitSet n := fun j => decide (j = i) || A j
def union {n : Nat} (A B : BitSet n) : BitSet n := fun j => A j || B j
def inter {n : Nat} (A B : BitSet n) : BitSet n := fun j => A j && B j
def compl {n : Nat} (A : BitSet n) : BitSet n := fun j => !(A j)
def sdiff {n : Nat} (A B : BitSet n) : BitSet n := fun j => A j && !(B j)

def subset {n : Nat} (A B : BitSet n) : Prop := ∀ i : Fin n, A i = true → B i = true
def ssubset {n : Nat} (A B : BitSet n) : Prop := subset A B ∧ A ≠ B
def disjoint {n : Nat} (A B : BitSet n) : Prop := ∀ i : Fin n, A i = true → B i = true → False
def intersects {n : Nat} (A B : BitSet n) : Prop := ∃ i : Fin n, A i = true ∧ B i = true

theorem ext {n : Nat} {A B : BitSet n} (h : ∀ i : Fin n, A i = B i) : A = B := funext h

theorem eq_iff_subset {n : Nat} {A B : BitSet n} :
    A = B ↔ subset A B ∧ subset B A := by
  constructor
  · rintro rfl; exact ⟨fun _ h => h, fun _ h => h⟩
  · rintro ⟨h1, h2⟩
    apply ext; intro i
    cases hA : A i <;> cases hB : B i
    · rfl
    · have := h2 i hB; rw [hA] at this; cases this
    · have := h1 i hA; rw [hB] at this; cases this
    · rfl

theorem subset_refl {n : Nat} (A : BitSet n) : subset A A := fun _ h => h
theorem subset_trans {n : Nat} {A B C : BitSet n} (h1 : subset A B) (h2 : subset B C) :
    subset A C := fun i h => h2 i (h1 i h)
theorem subset_antisymm {n : Nat} {A B : BitSet n} (h1 : subset A B) (h2 : subset B A) :
    A = B := eq_iff_subset.mpr ⟨h1, h2⟩

theorem empty_subset {n : Nat} (A : BitSet n) : subset empty A := fun _ h => by cases h
theorem subset_univ {n : Nat} (A : BitSet n) : subset A univ := fun _ _ => rfl

theorem compl_compl {n : Nat} (A : BitSet n) : compl (compl A) = A := by
  apply ext; intro i; simp [compl]

theorem compl_subset_compl_iff {n : Nat} {A B : BitSet n} :
    subset (compl B) (compl A) ↔ subset A B := by
  constructor
  · intro h i hi
    cases hB : B i with
    | true => rfl
    | false =>
      have hc : compl B i = true := by simp [compl, hB]
      have ha : compl A i = true := h i hc
      simp [compl, hi] at ha
  · intro h i hi
    simp only [compl, Bool.not_eq_true'] at hi ⊢
    cases hA : A i with
    | false => rfl
    | true =>
      have hB := h i hA
      rw [hB] at hi; cases hi

theorem subset_compl_iff_disjoint {n : Nat} {A B : BitSet n} :
    subset A (compl B) ↔ disjoint A B := by
  constructor
  · intro h i hA hB
    have := h i hA
    simp [compl, hB] at this
  · intro h i hA
    simp only [compl, Bool.not_eq_true']
    cases hB : B i with
    | false => rfl
    | true => exact False.elim (h i hA hB)

theorem not_intersects_iff_disjoint {n : Nat} {A B : BitSet n} :
    ¬ intersects A B ↔ disjoint A B := by
  constructor
  · intro h i hA hB; exact h ⟨i, hA, hB⟩
  · rintro h ⟨i, hA, hB⟩; exact h i hA hB

theorem intersects_symm {n : Nat} {A B : BitSet n} (h : intersects A B) : intersects B A :=
  let ⟨i, hA, hB⟩ := h; ⟨i, hB, hA⟩

theorem subset_union_left {n : Nat} (A B : BitSet n) : subset A (union A B) := by
  intro i h; simp [union, h]
theorem subset_union_right {n : Nat} (A B : BitSet n) : subset B (union A B) := by
  intro i h; simp [union, h]
theorem union_subset {n : Nat} {A B C : BitSet n} (hA : subset A C) (hB : subset B C) :
    subset (union A B) C := by
  intro i h; simp only [union, Bool.or_eq_true] at h
  rcases h with h | h
  · exact hA i h
  · exact hB i h

theorem inter_subset_left {n : Nat} (A B : BitSet n) : subset (inter A B) A := by
  intro i h; simp only [inter, Bool.and_eq_true] at h; exact h.1
theorem inter_subset_right {n : Nat} (A B : BitSet n) : subset (inter A B) B := by
  intro i h; simp only [inter, Bool.and_eq_true] at h; exact h.2
theorem subset_inter {n : Nat} {A B C : BitSet n} (hB : subset A B) (hC : subset A C) :
    subset A (inter B C) := by
  intro i h; simp [inter, hB i h, hC i h]

theorem sdiff_eq_inter_compl {n : Nat} (A B : BitSet n) : sdiff A B = inter A (compl B) := rfl
theorem sdiff_subset {n : Nat} (A B : BitSet n) : subset (sdiff A B) A := inter_subset_left A (compl B)
theorem subset_sdiff_univ_iff {n : Nat} {A B : BitSet n} :
    subset A (sdiff univ B) ↔ disjoint A B := by
  constructor
  · intro h i hA hB
    have := h i hA
    simp [sdiff, univ, hB] at this
  · intro h i hA
    simp only [sdiff, univ, Bool.true_and, Bool.not_eq_true']
    cases hB : B i with
    | false => rfl
    | true => exact False.elim (h i hA hB)

def decidable_subset {n : Nat} (A B : BitSet n) : Decidable (subset A B) := by
  unfold subset; exact inferInstance

instance {n : Nat} (A B : BitSet n) : Decidable (subset A B) := decidable_subset A B

instance {n : Nat} (A B : BitSet n) : Decidable (A = B) := by
  have : (A = B) ↔ (∀ i : Fin n, A i = B i) := ⟨fun h i => congrFun h i, funext⟩
  exact decidable_of_iff _ this.symm

instance {n : Nat} (A B : BitSet n) : Decidable (ssubset A B) := by
  unfold ssubset; exact inferInstance

instance {n : Nat} (A B : BitSet n) : Decidable (disjoint A B) := by
  unfold disjoint; exact inferInstance

instance {n : Nat} (A B : BitSet n) : Decidable (intersects A B) := by
  unfold intersects; exact inferInstance

private theorem exists_diff_of_not_subset {n : Nat} {A B : BitSet n} (h : ¬ subset B A) :
    ∃ i : Fin n, B i = true ∧ A i = false := by
  exact Decidable.byContradiction fun hn =>
    h fun i hB =>
      match hA : A i with
      | true => rfl
      | false => False.elim (hn ⟨i, hB, hA⟩)

/-! ### Cardinality and additive weight -/

def listSum {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + listSum f xs

theorem listSum_mono {α : Type} {f g : α → Nat} (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) : listSum f xs ≤ listSum g xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [listSum]
    exact Nat.add_le_add (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem listSum_lt_of_le_and_lt {α : Type} {f g : α → Nat} (xs : List α)
    (hle : ∀ x ∈ xs, f x ≤ g x) {x₀ : α} (hmem : x₀ ∈ xs) (hlt : f x₀ < g x₀) :
    listSum f xs < listSum g xs := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [listSum]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact Nat.add_lt_add_of_lt_of_le hlt (listSum_mono xs fun y hy => hle y (List.mem_cons_of_mem _ hy))
    · exact Nat.add_lt_add_of_le_of_lt (hle x (List.mem_cons_self ..))
        (ih (fun y hy => hle y (List.mem_cons_of_mem _ hy)) hmem')

theorem listSum_le_length_mul_one {α : Type} {f : α → Nat} (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ 1) : listSum f xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [listSum, List.length_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

def card {n : Nat} (A : BitSet n) : Nat :=
  listSum (fun i : Fin n => if A i then 1 else 0) (List.finRange n)

def weight {n : Nat} (w : Fin n → Nat) (A : BitSet n) : Nat :=
  listSum (fun i : Fin n => if A i then w i else 0) (List.finRange n)

theorem card_mono {n : Nat} {A B : BitSet n} (h : subset A B) : card A ≤ card B := by
  apply listSum_mono
  intro i _
  cases hA : A i with
  | false => simp
  | true => simp [h i hA]

theorem card_le_n {n : Nat} (A : BitSet n) : card A ≤ n := by
  have h := listSum_le_length_mul_one (f := fun i : Fin n => if A i then 1 else 0)
    (List.finRange n) (fun i _ => by cases A i <;> simp)
  simpa [card] using h

theorem card_lt_of_ssubset {n : Nat} {A B : BitSet n} (h : ssubset A B) : card A < card B := by
  have hnot : ¬ subset B A := fun hBA => h.2 (subset_antisymm h.1 hBA)
  obtain ⟨i₀, hBi₀, hAi₀⟩ := exists_diff_of_not_subset hnot
  apply listSum_lt_of_le_and_lt
  · intro i _
    cases hA : A i with
    | false => simp
    | true => simp [h.1 i hA]
  · exact List.mem_finRange i₀
  · simp [hAi₀, hBi₀]

theorem card_eq_of_subset_card_ge {n : Nat} {A B : BitSet n}
    (hsub : subset A B) (hle : card B ≤ card A) : A = B :=
  Decidable.byContradiction fun hne => by
    have hlt := card_lt_of_ssubset ⟨hsub, hne⟩
    omega

theorem weight_mono {n : Nat} (w : Fin n → Nat) {A B : BitSet n} (h : subset A B) :
    weight w A ≤ weight w B := by
  apply listSum_mono
  intro i _
  cases hA : A i with
  | false => simp
  | true => simp [h i hA]

theorem weight_lt_of_ssubset_pos {n : Nat} (w : Fin n → Nat) (hpos : ∀ i, 0 < w i)
    {A B : BitSet n} (h : ssubset A B) : weight w A < weight w B := by
  have hnot : ¬ subset B A := fun hBA => h.2 (subset_antisymm h.1 hBA)
  obtain ⟨i₀, hBi₀, hAi₀⟩ := exists_diff_of_not_subset hnot
  apply listSum_lt_of_le_and_lt
  · intro i _
    cases hA : A i with
    | false => simp
    | true => simp [h.1 i hA]
  · exact List.mem_finRange i₀
  · simp [hAi₀, hBi₀, hpos i₀]

/-! ### Complete enumeration of `BitSet n` -/

def allSubsets : (n : Nat) → List (BitSet n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
    let rest := allSubsets n
    rest.map (fun s (i : Fin (n + 1)) => Fin.cases false s i) ++
    rest.map (fun s (i : Fin (n + 1)) => Fin.cases true s i)

theorem mem_allSubsets : ∀ {n : Nat} (A : BitSet n), A ∈ allSubsets n
  | 0, A => by
    have : A = fun i : Fin 0 => Fin.elim0 i := ext fun i => Fin.elim0 i
    subst this
    simp [allSubsets]
  | n + 1, A => by
    let tail : BitSet n := fun j => A j.succ
    have htail : tail ∈ allSubsets n := mem_allSubsets tail
    have hsplit : A = fun i : Fin (n + 1) => Fin.cases (A ⟨0, Nat.zero_lt_succ n⟩) tail i := by
      apply ext; intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    rw [hsplit]
    unfold allSubsets
    cases A ⟨0, Nat.zero_lt_succ n⟩ with
    | false =>
      exact List.mem_append_left _ (List.mem_map.mpr ⟨tail, htail, rfl⟩)
    | true =>
      exact List.mem_append_right _ (List.mem_map.mpr ⟨tail, htail, rfl⟩)

def eqb {n : Nat} (A B : BitSet n) : Bool := decide (A = B)
def subsetb {n : Nat} (A B : BitSet n) : Bool := decide (subset A B)
def disjointb {n : Nat} (A B : BitSet n) : Bool := decide (disjoint A B)
def intersectsb {n : Nat} (A B : BitSet n) : Bool := decide (intersects A B)

theorem allSubsets_length : ∀ (n : Nat), (allSubsets n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    unfold allSubsets
    simp only [List.length_append, List.length_map, allSubsets_length n]
    rw [Nat.pow_succ]; omega

private theorem nodup_map_of_inj {α β : Type} (f : α → β)
    (hinj : ∀ a b, f a = f b → a = b) {xs : List α} (h : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih h.2⟩
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    have : y = x := hinj y x hfy
    exact h.1 (this ▸ hy)

theorem allSubsets_nodup : ∀ (n : Nat), (allSubsets n).Nodup
  | 0 => by
    unfold allSubsets
    simp [List.Nodup]
  | n + 1 => by
    unfold allSubsets
    have ih := allSubsets_nodup n
    let consF : BitSet n → BitSet (n + 1) := fun s i => Fin.cases (motive := fun _ => Bool) false s i
    let consT : BitSet n → BitSet (n + 1) := fun s i => Fin.cases (motive := fun _ => Bool) true s i
    have hinjF : ∀ a b, consF a = consF b → a = b := fun a b h =>
      ext fun j => by
        have := congrFun h j.succ
        simpa [consF] using this
    have hinjT : ∀ a b, consT a = consT b → a = b := fun a b h =>
      ext fun j => by
        have := congrFun h j.succ
        simpa [consT] using this
    have hdisj : ∀ x, x ∈ (allSubsets n).map consF → x ∉ (allSubsets n).map consT := by
      intro x hxF hxT
      obtain ⟨a, _, ha⟩ := List.mem_map.mp hxF
      obtain ⟨b, _, hb⟩ := List.mem_map.mp hxT
      have h0 := congrFun (ha.trans hb.symm) ⟨0, Nat.zero_lt_succ n⟩
      simp [consF, consT] at h0
    exact List.nodup_append.mpr ⟨nodup_map_of_inj consF hinjF ih, nodup_map_of_inj consT hinjT ih,
      fun x hxF y hyT hxy => hdisj x hxF (hxy ▸ hyT)⟩

end BitSet

/-! ### Reusable finite list counting and bijection helpers -/

theorem list_filter_nodup {α : Type} (p : α → Bool) {xs : List α} (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    unfold List.filter
    cases hp : p x with
    | false => exact ih h.2
    | true =>
      rw [List.nodup_cons]
      refine ⟨fun hmem => h.1 (List.mem_filter.mp hmem).1, ih h.2⟩

theorem list_filter_length_le_of_imp {α : Type} (p q : α → Bool) (xs : List α)
    (hsub : ∀ a ∈ xs, p a = true → q a = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have ih' := ih (fun a ha hp => hsub a (List.mem_cons_of_mem _ ha) hp)
    simp only [List.filter_cons]
    cases hp : p x with
    | false =>
      cases hq : q x with
      | false => simpa using ih'
      | true => simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    | true =>
      have hq : q x = true := hsub x (List.mem_cons_self ..) hp
      simp only [hq, ↓reduceIte, List.length_cons]
      omega

theorem list_filter_length_lt_of_witness {α : Type} (p q : α → Bool) (xs : List α)
    (hsub : ∀ a ∈ xs, p a = true → q a = true)
    {a₀ : α} (hmem : a₀ ∈ xs) (hq : q a₀ = true) (hp : p a₀ = false) :
    (xs.filter p).length < (xs.filter q).length := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp only [hq, hp, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hle := list_filter_length_le_of_imp p q xs
        (fun a ha hpa => hsub a (List.mem_cons_of_mem _ ha) hpa)
      omega
    · have ih' := ih (fun a ha hpa => hsub a (List.mem_cons_of_mem _ ha) hpa) hmem'
      cases hpx : p x with
      | false =>
        cases hqx : q x with
        | false => simpa using ih'
        | true => simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      | true =>
        have hqx : q x = true := hsub x (List.mem_cons_self ..) hpx
        simp only [hqx, ↓reduceIte, List.length_cons]
        omega

theorem list_length_le_of_inj {α β : Type} [DecidableEq β]
    (xs : List α) (ys : List β) (f : α → β)
    (hnd : xs.Nodup)
    (hinj : ∀ a₁ ∈ xs, ∀ a₂ ∈ xs, f a₁ = f a₂ → a₁ = a₂)
    (hmem : ∀ a ∈ xs, f a ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons u us ih =>
    rw [List.nodup_cons] at hnd
    have hfmem : f u ∈ ys := hmem u (List.mem_cons_self ..)
    have hsub : ∀ x ∈ us, f x ∈ ys.erase (f u) := fun x hx =>
      (List.mem_erase_of_ne
        (fun heq => hnd.1 ((hinj x (List.mem_cons_of_mem _ hx) u (List.mem_cons_self ..) heq) ▸ hx))).mpr
        (hmem x (List.mem_cons_of_mem _ hx))
    have hih := ih (ys.erase (f u)) hnd.2
      (fun x hx y hy h => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) h)
      hsub
    have hpos : 0 < ys.length := List.length_pos_of_mem hfmem
    have her : (ys.erase (f u)).length = ys.length - 1 := List.length_erase_of_mem hfmem
    simp only [List.length_cons]
    omega

theorem list_surj_of_inj_eq_length {α β : Type} [DecidableEq β]
    (xs : List α) (ys : List β) (f : α → β)
    (hndX : xs.Nodup) (hndY : ys.Nodup)
    (hinj : ∀ a₁ ∈ xs, ∀ a₂ ∈ xs, f a₁ = f a₂ → a₁ = a₂)
    (hmem : ∀ a ∈ xs, f a ∈ ys)
    (hlen : xs.length = ys.length) :
    ∀ b ∈ ys, ∃ a ∈ xs, f a = b := by
  induction xs generalizing ys with
  | nil =>
    intro b hb
    have h0 : ys.length = 0 := hlen.symm
    cases ys with
    | nil => cases hb
    | cons _ _ => simp at h0
  | cons a rest ih =>
    rw [List.nodup_cons] at hndX
    have hfa : f a ∈ ys := hmem a (List.mem_cons_self ..)
    have hsub : ∀ x ∈ rest, f x ∈ ys.erase (f a) := fun x hx =>
      (List.mem_erase_of_ne
        (fun heq => hndX.1 ((hinj x (List.mem_cons_of_mem _ hx) a (List.mem_cons_self ..) heq) ▸ hx))).mpr
        (hmem x (List.mem_cons_of_mem _ hx))
    have hndEr : (ys.erase (f a)).Nodup := hndY.erase (f a)
    have hpos : 0 < ys.length := List.length_pos_of_mem hfa
    have hlen' : rest.length = (ys.erase (f a)).length := by
      have her := List.length_erase_of_mem hfa
      simp only [List.length_cons] at hlen
      omega
    intro b hb
    by_cases hba : b = f a
    · exact ⟨a, List.mem_cons_self .., hba.symm⟩
    · have hbEr : b ∈ ys.erase (f a) := (List.mem_erase_of_ne hba).mpr hb
      obtain ⟨x, hx, hfx⟩ := ih (ys.erase (f a)) hndX.2 hndEr
        (fun x hx y hy h => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) h)
        hsub hlen' b hbEr
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

/-! ## 2. Generic extremal lemma (replaces copy-pasted min/max inductions) -/

/-- Finds an element maximizing `score` according to a total transitive preorder `rel`. -/
theorem exists_extremal_list {α : Type} (rel : Nat → Nat → Prop)
    (hrefl : ∀ x, rel x x)
    (htrans : ∀ {x y z}, rel x y → rel y z → rel x z)
    (htotal : ∀ x y, rel x y ∨ rel y x)
    (score : α → Nat) :
    ∀ {xs : List α}, xs ≠ [] → ∃ x ∈ xs, ∀ y ∈ xs, rel (score y) (score x)
  | [], hne => absurd rfl hne
  | [a], _ => ⟨a, List.mem_cons_self .., fun y hy => by
      have : y = a := List.mem_singleton.mp hy
      subst this; exact hrefl _⟩
  | a :: b :: rest, _ => by
    have hsub : (b :: rest) ≠ [] := List.cons_ne_nil _ _
    obtain ⟨m, hm, hmax⟩ := exists_extremal_list rel hrefl htrans htotal score hsub
    rcases htotal (score m) (score a) with hma | ham
    · refine ⟨a, List.mem_cons_self .., fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hrefl _
      · exact htrans (hmax y hy') hma
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact ham
      · exact hmax y hy'

theorem exists_max_key {α : Type} (score : α → Nat) {xs : List α} (hne : xs ≠ []) :
    ∃ x ∈ xs, ∀ y ∈ xs, score y ≤ score x :=
  exists_extremal_list (· ≤ ·) Nat.le_refl Nat.le_trans Nat.le_total score hne

theorem exists_min_key {α : Type} (score : α → Nat) {xs : List α} (hne : xs ≠ []) :
    ∃ x ∈ xs, ∀ y ∈ xs, score x ≤ score y :=
  exists_extremal_list (fun a b => b ≤ a) Nat.le_refl (fun h1 h2 => Nat.le_trans h2 h1)
    (fun a b => (Nat.le_total a b).symm) score hne

/-! ## 3. Exact rational arithmetic (`QFrac`) — zero floating point -/

structure QFrac where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving Repr

namespace QFrac

def ofInt (z : Int) : QFrac := ⟨z, 1, Nat.zero_lt_one⟩
def zero : QFrac := ofInt 0
def one : QFrac := ofInt 1
def mkPos (n : Int) (d : Nat) (h : 0 < d := by omega) : QFrac := ⟨n, d, h⟩

def eqv (a b : QFrac) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def le (a b : QFrac) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : QFrac) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

instance (a b : QFrac) : Decidable (eqv a b) := by unfold eqv; exact inferInstance
instance (a b : QFrac) : Decidable (le a b) := by unfold le; exact inferInstance
instance (a b : QFrac) : Decidable (lt a b) := by unfold lt; exact inferInstance

def add (a b : QFrac) : QFrac :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : QFrac) : QFrac :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def divPos (a b : QFrac) (hb : 0 < b.num) : QFrac :=
  ⟨a.num * (b.den : Int), a.den * b.num.toNat,
    Nat.mul_pos a.den_pos (by omega)⟩

theorem le_refl (a : QFrac) : le a a := Int.le_refl _

theorem le_of_mul_le {a b : QFrac} {L : QFrac} (hL : 0 ≤ L.num)
    (h : le a b) : le (mul L a) (mul L b) := by
  unfold le mul
  dsimp only
  have h1 : (L.num * a.num) * ((L.den * b.den : Nat) : Int) =
      (L.num * (L.den : Int)) * (a.num * (b.den : Int)) := by
    simp [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h2 : (L.num * b.num) * ((L.den * a.den : Nat) : Int) =
      (L.num * (L.den : Int)) * (b.num * (a.den : Int)) := by
    simp [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [h1, h2]
  exact Int.mul_le_mul_of_nonneg_left h (Int.mul_nonneg hL (Int.natCast_nonneg L.den))

end QFrac

/-! ## 4. Generic Galois polarity (`F308`, `F421`) -/

section GaloisPolarity

variable {X T : Type} (V : X → T → Prop)

def perpL (A : X → Prop) : T → Prop := fun t => ∀ x, A x → V x t
def perpR (B : T → Prop) : X → Prop := fun x => ∀ t, B t → V x t

theorem galois_iff (A : X → Prop) (B : T → Prop) :
    (∀ x, A x → perpR V B x) ↔ (∀ t, B t → perpL V A t) :=
  ⟨fun h t ht x hx => h x hx t ht, fun h x hx t ht => h t ht x hx⟩

theorem subset_closureL (A : X → Prop) : ∀ x, A x → perpR V (perpL V A) x :=
  fun x hx _ ht => ht x hx

theorem subset_closureR (B : T → Prop) : ∀ t, B t → perpL V (perpR V B) t :=
  fun t ht _ hx => hx t ht

theorem perpL_antitone {A₁ A₂ : X → Prop} (h : ∀ x, A₁ x → A₂ x) :
    ∀ t, perpL V A₂ t → perpL V A₁ t :=
  fun _ ht x hx => ht x (h x hx)

theorem perpL_closureL (A : X → Prop) :
    ∀ t, perpL V (perpR V (perpL V A)) t ↔ perpL V A t :=
  fun t => ⟨perpL_antitone V (subset_closureL V A) t, subset_closureR V (perpL V A) t⟩

theorem closed_pair_iff (A : X → Prop) (B : T → Prop) :
    ((∀ x, A x ↔ perpR V B x) ∧ (∀ t, B t ↔ perpL V A t)) →
    (∀ x t, A x → B t → V x t) :=
  fun ⟨hA, _⟩ x t hx ht => (hA x).mp hx t ht

end GaloisPolarity

/-! ## 5. Generic executable finite least fixed point (`lfpFin`) -/

section LfpFin

variable {n : Nat}

def iterF (F : BitSet n → BitSet n) : Nat → BitSet n → BitSet n
  | 0, acc => acc
  | k + 1, acc => iterF F k (F acc)

def lfpFin (F : BitSet n → BitSet n) : BitSet n :=
  iterF F n BitSet.empty

def OpMono (F : BitSet n → BitSet n) : Prop :=
  ∀ A B, BitSet.subset A B → BitSet.subset (F A) (F B)

def OpExt (F : BitSet n → BitSet n) : Prop :=
  ∀ A, BitSet.subset A (F A)

theorem iterF_subset_of_closed (F : BitSet n → BitSet n) (hMono : OpMono F)
    {I : BitSet n} (hClosed : BitSet.subset (F I) I) :
    ∀ k acc, BitSet.subset acc I → BitSet.subset (iterF F k acc) I
  | 0, _, h => h
  | k + 1, acc, h =>
    iterF_subset_of_closed F hMono hClosed k (F acc)
      (BitSet.subset_trans (hMono acc I h) hClosed)

theorem iterF_comm (F : BitSet n → BitSet n) :
    ∀ k acc, iterF F k (F acc) = F (iterF F k acc)
  | 0, _ => rfl
  | k + 1, acc => iterF_comm F k (F acc)

theorem iterF_mono_step (F : BitSet n → BitSet n) (hExt : OpExt F) :
    ∀ k acc, BitSet.subset (iterF F k acc) (iterF F (k + 1) acc)
  | 0, acc => hExt acc
  | k + 1, acc => iterF_mono_step F hExt k (F acc)

private theorem iterF_fix_persists (F : BitSet n → BitSet n) {k : Nat} {acc : BitSet n}
    (hfix : F (iterF F k acc) = iterF F k acc) :
    ∀ j, iterF F (k + j) acc = iterF F k acc
  | 0 => rfl
  | j + 1 => by
    have ih := iterF_fix_persists F hfix j
    change iterF F (k + j) (F acc) = iterF F k acc
    rw [iterF_comm, ih, hfix]

theorem card_empty {n : Nat} : BitSet.card (BitSet.empty : BitSet n) = 0 := by
  unfold BitSet.card BitSet.empty
  have h : ∀ xs : List (Fin n), BitSet.listSum (fun _ => 0) xs = 0 := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ _ ih => simp [BitSet.listSum, ih]
  simpa using h (List.finRange n)

private theorem iterF_stabilizes_within (F : BitSet n → BitSet n) (hExt : OpExt F) :
    ∀ (m k : Nat) (acc : BitSet n),
      F (iterF F (k + m) acc) = iterF F (k + m) acc ∨
      BitSet.card (iterF F (k + m) acc) ≥ BitSet.card (iterF F k acc) + m
  | 0, k, acc => Or.inr (by simp)
  | m + 1, k, acc => by
    by_cases hEq : iterF F (k + 1) acc = iterF F k acc
    · left
      have hfix : F (iterF F k acc) = iterF F k acc := by
        calc F (iterF F k acc) = iterF F k (F acc) := (iterF_comm F k acc).symm
          _ = iterF F (k + 1) acc := rfl
          _ = iterF F k acc := hEq
      have hp := iterF_fix_persists F hfix (m + 1)
      rw [hp, hfix]
    · have hlt : BitSet.card (iterF F k acc) < BitSet.card (iterF F (k + 1) acc) :=
        BitSet.card_lt_of_ssubset ⟨iterF_mono_step F hExt k acc, fun h => hEq h.symm⟩
      have hrec := iterF_stabilizes_within F hExt m (k + 1) acc
      have heq_idx : k + 1 + m = k + (m + 1) := by omega
      rw [heq_idx] at hrec
      rcases hrec with hfix | hcard
      · exact Or.inl hfix
      · exact Or.inr (by omega)

/-- Every monotone extensive operator on `BitSet n` stabilizes at `lfpFin F`. -/
theorem lfpFin_is_fixed (F : BitSet n → BitSet n) (hExt : OpExt F) :
    F (lfpFin F) = lfpFin F := by
  have hst := iterF_stabilizes_within F hExt n 0 BitSet.empty
  simp only [Nat.zero_add] at hst
  rcases hst with hfix | hcard
  · exact hfix
  · have h0 : BitSet.card (iterF F 0 (BitSet.empty : BitSet n)) = 0 := card_empty
    change BitSet.card (lfpFin F) ≥ BitSet.card (iterF F 0 (BitSet.empty : BitSet n)) + n at hcard
    have hcard' : BitSet.card (lfpFin F) ≥ n := by omega
    by_cases hEq : F (lfpFin F) = lfpFin F
    · exact hEq
    · have hlt : BitSet.card (lfpFin F) < BitSet.card (F (lfpFin F)) :=
        BitSet.card_lt_of_ssubset ⟨hExt (lfpFin F), fun h => hEq h.symm⟩
      have hle' : BitSet.card (F (lfpFin F)) ≤ n := BitSet.card_le_n (F (lfpFin F))
      omega

theorem lfpFin_closed (F : BitSet n → BitSet n) (hExt : OpExt F) :
    BitSet.subset (F (lfpFin F)) (lfpFin F) := by
  rw [lfpFin_is_fixed F hExt]; exact BitSet.subset_refl _

theorem lfpFin_least (F : BitSet n → BitSet n) (hMono : OpMono F)
    {I : BitSet n} (hClosed : BitSet.subset (F I) I) :
    BitSet.subset (lfpFin F) I :=
  iterF_subset_of_closed F hMono hClosed n BitSet.empty (BitSet.empty_subset I)

theorem lfpFin_mono_op {F₁ F₂ : BitSet n → BitSet n}
    (hMono₁ : OpMono F₁) (hExt₂ : OpExt F₂)
    (hle : ∀ S, BitSet.subset (F₁ S) (F₂ S)) :
    BitSet.subset (lfpFin F₁) (lfpFin F₂) :=
  lfpFin_least F₁ hMono₁ (BitSet.subset_trans (hle _) (lfpFin_closed F₂ hExt₂))

/-- Helper: turning any monotone step operator `Step` into a monotone extensive
    operator `fun Z => union Z (Step Z)`. -/
def closeOp (init : BitSet n) (step : BitSet n → BitSet n) : BitSet n → BitSet n :=
  fun Z => BitSet.union init (BitSet.union Z (step Z))

theorem closeOp_ext (init : BitSet n) (step : BitSet n → BitSet n) :
    OpExt (closeOp init step) :=
  fun Z => BitSet.subset_trans (BitSet.subset_union_left Z (step Z))
    (BitSet.subset_union_right init _)

theorem closeOp_mono (init : BitSet n) {step : BitSet n → BitSet n} (hMono : OpMono step) :
    OpMono (closeOp init step) := by
  intro A B hAB
  apply BitSet.union_subset (BitSet.subset_union_left _ _)
  apply BitSet.subset_trans _ (BitSet.subset_union_right init _)
  exact BitSet.union_subset
    (BitSet.subset_trans hAB (BitSet.subset_union_left _ _))
    (BitSet.subset_trans (hMono A B hAB) (BitSet.subset_union_right _ _))

theorem closeOp_closed_iff (init : BitSet n) (step : BitSet n → BitSet n) (I : BitSet n) :
    BitSet.subset (closeOp init step I) I ↔
      BitSet.subset init I ∧ BitSet.subset (step I) I := by
  constructor
  · intro h
    refine ⟨BitSet.subset_trans (BitSet.subset_union_left _ _) h,
            BitSet.subset_trans (BitSet.subset_union_right _ _)
              (BitSet.subset_trans (BitSet.subset_union_right _ _) h)⟩
  · rintro ⟨hi, hs⟩
    exact BitSet.union_subset hi (BitSet.union_subset (BitSet.subset_refl I) hs)

end LfpFin

end AnomalonV000.Core
