/-
  Provenance: experiments/0_u0_u1_genesis_results/_archive/myasi/reports/lean/ReportMinimum.lean
  Statements unchanged. AuthorityEffect: None.
  Assumptions
  - Stock Lean 4 Init only: no Mathlib, no project lakefile, no `sorry`, `admit`,
    or extra `axiom`. `native_decide` is not used. Kernel `decide` is not required.
  - A report of width `k` is a map `Fin n → Fin k`.
  - The concrete task graph is the undirected 5-cycle on `Fin 5` with edges
    (0,1), (1,2), (2,3), (3,4), (4,0), encoded as the symmetric irreflexive
    relation `C5Edge`.
  - An edge-task demands opposite bits at its endpoints. A report is faithful when,
    for every edge, some decoder `Fin k → Bool` that reads only the report value
    returns those bits. (The edge identity selects which decoder is used.)
  - `chi` is characterised as the least `k` such that a proper colouring into `Fin k`
    exists: a colouring at `k` exists, and none exists below `k`.

  Proved
  - `C5Edge` is symmetric and irreflexive (`C5Graph`, `C5Edge_symm`, `C5Edge_irrefl`).
  - Proper colouring means adjacent reports differ (`proper_coloring_iff`).
  - Faithful iff proper (`faithful_iff_proper`), for an arbitrary edge relation on `Fin n`.
  - Explicit proper 3-colouring of C5: values 0,1,0,1,2 (`color3_explicit`, `color3_proper`).
  - No proper 2-colouring (`c5_no_proper_2coloring`), by an explicit split on the colour
    of vertex 0 (both `val = 0` and `val = 1`), with no symmetry shortcut.
  - No proper colouring of C5 into `Fin 0` or `Fin 1`, hence the least width is 3
    (`min_k_eq_chi`).
  - Each single C5 edge, as its own symmetric edge relation, is 2-colourable and not
    colourable with fewer than 2 colours (`single_edge_two`, `single_edge_min_is_two`,
    and the five corollaries `edge_01`, `edge_12`, `edge_23`, `edge_34`, `edge_40`).

  Not proved
  - A general searcher `existsColoring` and `Nat.find` over arbitrary `n`.
  - Disjoint-palette additivity (sum of fibre chromatic numbers). Omitted rather than stubbed.
  - Nothing beyond edge-tasks on a simple graph.

  Axiom audit
  - This file declares no axioms and uses no `sorry` or `native_decide`.
  - `Fin.eq_of_val_eq` in Init shows `Fin` equality from equal codes. Its proof uses
    the kernel axiom `propext` (proof irrelevance of the `isLt` field). Any theorem
    that turns equal `Fin.val`s into equal `Fin`s, or the contrapositive `val_ne_of_ne`,
    therefore depends on `propext` and on nothing else.
  - `proper_coloring_iff` is definitional and should depend on no axioms.
  - `#print axioms` lines at the bottom are the audit; their output belongs in the log.
-/

namespace ReportMinimum

universe u

/-- `ite` when the condition is proved. -/
theorem ite_pos {α : Sort u} {c : Prop} [d : Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a :=
  match d with
  | Decidable.isTrue _ => rfl
  | Decidable.isFalse hf => absurd h hf

/-- `ite` when the condition is refuted. -/
theorem ite_neg {α : Sort u} {c : Prop} [d : Decidable c] (h : ¬c) {a b : α} :
    (if c then a else b) = b :=
  match d with
  | Decidable.isTrue ht => absurd ht h
  | Decidable.isFalse _ => rfl

/-- Equality of `Fin` codes. `Fin.eq_of_val_eq` is the Init lemma (proof-irrelevant on `isLt`). -/
theorem fin_ext {n : Nat} {i j : Fin n} (h : i.val = j.val) : i = j :=
  Fin.eq_of_val_eq h

theorem fin_ne_of_val_ne {n : Nat} {a b : Fin n} (h : a.val ≠ b.val) : a ≠ b :=
  Fin.ne_of_val_ne h

theorem val_ne_of_ne {n : Nat} {a b : Fin n} (h : a ≠ b) : a.val ≠ b.val :=
  Fin.val_ne_of_ne h

theorem nat_ne_symm {a b : Nat} (h : a ≠ b) : b ≠ a :=
  fun hba => h hba.symm

/-! ## Concrete bounds

`n < m` is definitionally `n.succ ≤ m`. The splits below are constructor recursion on `Nat.le`.
-/

theorem nat_lt_one {n : Nat} (h : n < 1) : n = 0 := by
  cases h with
  | refl => rfl
  | step h0 => cases h0

theorem nat_lt_two {n : Nat} (h : n < 2) : n = 0 ∨ n = 1 := by
  cases h with
  | refl => exact Or.inr rfl
  | step h1 =>
    cases h1 with
    | refl => exact Or.inl rfl
    | step h0 => cases h0

theorem nat_lt_three {n : Nat} (h : n < 3) : n = 0 ∨ n = 1 ∨ n = 2 := by
  cases h with
  | refl => exact Or.inr (Or.inr rfl)
  | step h2 =>
    cases h2 with
    | refl => exact Or.inr (Or.inl rfl)
    | step h1 =>
      cases h1 with
      | refl => exact Or.inl rfl
      | step h0 => cases h0

theorem nat_lt_five {n : Nat} (h : n < 5) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by
  cases h with
  | refl => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | step h4 =>
    cases h4 with
    | refl => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | step h3 =>
      cases h3 with
      | refl => exact Or.inr (Or.inr (Or.inl rfl))
      | step h2 =>
        cases h2 with
        | refl => exact Or.inr (Or.inl rfl)
        | step h1 =>
          cases h1 with
          | refl => exact Or.inl rfl
          | step h0 => cases h0

theorem zero_lt_two : (0 : Nat) < 2 :=
  Nat.le.step Nat.le.refl

theorem one_lt_two : (1 : Nat) < 2 :=
  Nat.le.refl

theorem zero_lt_three : (0 : Nat) < 3 :=
  Nat.le.step (Nat.le.step Nat.le.refl)

theorem one_lt_three : (1 : Nat) < 3 :=
  Nat.le.step Nat.le.refl

theorem two_lt_three : (2 : Nat) < 3 :=
  Nat.le.refl

theorem zero_lt_five : (0 : Nat) < 5 :=
  Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl)))

theorem one_lt_five : (1 : Nat) < 5 :=
  Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl))

theorem two_lt_five : (2 : Nat) < 5 :=
  Nat.le.step (Nat.le.step Nat.le.refl)

theorem three_lt_five : (3 : Nat) < 5 :=
  Nat.le.step Nat.le.refl

theorem four_lt_five : (4 : Nat) < 5 :=
  Nat.le.refl

theorem fin1_unique (a b : Fin 1) : a = b :=
  fin_ext (by
    have ha : a.val = 0 := nat_lt_one a.isLt
    have hb : b.val = 0 := nat_lt_one b.isLt
    rw [ha, hb])

theorem no_fin0 (x : Fin 0) : False :=
  Fin.elim0 x

/-! ## Proper colouring and faithful edge-tasks -/

/-- Adjacent reports differ. -/
def Proper {n k : Nat} (Edge : Fin n → Fin n → Prop) (ρ : Fin n → Fin k) : Prop :=
  ∀ a b, Edge a b → ρ a ≠ ρ b

/-- Decoder reading one report value, chosen once the edge is known. -/
def Separates {k : Nat} (x y : Fin k) : Prop :=
  ∃ dec : Fin k → Bool, dec x = true ∧ dec y = false

/-- For every edge, some decoder recovers opposite endpoint bits from `ρ` alone. -/
def Faithful {n k : Nat} (Edge : Fin n → Fin n → Prop) (ρ : Fin n → Fin k) : Prop :=
  ∀ a b, Edge a b → Separates (ρ a) (ρ b)

def bitDec {k : Nat} (target c : Fin k) : Bool :=
  if c.val = target.val then true else false

theorem bitDec_self {k : Nat} (t : Fin k) : bitDec t t = true := by
  unfold bitDec
  rw [ite_pos rfl]

theorem bitDec_ne {k : Nat} {t c : Fin k} (h : c ≠ t) : bitDec t c = false := by
  unfold bitDec
  rw [ite_neg (val_ne_of_ne h)]

/-- Abstract lemma: on any edge relation, faithfulness is proper colouring. -/
theorem faithful_iff_proper {n k : Nat}
    (Edge : Fin n → Fin n → Prop) (ρ : Fin n → Fin k) :
    Faithful Edge ρ ↔ Proper Edge ρ := by
  constructor
  · intro hf a b he hab
    have hex : Separates (ρ a) (ρ b) := hf a b he
    cases hex with
    | intro dec rest =>
      cases rest with
      | intro h1 h2 =>
        have hdec : dec (ρ a) = dec (ρ b) := congrArg dec hab
        rw [h1, h2] at hdec
        cases hdec
  · intro hp a b he
    have hne : ρ a ≠ ρ b := hp a b he
    exact ⟨bitDec (ρ a), bitDec_self (ρ a), bitDec_ne hne.symm⟩

/-- A simple graph on `Fin n`: symmetric irreflexive edge relation. -/
structure SimpleGraph (n : Nat) where
  Edge : Fin n → Fin n → Prop
  symm : ∀ a b, Edge a b → Edge b a
  irrefl : ∀ a, ¬ Edge a a

/-- Proper colouring of a simple graph iff adjacent values differ.
    Symmetry and irreflexivity are the simple-graph terms; they are not extra hypotheses on `ρ`. -/
theorem proper_coloring_iff {n k : Nat} (G : SimpleGraph n) (ρ : Fin n → Fin k) :
    Proper G.Edge ρ ↔ ∀ a b, G.Edge a b → ρ a ≠ ρ b := by
  exact Iff.rfl

/-! ## The 5-cycle -/

inductive Adj : Nat → Nat → Prop where
  | e01 : Adj 0 1
  | e10 : Adj 1 0
  | e12 : Adj 1 2
  | e21 : Adj 2 1
  | e23 : Adj 2 3
  | e32 : Adj 3 2
  | e34 : Adj 3 4
  | e43 : Adj 4 3
  | e40 : Adj 4 0
  | e04 : Adj 0 4

def C5Edge (a b : Fin 5) : Prop :=
  Adj a.val b.val

theorem Adj.symm {i j : Nat} (h : Adj i j) : Adj j i := by
  cases h with
  | e01 => exact Adj.e10
  | e10 => exact Adj.e01
  | e12 => exact Adj.e21
  | e21 => exact Adj.e12
  | e23 => exact Adj.e32
  | e32 => exact Adj.e23
  | e34 => exact Adj.e43
  | e43 => exact Adj.e34
  | e40 => exact Adj.e04
  | e04 => exact Adj.e40

theorem Adj.irrefl {i : Nat} (h : Adj i i) : False := by
  cases h

theorem C5Edge_symm {a b : Fin 5} (h : C5Edge a b) : C5Edge b a :=
  Adj.symm h

theorem C5Edge_irrefl {a : Fin 5} (h : C5Edge a a) : False :=
  Adj.irrefl h

def C5Graph : SimpleGraph 5 where
  Edge := C5Edge
  symm := fun _ _ h => C5Edge_symm h
  irrefl := fun _ h => C5Edge_irrefl h

def v0 : Fin 5 := ⟨0, zero_lt_five⟩
def v1 : Fin 5 := ⟨1, one_lt_five⟩
def v2 : Fin 5 := ⟨2, two_lt_five⟩
def v3 : Fin 5 := ⟨3, three_lt_five⟩
def v4 : Fin 5 := ⟨4, four_lt_five⟩

/-- Explicit 3-colouring with values 0,1,0,1,2. -/
def color3 (i : Fin 5) : Fin 3 :=
  if i.val = 0 then ⟨0, zero_lt_three⟩
  else if i.val = 1 then ⟨1, one_lt_three⟩
  else if i.val = 2 then ⟨0, zero_lt_three⟩
  else if i.val = 3 then ⟨1, one_lt_three⟩
  else ⟨2, two_lt_three⟩

theorem zero_ne_one : (0 : Nat) ≠ 1 := by intro h; cases h
theorem one_ne_zero : (1 : Nat) ≠ 0 := by intro h; cases h
theorem zero_ne_two : (0 : Nat) ≠ 2 := by intro h; cases h
theorem two_ne_zero : (2 : Nat) ≠ 0 := by intro h; cases h
theorem one_ne_two : (1 : Nat) ≠ 2 := by intro h; cases h
theorem two_ne_one : (2 : Nat) ≠ 1 := by intro h; cases h
theorem three_ne_zero : (3 : Nat) ≠ 0 := by intro h; cases h
theorem three_ne_one : (3 : Nat) ≠ 1 := by intro h; cases h
theorem three_ne_two : (3 : Nat) ≠ 2 := by intro h; cases h
theorem four_ne_zero : (4 : Nat) ≠ 0 := by intro h; cases h
theorem four_ne_one : (4 : Nat) ≠ 1 := by intro h; cases h
theorem four_ne_two : (4 : Nat) ≠ 2 := by intro h; cases h
theorem four_ne_three : (4 : Nat) ≠ 3 := by intro h; cases h

theorem color3_val0 (i : Fin 5) (h : i.val = 0) : (color3 i).val = 0 := by
  unfold color3
  rw [ite_pos h]

theorem color3_val1 (i : Fin 5) (h : i.val = 1) : (color3 i).val = 1 := by
  unfold color3
  have n0 : ¬ i.val = 0 := fun eq => one_ne_zero (h.symm.trans eq)
  rw [ite_neg n0, ite_pos h]

theorem color3_val2 (i : Fin 5) (h : i.val = 2) : (color3 i).val = 0 := by
  unfold color3
  have n0 : ¬ i.val = 0 := fun eq => two_ne_zero (h.symm.trans eq)
  have n1 : ¬ i.val = 1 := fun eq => two_ne_one (h.symm.trans eq)
  rw [ite_neg n0, ite_neg n1, ite_pos h]

theorem color3_val3 (i : Fin 5) (h : i.val = 3) : (color3 i).val = 1 := by
  unfold color3
  have n0 : ¬ i.val = 0 := fun eq => three_ne_zero (h.symm.trans eq)
  have n1 : ¬ i.val = 1 := fun eq => three_ne_one (h.symm.trans eq)
  have n2 : ¬ i.val = 2 := fun eq => three_ne_two (h.symm.trans eq)
  rw [ite_neg n0, ite_neg n1, ite_neg n2, ite_pos h]

theorem color3_val4 (i : Fin 5) (h : i.val = 4) : (color3 i).val = 2 := by
  unfold color3
  have n0 : ¬ i.val = 0 := fun eq => four_ne_zero (h.symm.trans eq)
  have n1 : ¬ i.val = 1 := fun eq => four_ne_one (h.symm.trans eq)
  have n2 : ¬ i.val = 2 := fun eq => four_ne_two (h.symm.trans eq)
  have n3 : ¬ i.val = 3 := fun eq => four_ne_three (h.symm.trans eq)
  rw [ite_neg n0, ite_neg n1, ite_neg n2, ite_neg n3]

theorem color3_explicit :
    (color3 v0).val = 0 ∧ (color3 v1).val = 1 ∧ (color3 v2).val = 0 ∧
    (color3 v3).val = 1 ∧ (color3 v4).val = 2 :=
  ⟨color3_val0 v0 rfl, color3_val1 v1 rfl, color3_val2 v2 rfl,
   color3_val3 v3 rfl, color3_val4 v4 rfl⟩

/-- Numeric colour used by `color3`, indexed by the underlying `Nat`. -/
def colN : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | _ => 2

/-- Equation compiler, not `cases` on a projection: indices stay variables. -/
theorem colN_ne_of_adj : ∀ {i j : Nat}, Adj i j → colN i ≠ colN j
  | _, _, .e01 => zero_ne_one
  | _, _, .e10 => one_ne_zero
  | _, _, .e12 => one_ne_zero
  | _, _, .e21 => zero_ne_one
  | _, _, .e23 => zero_ne_one
  | _, _, .e32 => one_ne_zero
  | _, _, .e34 => one_ne_two
  | _, _, .e43 => two_ne_one
  | _, _, .e40 => two_ne_zero
  | _, _, .e04 => zero_ne_two

theorem color3_val_eq (a : Fin 5) : (color3 a).val = colN a.val := by
  have hv := nat_lt_five a.isLt
  cases hv with
  | inl h => exact (color3_val0 a h).trans (congrArg colN h).symm
  | inr hv =>
    cases hv with
    | inl h => exact (color3_val1 a h).trans (congrArg colN h).symm
    | inr hv =>
      cases hv with
      | inl h => exact (color3_val2 a h).trans (congrArg colN h).symm
      | inr hv =>
        cases hv with
        | inl h => exact (color3_val3 a h).trans (congrArg colN h).symm
        | inr h => exact (color3_val4 a h).trans (congrArg colN h).symm

/-- C5 admits the proper 3-colouring `color3`. -/
theorem color3_proper : Proper C5Edge color3 := by
  intro a b h hab
  have hne : colN a.val ≠ colN b.val := colN_ne_of_adj h
  have heq : colN a.val = colN b.val := by
    rw [← color3_val_eq a, ← color3_val_eq b]
    exact congrArg Fin.val hab
  exact hne heq

theorem c5_proper_3coloring : ∃ ρ : Fin 5 → Fin 3, Proper C5Edge ρ :=
  ⟨color3, color3_proper⟩

/-! ## No proper 2-colouring

Both residue classes of vertex 0 are discharged. The second case is the colour flip.
-/

theorem flip_from_zero {a b : Fin 2} (hne : a ≠ b) (ha : a.val = 0) : b.val = 1 := by
  have hb := nat_lt_two b.isLt
  cases hb with
  | inl h0 => exact False.elim (hne (fin_ext (ha.trans h0.symm)))
  | inr h1 => exact h1

theorem flip_from_one {a b : Fin 2} (hne : a ≠ b) (ha : a.val = 1) : b.val = 0 := by
  have hb := nat_lt_two b.isLt
  cases hb with
  | inl h0 => exact h0
  | inr h1 => exact False.elim (hne (fin_ext (ha.trans h1.symm)))

theorem c5_no_proper_2coloring (c : Fin 5 → Fin 2) : ¬ Proper C5Edge c := by
  intro hp
  have d01 : c v0 ≠ c v1 := hp v0 v1 Adj.e01
  have d12 : c v1 ≠ c v2 := hp v1 v2 Adj.e12
  have d23 : c v2 ≠ c v3 := hp v2 v3 Adj.e23
  have d34 : c v3 ≠ c v4 := hp v3 v4 Adj.e34
  have d40 : c v4 ≠ c v0 := hp v4 v0 Adj.e40
  have hv := nat_lt_two (c v0).isLt
  cases hv with
  | inl h0 =>
    have p1 : (c v1).val = 1 := flip_from_zero d01 h0
    have p2 : (c v2).val = 0 := flip_from_one d12 p1
    have p3 : (c v3).val = 1 := flip_from_zero d23 p2
    have p4 : (c v4).val = 0 := flip_from_one d34 p3
    exact val_ne_of_ne d40 (by rw [p4, h0])
  | inr h1 =>
    have p1 : (c v1).val = 0 := flip_from_one d01 h1
    have p2 : (c v2).val = 1 := flip_from_zero d12 p1
    have p3 : (c v3).val = 0 := flip_from_one d23 p2
    have p4 : (c v4).val = 1 := flip_from_zero d34 p3
    exact val_ne_of_ne d40 (by rw [p4, h1])

theorem c5_no_coloring_two : ¬ ∃ c : Fin 5 → Fin 2, Proper C5Edge c := by
  intro hex
  cases hex with
  | intro c hc => exact c5_no_proper_2coloring c hc

theorem c5_no_coloring_one : ¬ ∃ c : Fin 5 → Fin 1, Proper C5Edge c := by
  intro hex
  cases hex with
  | intro c hc =>
    exact hc v0 v1 Adj.e01 (fin1_unique (c v0) (c v1))

theorem c5_no_coloring_zero : ¬ ∃ c : Fin 5 → Fin 0, Proper C5Edge c := by
  intro hex
  cases hex with
  | intro c _ => exact no_fin0 (c v0)

/-- Widths that admit a proper C5 report. -/
def HasColoring (k : Nat) : Prop :=
  ∃ ρ : Fin 5 → Fin k, Proper C5Edge ρ

/-- Least report width of the 5-cycle. The minimum is witnessed, not searched. -/
def chi_C5 : Nat := 3

theorem not_hasColoring_of_lt_three {k : Nat} (hk : k < 3) : ¬ HasColoring k := by
  have hk' := nat_lt_three hk
  intro hc
  cases hk' with
  | inl h0 =>
    rw [h0] at hc
    exact c5_no_coloring_zero hc
  | inr rest =>
    cases rest with
    | inl h1 =>
      rw [h1] at hc
      exact c5_no_coloring_one hc
    | inr h2 =>
      rw [h2] at hc
      exact c5_no_coloring_two hc

theorem three_le_of_not_lt {k : Nat} (h : ¬ k < 3) : 3 ≤ k :=
  Nat.le_of_not_lt h

/-- Exact minimum report for C5: `chi_C5 = 3` is the least width with a proper colouring. -/
theorem min_k_eq_chi :
    HasColoring chi_C5 ∧ ∀ k, HasColoring k → chi_C5 ≤ k := by
  refine ⟨?exists3, ?least⟩
  · exact c5_proper_3coloring
  · intro k hk
    if hlt : k < 3 then
      exact False.elim (not_hasColoring_of_lt_three hlt hk)
    else
      exact three_le_of_not_lt hlt

/-! ## Single edges -/

/-- The symmetric graph consisting of one undirected edge on numeric endpoints. -/
def OneEdge (u v : Nat) : Fin 5 → Fin 5 → Prop :=
  fun a b => (a.val = u ∧ b.val = v) ∨ (a.val = v ∧ b.val = u)

def colorOne (u : Nat) (i : Fin 5) : Fin 2 :=
  if i.val = u then ⟨0, zero_lt_two⟩ else ⟨1, one_lt_two⟩

theorem colorOne_proper (u v : Nat) (huv : u ≠ v) :
    Proper (OneEdge u v) (colorOne u) := by
  intro a b h hab
  cases h with
  | inl huv' =>
    have ha : colorOne u a = ⟨0, zero_lt_two⟩ := by
      unfold colorOne
      rw [ite_pos huv'.left]
    have nb : ¬ b.val = u := by
      intro hb
      exact huv (huv'.right.symm.trans hb).symm
    have hb : colorOne u b = ⟨1, one_lt_two⟩ := by
      unfold colorOne
      rw [ite_neg nb]
    rw [ha, hb] at hab
    have hv : (⟨0, zero_lt_two⟩ : Fin 2).val = (⟨1, one_lt_two⟩ : Fin 2).val :=
      congrArg Fin.val hab
    cases hv
  | inr hvu =>
    have hb : colorOne u b = ⟨0, zero_lt_two⟩ := by
      unfold colorOne
      rw [ite_pos hvu.right]
    have na : ¬ a.val = u := by
      intro ha
      exact huv (ha.symm.trans hvu.left)
    have ha : colorOne u a = ⟨1, one_lt_two⟩ := by
      unfold colorOne
      rw [ite_neg na]
    rw [ha, hb] at hab
    have hv : (⟨1, one_lt_two⟩ : Fin 2).val = (⟨0, zero_lt_two⟩ : Fin 2).val :=
      congrArg Fin.val hab
    cases hv

theorem single_edge_two (u v : Nat) (huv : u ≠ v) :
    ∃ c : Fin 5 → Fin 2, Proper (OneEdge u v) c :=
  ⟨colorOne u, colorOne_proper u v huv⟩

theorem single_edge_not_one (u v : Nat) (hu : u < 5) (hv : v < 5) (_huv : u ≠ v) :
    ¬ ∃ c : Fin 5 → Fin 1, Proper (OneEdge u v) c := by
  intro hex
  cases hex with
  | intro c hc =>
    have hedge : OneEdge u v ⟨u, hu⟩ ⟨v, hv⟩ := Or.inl ⟨rfl, rfl⟩
    exact hc ⟨u, hu⟩ ⟨v, hv⟩ hedge (fin1_unique _ _)

theorem single_edge_not_zero (u v : Nat) (hu : u < 5) :
    ¬ ∃ c : Fin 5 → Fin 0, Proper (OneEdge u v) c := by
  intro hex
  cases hex with
  | intro c _ => exact no_fin0 (c ⟨u, hu⟩)

theorem single_edge_min_is_two (u v : Nat) (hu : u < 5) (hv : v < 5) (huv : u ≠ v) :
    (∃ c : Fin 5 → Fin 2, Proper (OneEdge u v) c) ∧
      ∀ k, k < 2 → ¬ ∃ c : Fin 5 → Fin k, Proper (OneEdge u v) c := by
  refine ⟨single_edge_two u v huv, ?_⟩
  intro k hk
  have hk' := nat_lt_two hk
  intro hex
  cases hk' with
  | inl h0 =>
    rw [h0] at hex
    exact single_edge_not_zero u v hu hex
  | inr h1 =>
    rw [h1] at hex
    exact single_edge_not_one u v hu hv huv hex

theorem nat_zero_ne_one : (0 : Nat) ≠ 1 := zero_ne_one
theorem nat_one_ne_two : (1 : Nat) ≠ 2 := one_ne_two
theorem nat_two_ne_three : (2 : Nat) ≠ 3 := by intro h; cases h
theorem nat_three_ne_four : (3 : Nat) ≠ 4 := by intro h; cases h
theorem nat_four_ne_zero : (4 : Nat) ≠ 0 := four_ne_zero

theorem edge_01 :
    (∃ c : Fin 5 → Fin 2, Proper (OneEdge 0 1) c) ∧
      ∀ k, k < 2 → ¬ ∃ c : Fin 5 → Fin k, Proper (OneEdge 0 1) c :=
  single_edge_min_is_two 0 1 zero_lt_five one_lt_five nat_zero_ne_one

theorem edge_12 :
    (∃ c : Fin 5 → Fin 2, Proper (OneEdge 1 2) c) ∧
      ∀ k, k < 2 → ¬ ∃ c : Fin 5 → Fin k, Proper (OneEdge 1 2) c :=
  single_edge_min_is_two 1 2 one_lt_five two_lt_five nat_one_ne_two

theorem edge_23 :
    (∃ c : Fin 5 → Fin 2, Proper (OneEdge 2 3) c) ∧
      ∀ k, k < 2 → ¬ ∃ c : Fin 5 → Fin k, Proper (OneEdge 2 3) c :=
  single_edge_min_is_two 2 3 two_lt_five three_lt_five nat_two_ne_three

theorem edge_34 :
    (∃ c : Fin 5 → Fin 2, Proper (OneEdge 3 4) c) ∧
      ∀ k, k < 2 → ¬ ∃ c : Fin 5 → Fin k, Proper (OneEdge 3 4) c :=
  single_edge_min_is_two 3 4 three_lt_five four_lt_five nat_three_ne_four

theorem edge_40 :
    (∃ c : Fin 5 → Fin 2, Proper (OneEdge 4 0) c) ∧
      ∀ k, k < 2 → ¬ ∃ c : Fin 5 → Fin k, Proper (OneEdge 4 0) c :=
  single_edge_min_is_two 4 0 four_lt_five zero_lt_five nat_four_ne_zero

end ReportMinimum

#print axioms ReportMinimum.faithful_iff_proper
#print axioms ReportMinimum.proper_coloring_iff
#print axioms ReportMinimum.color3_proper
#print axioms ReportMinimum.color3_explicit
#print axioms ReportMinimum.c5_no_proper_2coloring
#print axioms ReportMinimum.min_k_eq_chi
#print axioms ReportMinimum.edge_01
#print axioms ReportMinimum.edge_12
#print axioms ReportMinimum.edge_23
#print axioms ReportMinimum.edge_34
#print axioms ReportMinimum.edge_40
#print axioms ReportMinimum.C5Graph
