import Aleph.«1.1.0.0.183.WdpBatch4»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/PairExcessCost.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Pair-level exact change minimum: `n + Σ |excess|` (seed 22)

Source: H3V7N5QF at revision `e38945d`, the core-only package
`lean4_core/Twentysecond/` (files `Basic.lean`, `State.lean`, `Plain.lean`,
`Same.lean`, `Cost.lean`, `Reach.lean`; toolchain 4.33.1 there, rebuilt here on
Lean 4.33.0 core).  Only the pieces the statements below need are reconstructed;
the source's `Swap`, `Rename`, `Merge`, `Undo`, `Record`, the generated sameness
`Gen` and the congruence lemmas are not carried here.

Layer: operational spec.  The module states the exact cost of reaching a result
from the empty state under the four declared kinds of change, and carries three
structural obstructions on that change system (a single change never returns to
its result, the first change can only add a term, the empty result is never
returned to).

## Contents

* `St`: `n` terms written `0 … n − 1` and the assertions as a list of atoms
  `⟨q, x, y⟩` with `q ∈ {r, s}`; the order of the list is not data.
* `Step`: the four changes (add a term, add an assertion between present terms,
  remove an asserted atom, identify two different present terms).
* `plain` / `together`: one pass splits the atom list into the plain part (no
  pair asserted in both relations) and the pairs `xry`, `xsy` taken out
  together.
* `excess G x y : Int`: multiplicity of `x r y` minus multiplicity of `x s y`.
* `Same G H`: equally many terms and rearranged plain parts; `same_iff_excess`
  and `same_iff_same22` (bridge to `WdpBatch4.Same22`, not a second copy of it).
* `phi G = G.n + (plain G.A).length`, and `phi_eq_excess`: on a well-formed
  state `phi G = n + Σ_{x,y < n} |excess G x y|`.
* `Step.phi_le`, `Step.phi_parity`, `Step.not_same`, `reach_plainSt`,
  `fewest_changes`, `shortest_additions`, `reach_criterion`,
  `first_change_adds_term`, `empty_never_returned`.
* Negative fixtures: `two_changes_return` (adding `0r0` then `0s0` to the
  one-term state returns to the start's result, so "no return" holds for one
  change only) and `fixture_phi_lt_size` (on that state the cost is strictly
  below the plain size `n + #atoms`).

## The minimum (`fewest_changes`)

* Task: reach some state of the result of a well-formed state `G` (the same
  result in the sense of `Same`) starting from `empty`.
* Comparison class: all finite `Step` sequences (`Reach empty H k`) built from
  the four kinds of change.
* Cost: the number of changes `k`.
* Value: `phi G`, attained by additions only (`reach_plainSt`) and a lower
  bound for every sequence in the class.

## Admissions

* `reading C-inh` (source `paper/twentysecond/claim_ledger.md`): the ninth
  seed's readings of state, letters and changes are inherited unchanged; this
  is what fixes `St` and the four constructors of `Step`.
* `List.Perm quotient`: two atom lists that are rearrangements of each other
  are one state; `St` keeps a list and every statement about results is made
  up to `List.Perm` (no quotient type is formed).
* The seed's sameness is taken in its fixed-writing plain-part form (reading
  C-J1 of the source) as the definition `Same`; the source's theorem that the
  generated sameness equals `Same` is not reconstructed here.

Core-only: one-occurrence deletion `del` and `perm_of_count` are re-proved
because the core `List.erase` lemmas reach `Classical.choice`.
-/

namespace WitnessedDifference.PairExcessCost

/-! ## Atoms and one-occurrence deletion -/

/-- The two relations of the seed. -/
inductive Rel where
  | r
  | s
  deriving DecidableEq, Repr

/-- The other relation. -/
def Rel.other : Rel → Rel
  | .r => .s
  | .s => .r

@[simp] theorem Rel.other_other (q : Rel) : q.other.other = q := by cases q <;> rfl

theorem Rel.other_ne (q : Rel) : q.other ≠ q := by cases q <;> decide

/-- One assertion `x q y`, uncounted. -/
structure Atom where
  q : Rel
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

/-- The assertion on the same two terms written with the other relation. -/
def Atom.partner (a : Atom) : Atom := ⟨a.q.other, a.x, a.y⟩

@[simp] theorem Atom.partner_partner (a : Atom) : a.partner.partner = a := by
  cases a
  simp [Atom.partner]

theorem Atom.partner_ne (a : Atom) : a.partner ≠ a := by
  intro h
  exact Rel.other_ne a.q (congrArg Atom.q h)

theorem Atom.partner_inj {a b : Atom} (h : a.partner = b.partner) : a = b := by
  have := congrArg Atom.partner h
  simpa using this

theorem Atom.partner_eq_iff {a b : Atom} : a.partner = b ↔ a = b.partner := by
  constructor
  · intro h
    rw [← h, Atom.partner_partner]
  · intro h
    rw [h, Atom.partner_partner]

section Lists

variable {α : Type} [DecidableEq α]

theorem count_cons_if (a b : α) (l : List α) :
    (b :: l).count a = l.count a + (if b = a then 1 else 0) := by
  rw [List.count_cons]
  by_cases h : b = a
  · subst h
    simp
  · simp [h]

theorem count_cons_same (a : α) (l : List α) : (a :: l).count a = l.count a + 1 := by
  rw [count_cons_if]
  simp

theorem count_cons_diff {a b : α} (l : List α) (h : b ≠ a) : (b :: l).count a = l.count a := by
  rw [count_cons_if]
  simp [h]

theorem mem_of_count_pos {a : α} {l : List α} (h : 0 < l.count a) : a ∈ l := List.count_pos_iff.1 h

theorem count_pos_of_mem {a : α} {l : List α} (h : a ∈ l) : 0 < l.count a := List.count_pos_iff.2 h

theorem count_eq_zero_of_not_mem {a : α} {l : List α} (h : a ∉ l) : l.count a = 0 := by
  cases hc : l.count a with
  | zero => rfl
  | succ k => exact absurd (mem_of_count_pos (by omega)) h

theorem eq_nil_of_count_zero {l : List α} (h : ∀ a, l.count a = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons b t =>
    have := h b
    rw [count_cons_same] at this
    omega

/-- The list with its first occurrence of `a` deleted (the list itself if `a` does not occur). -/
def del (a : α) : List α → List α
  | [] => []
  | b :: l => if b = a then l else b :: del a l

theorem del_cons_self (a : α) (l : List α) : del a (a :: l) = l := by simp [del]

theorem del_cons_ne {a b : α} (l : List α) (h : b ≠ a) : del a (b :: l) = b :: del a l := by
  simp [del, h]

theorem count_del_self (a : α) (l : List α) : (del a l).count a = l.count a - 1 := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    by_cases h : b = a
    · subst h
      rw [del_cons_self, count_cons_same]
      omega
    · rw [del_cons_ne _ h, count_cons_diff _ h, count_cons_diff _ h, ih]

theorem count_del_ne {a b : α} (l : List α) (h : b ≠ a) : (del a l).count b = l.count b := by
  induction l with
  | nil => rfl
  | cons c t ih =>
    by_cases hc : c = a
    · subst hc
      rw [del_cons_self, count_cons_diff _ (Ne.symm h)]
    · rw [del_cons_ne _ hc, count_cons_if, count_cons_if, ih]

theorem mem_of_mem_del {a b : α} {l : List α} (h : b ∈ del a l) : b ∈ l := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons c t ih =>
    by_cases hc : c = a
    · subst hc
      rw [del_cons_self] at h
      exact List.mem_cons_of_mem _ h
    · rw [del_cons_ne _ hc] at h
      rcases List.mem_cons.1 h with e | h'
      · exact e ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h')

theorem length_del {a : α} {l : List α} (h : a ∈ l) : (del a l).length + 1 = l.length := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons c t ih =>
    by_cases hc : c = a
    · subst hc
      rw [del_cons_self]
      rfl
    · rw [del_cons_ne _ hc]
      rcases List.mem_cons.1 h with e | h'
      · exact absurd e.symm hc
      · simp only [List.length_cons]
        rw [← ih h']

theorem perm_cons_del {a : α} {l : List α} (h : a ∈ l) : l.Perm (a :: del a l) := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons c t ih =>
    by_cases hc : c = a
    · subst hc
      rw [del_cons_self]
    · rw [del_cons_ne _ hc]
      rcases List.mem_cons.1 h with e | h'
      · exact absurd e.symm hc
      · exact (List.Perm.cons c (ih h')).trans (List.Perm.swap a c _)

/-- Two lists with the same counts are rearrangements of each other (re-proved here without
Classical.choice). -/
theorem perm_of_count : ∀ {l l' : List α}, (∀ a, l.count a = l'.count a) → l.Perm l'
  | [], l', h => by
    rw [eq_nil_of_count_zero (fun a => (h a).symm)]
  | b :: t, l', h => by
    have hb : b ∈ l' := mem_of_count_pos (by rw [← h b, count_cons_same]; omega)
    refine List.Perm.trans ?_ (perm_cons_del hb).symm
    refine List.Perm.cons b (perm_of_count fun a => ?_)
    by_cases e : a = b
    · subst e
      have := h a
      rw [count_cons_same] at this
      rw [count_del_self]
      omega
    · have := h a
      rw [count_cons_diff _ (Ne.symm e)] at this
      rw [count_del_ne _ e, this]

end Lists

/-! ## States and the four changes -/

/-- A state: `n` terms, and the assertions as a list of atoms. -/
structure St where
  n : Nat
  A : List Atom
  deriving DecidableEq, Repr

namespace St

/-- Every assertion is between terms that are there. -/
def WF (G : St) : Prop := ∀ a ∈ G.A, a.x < G.n ∧ a.y < G.n

/-- Terms plus assertions of both relations, counted with multiplicity. -/
def size (G : St) : Nat := G.n + G.A.length

/-- Adding a term. -/
def addTerm (G : St) : St := ⟨G.n + 1, G.A⟩

/-- Adding an assertion: its multiplicity rises by one. -/
def add (G : St) (a : Atom) : St := ⟨G.n, a :: G.A⟩

/-- Removing an assertion: its multiplicity falls by one. -/
def remove (G : St) (a : Atom) : St := ⟨G.n, del a G.A⟩

end St

/-- What is given: no terms, nothing asserted. -/
def empty : St := ⟨0, []⟩

/-- Where term `w` goes when `u` and `v` are identified in a state with `n` terms
(`v` onto `u`, then the last term `n − 1` written in the freed place `v`). -/
def glue (n u v w : Nat) : Nat :=
  if (if w = v then u else w) = n - 1 then v else (if w = v then u else w)

/-- An atom with its terms moved by `f`; the relation is kept. -/
def Atom.mapT (f : Nat → Nat) (a : Atom) : Atom := ⟨a.q, f a.x, f a.y⟩

theorem Atom.mapT_partner (f : Nat → Nat) (a : Atom) : (a.mapT f).partner = a.partner.mapT f := rfl

/-- Identifying `u` and `v` in every assertion of both relations. -/
def St.identify (G : St) (u v : Nat) : St := ⟨G.n - 1, G.A.map (Atom.mapT (glue G.n u v))⟩

theorem glue_lt {n u v w : Nat} (hu : u < n) (hv : v < n) (huv : u ≠ v) (hw : w < n) :
    glue n u v w < n - 1 := by
  unfold glue
  by_cases h1 : w = v
  · simp only [h1, if_true]
    by_cases h2 : u = n - 1
    · simp only [h2, if_true]
      omega
    · simp only [h2, if_false]
      omega
  · simp only [h1, if_false]
    by_cases h2 : w = n - 1
    · simp only [h2, if_true]
      omega
    · simp only [h2, if_false]
      omega

/-- One change of the seed. -/
inductive Step : St → St → Prop
  | addTerm (G : St) : Step G G.addTerm
  | add (G : St) (a : Atom) (hx : a.x < G.n) (hy : a.y < G.n) : Step G (G.add a)
  | remove (G : St) (a : Atom) (h : a ∈ G.A) : Step G (G.remove a)
  | identify (G : St) (u v : Nat) (hu : u < G.n) (hv : v < G.n) (huv : u ≠ v) :
      Step G (G.identify u v)

/-- `Reach G H k`: `H` is reached from `G` by `k` changes. -/
inductive Reach : St → St → Nat → Prop
  | refl (G : St) : Reach G G 0
  | step {G H K : St} {k : Nat} : Reach G H k → Step H K → Reach G K (k + 1)

/-- The two additions. -/
inductive AddStep : St → St → Prop
  | addTerm (G : St) : AddStep G G.addTerm
  | add (G : St) (a : Atom) (hx : a.x < G.n) (hy : a.y < G.n) : AddStep G (G.add a)

/-- `AddReach G H k`: `H` is reached from `G` by `k` additions. -/
inductive AddReach : St → St → Nat → Prop
  | refl (G : St) : AddReach G G 0
  | step {G H K : St} {k : Nat} : AddReach G H k → AddStep H K → AddReach G K (k + 1)

theorem AddStep.step {G H : St} (h : AddStep G H) : Step G H := by
  cases h with
  | addTerm => exact Step.addTerm G
  | add a hx hy => exact Step.add G a hx hy

theorem AddReach.reach {G H : St} {k : Nat} (h : AddReach G H k) : Reach G H k := by
  induction h with
  | refl => exact Reach.refl _
  | step _ st ih => exact Reach.step ih st.step

theorem Reach.trans {G H K : St} {j k : Nat} (h1 : Reach G H j) (h2 : Reach H K k) :
    Reach G K (j + k) := by
  induction h2 with
  | refl => exact h1
  | step _ st ih => exact Reach.step ih st

theorem Reach.single {G H : St} (h : Step G H) : Reach G H 1 := Reach.step (Reach.refl G) h

theorem AddReach.trans {G H K : St} {j k : Nat} (h1 : AddReach G H j) (h2 : AddReach H K k) :
    AddReach G K (j + k) := by
  induction h2 with
  | refl => exact h1
  | step _ st ih => exact AddReach.step ih st

theorem Step.wf {G H : St} (h : Step G H) (hw : G.WF) : H.WF := by
  cases h with
  | addTerm =>
    intro a ha
    have := hw a ha
    exact ⟨by show a.x < G.n + 1; omega, by show a.y < G.n + 1; omega⟩
  | add a hx hy =>
    intro b hb
    rcases List.mem_cons.1 hb with e | hb'
    · subst e
      exact ⟨hx, hy⟩
    · exact hw b hb'
  | remove a _ =>
    intro b hb
    exact hw b (mem_of_mem_del hb)
  | identify u v hu hv huv =>
    intro b hb
    obtain ⟨c, hc, e⟩ := List.mem_map.1 hb
    subst e
    exact ⟨glue_lt hu hv huv (hw c hc).1, glue_lt hu hv huv (hw c hc).2⟩

theorem Reach.wf {G H : St} {k : Nat} (h : Reach G H k) (hw : G.WF) : H.WF := by
  induction h with
  | refl => exact hw
  | step _ st ih => exact st.wf ih

theorem empty_wf : empty.WF := fun _ h => absurd h List.not_mem_nil

/-- Every change moves the size by exactly one: up for the two additions, down for a removal or
an identification. -/
theorem Step.size_step {G H : St} (h : Step G H) :
    (H.size = G.size + 1 ∧ AddStep G H) ∨ H.size + 1 = G.size := by
  cases h with
  | addTerm =>
    left
    exact ⟨by simp [St.size, St.addTerm]; omega, AddStep.addTerm G⟩
  | add a hx hy =>
    left
    exact ⟨by simp [St.size, St.add]; omega, AddStep.add G a hx hy⟩
  | remove a ha =>
    right
    have := length_del ha
    simp only [St.size, St.remove]
    omega
  | identify u v hu hv huv =>
    right
    simp only [St.size, St.identify, List.length_map]
    omega

theorem Reach.size_le {G H : St} {k : Nat} (h : Reach G H k) : H.size ≤ G.size + k := by
  induction h with
  | refl => omega
  | step _ st ih =>
    rcases st.size_step with ⟨e, _⟩ | e <;> omega

/-- A sequence that raises the size by its length is a sequence of additions. -/
theorem Reach.additions {G H : St} {k : Nat} (h : Reach G H k) (e : H.size = G.size + k) :
    AddReach G H k := by
  induction h with
  | refl => exact AddReach.refl _
  | step r st ih =>
    have hr := r.size_le
    rcases st.size_step with ⟨e', ad⟩ | e'
    · exact AddReach.step (ih (by omega)) ad
    · exfalso
      omega

/-- The number of terms stays positive once positive, for every change of a well-formed state. -/
theorem Step.n_pos {G H : St} (h : Step G H) (hw : G.WF) : 0 < H.n := by
  cases h with
  | addTerm => simp [St.addTerm]
  | add a hx _ => show 0 < G.n; omega
  | remove a ha => show 0 < G.n; have := (hw a ha).1; omega
  | identify u v hu hv huv => show 0 < G.n - 1; omega

theorem Reach.n_pos {G H : St} {k : Nat} (h : Reach G H k) (hw : G.WF) (hn : 0 < G.n) :
    0 < H.n := by
  induction h with
  | refl => exact hn
  | step r st _ => exact st.n_pos (r.wf hw)

/-- A well-formed state without terms asserts nothing. -/
theorem eq_empty_of_wf {G : St} (hw : G.WF) (hn : G.n = 0) : G = empty := by
  cases G with
  | mk n A =>
    change n = 0 at hn
    subst hn
    cases A with
    | nil => rfl
    | cons a t =>
      have := (hw a List.mem_cons_self).1
      exact absurd this (Nat.not_lt_zero _)

/-! ## The plain part: pairs asserted together taken out -/

/-- Pairs asserted together: `a`, then `a.partner`, repeated. -/
inductive Together : List Atom → Prop
  | nil : Together []
  | cons (a : Atom) {M : List Atom} : Together M → Together (a :: a.partner :: M)

/-- One atom joins: it takes its partner out of the plain part if the partner is there. -/
def push (a : Atom) (p : List Atom × List Atom) : List Atom × List Atom :=
  if a.partner ∈ p.1 then (del a.partner p.1, a :: a.partner :: p.2) else (a :: p.1, p.2)

/-- The plain part and the pairs taken out. -/
def split : List Atom → List Atom × List Atom
  | [] => ([], [])
  | a :: l => push a (split l)

/-- The plain part of a list of atoms. -/
def plain (l : List Atom) : List Atom := (split l).1

/-- The pairs taken out of a list of atoms. -/
def together (l : List Atom) : List Atom := (split l).2

theorem plain_cons (a : Atom) (l : List Atom) :
    plain (a :: l) = if a.partner ∈ plain l then del a.partner (plain l) else a :: plain l := by
  show (push a (split l)).1 = _
  unfold push plain
  by_cases h : a.partner ∈ (split l).1 <;> simp [h]

theorem together_cons (a : Atom) (l : List Atom) :
    together (a :: l) =
      if a.partner ∈ plain l then a :: a.partner :: together l else together l := by
  show (push a (split l)).2 = _
  unfold push plain together
  by_cases h : a.partner ∈ (split l).1 <;> simp [h]

theorem together_together (l : List Atom) : Together (together l) := by
  induction l with
  | nil => exact Together.nil
  | cons a t ih =>
    rw [together_cons]
    by_cases h : a.partner ∈ plain t
    · simp only [h, if_true]
      exact Together.cons a ih
    · simp only [h, if_false]
      exact ih

theorem perm_split (l : List Atom) : l.Perm (plain l ++ together l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a t ih =>
    rw [plain_cons, together_cons]
    by_cases h : a.partner ∈ plain t
    · simp only [h, if_true]
      have e1 : (plain t).Perm (a.partner :: del a.partner (plain t)) := perm_cons_del h
      have e2 : (plain t ++ together t).Perm
          (a.partner :: (del a.partner (plain t) ++ together t)) :=
        List.Perm.append e1 (List.Perm.refl _)
      refine (List.Perm.cons a (ih.trans e2)).trans ?_
      refine List.Perm.trans ?_ (List.perm_middle).symm
      refine List.Perm.cons a ?_
      exact (List.perm_middle).symm
    · simp only [h, if_false]
      exact List.Perm.cons a ih

theorem Together.count {M : List Atom} (h : Together M) (b : Atom) :
    M.count b = M.count b.partner := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    rw [count_cons_if, count_cons_if, count_cons_if, count_cons_if, ih]
    simp only [Atom.partner_eq_iff, Atom.partner_partner]
    omega

theorem Together.even {M : List Atom} (h : Together M) : ∃ k, M.length = 2 * k := by
  induction h with
  | nil => exact ⟨0, rfl⟩
  | cons a _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, by simp [hk]; omega⟩

theorem Together.map {M : List Atom} (h : Together M) (f : Nat → Nat) :
    Together (M.map (Atom.mapT f)) := by
  induction h with
  | nil => exact Together.nil
  | cons a _ ih =>
    simp only [List.map_cons]
    rw [← Atom.mapT_partner]
    exact Together.cons _ ih

/-- The plain part counts the excess, cut at zero. -/
theorem count_plain (l : List Atom) (b : Atom) :
    (plain l).count b = l.count b - l.count b.partner := by
  induction l generalizing b with
  | nil => rfl
  | cons a t ih =>
    have hne : a ≠ a.partner := fun e => Atom.partner_ne a e.symm
    have ih_a := ih a
    have ih_p := ih a.partner
    rw [Atom.partner_partner] at ih_p
    rw [plain_cons, count_cons_if b a t, count_cons_if b.partner a t]
    by_cases h : a.partner ∈ plain t
    · rw [if_pos h]
      have hpos := count_pos_of_mem h
      by_cases e1 : b = a
      · subst e1
        rw [count_del_ne _ hne, ih_a]
        simp [hne]
        omega
      · by_cases e2 : b = a.partner
        · subst e2
          rw [count_del_self, Atom.partner_partner, ih_p]
          simp [hne]
          omega
        · have e3 : a ≠ b.partner := fun e => e2 (by rw [e, Atom.partner_partner])
          rw [count_del_ne _ e2, ih b]
          simp [Ne.symm e1, e3]
    · rw [if_neg h]
      have hz : (plain t).count a.partner = 0 := count_eq_zero_of_not_mem h
      rw [count_cons_if]
      by_cases e1 : b = a
      · subst e1
        rw [ih_a]
        simp [hne]
        omega
      · by_cases e2 : b = a.partner
        · subst e2
          rw [Atom.partner_partner, ih_p]
          simp [hne]
          omega
        · have e3 : a ≠ b.partner := fun e => e2 (by rw [e, Atom.partner_partner])
          rw [ih b]
          simp [Ne.symm e1, e3]

theorem count_plain_le (l : List Atom) (b : Atom) : (plain l).count b ≤ l.count b := by
  rw [count_plain]
  omega

theorem mem_of_mem_plain {l : List Atom} {b : Atom} (h : b ∈ plain l) : b ∈ l :=
  mem_of_count_pos (Nat.lt_of_lt_of_le (count_pos_of_mem h) (count_plain_le l b))

/-- No pair is asserted in both relations in the plain part. -/
theorem plain_reduced {l : List Atom} {b : Atom} (h : b ∈ plain l) : b.partner ∉ plain l := by
  intro h'
  have c1 := count_pos_of_mem h
  have c2 := count_pos_of_mem h'
  rw [count_plain] at c1 c2
  simp only [Atom.partner_partner] at c2
  omega

/-- Rearranged lists have rearranged plain parts. -/
theorem plain_perm {l l' : List Atom} (h : l.Perm l') : (plain l).Perm (plain l') := by
  apply perm_of_count
  intro b
  rw [count_plain, count_plain, h.count_eq, h.count_eq]

/-- Two lists have rearranged plain parts exactly when they have the same excess at every pair. -/
theorem plain_perm_iff {l l' : List Atom} :
    (plain l).Perm (plain l') ↔
      ∀ b, l.count b + l'.count b.partner = l'.count b + l.count b.partner := by
  constructor
  · intro h b
    have e1 := h.count_eq b
    have e2 := h.count_eq b.partner
    rw [count_plain, count_plain] at e1 e2
    simp only [Atom.partner_partner] at e2
    omega
  · intro h
    apply perm_of_count
    intro b
    rw [count_plain, count_plain]
    have := h b
    omega

theorem plain_append_together {l M : List Atom} (h : Together M) :
    (plain (l ++ M)).Perm (plain l) := by
  apply plain_perm_iff.2
  intro b
  rw [List.count_append, List.count_append, h.count b]
  omega

/-- A list asserting no pair in both relations is its own plain part. -/
theorem plain_eq_self {l : List Atom} (h : ∀ a ∈ l, a.partner ∉ l) : plain l = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ht : ∀ b ∈ t, b.partner ∉ t := fun b hb hp =>
      h b (List.mem_cons_of_mem _ hb) (List.mem_cons_of_mem _ hp)
    have hn : a.partner ∉ plain t := fun m =>
      h a List.mem_cons_self (List.mem_cons_of_mem _ (mem_of_mem_plain m))
    rw [plain_cons, ih ht]
    rw [ih ht] at hn
    simp [hn]

theorem length_split (l : List Atom) : l.length = (plain l).length + (together l).length := by
  rw [(perm_split l).length_eq, List.length_append]

theorem length_plain_le (l : List Atom) : (plain l).length ≤ l.length := by
  rw [length_split l]
  omega

theorem plain_plain (l : List Atom) : plain (plain l) = plain l :=
  plain_eq_self fun _ h => plain_reduced h

theorem plain_map_perm (f : Nat → Nat) (l : List Atom) :
    (plain (l.map (Atom.mapT f))).Perm (plain ((plain l).map (Atom.mapT f))) := by
  have h1 : (l.map (Atom.mapT f)).Perm
      ((plain l).map (Atom.mapT f) ++ (together l).map (Atom.mapT f)) := by
    rw [← List.map_append]
    exact (perm_split l).map _
  exact (plain_perm h1).trans (plain_append_together ((together_together l).map f))

theorem length_plain_map_le (f : Nat → Nat) (l : List Atom) :
    (plain (l.map (Atom.mapT f))).length ≤ (plain l).length := by
  rw [(plain_map_perm f l).length_eq]
  have := length_plain_le ((plain l).map (Atom.mapT f))
  rw [List.length_map] at this
  exact this

/-- The plain part and the list differ by an even number of atoms. -/
theorem plain_parity (l : List Atom) : ∃ k, l.length = (plain l).length + 2 * k := by
  obtain ⟨k, hk⟩ := (together_together l).even
  exact ⟨k, by rw [length_split l, hk]⟩

/-! ## Sameness at a fixed writing and the excess -/

/-- The seed's sameness at a fixed writing: equally many terms, rearranged plain parts. -/
def Same (G H : St) : Prop := G.n = H.n ∧ (plain G.A).Perm (plain H.A)

theorem Same.refl (G : St) : Same G G := ⟨rfl, List.Perm.refl _⟩

theorem Same.symm {G H : St} (h : Same G H) : Same H G := ⟨h.1.symm, h.2.symm⟩

theorem Same.trans {G H K : St} (h1 : Same G H) (h2 : Same H K) : Same G K :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- The excess of `x r y` over `x s y`. -/
def excess (G : St) (x y : Nat) : Int :=
  (G.A.count ⟨.r, x, y⟩ : Int) - (G.A.count ⟨.s, x, y⟩ : Int)

/-- Same result at a fixed writing iff equally many terms and the same excess at every pair. -/
theorem same_iff_excess {G H : St} :
    Same G H ↔ G.n = H.n ∧ ∀ x y, excess G x y = excess H x y := by
  unfold Same excess
  rw [plain_perm_iff]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun x y => ?_⟩
    have := h ⟨.r, x, y⟩
    simp only [Atom.partner, Rel.other] at this
    omega
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun b => ?_⟩
    obtain ⟨q, x, y⟩ := b
    have := h x y
    cases q
    · simp only [Atom.partner, Rel.other]
      omega
    · simp only [Atom.partner, Rel.other]
      omega

/-- Bridge to the batch-4 ledger: `Same` is equal term count together with
`WdpBatch4.Same22` on the two excess functions. -/
theorem same_iff_same22 {G H : St} :
    Same G H ↔ G.n = H.n ∧ WdpBatch4.Same22 (excess G) (excess H) :=
  same_iff_excess

/-- The plain part as a state. -/
def St.plainSt (G : St) : St := ⟨G.n, plain G.A⟩

theorem same_plainSt (G : St) : Same G G.plainSt := ⟨rfl, by rw [St.plainSt, plain_plain]⟩

/-! ## The cost `phi` -/

/-- Terms plus the assertions of the plain part. -/
def phi (G : St) : Nat := G.n + (plain G.A).length

theorem Same.phi {G H : St} (h : Same G H) : phi G = phi H := by
  simp only [PairExcessCost.phi, h.1, h.2.length_eq]

theorem phi_empty : phi empty = 0 := rfl

theorem phi_le_size (G : St) : phi G ≤ G.size := by
  have := length_plain_le G.A
  simp only [PairExcessCost.phi, St.size]
  omega

/-- The size of a state is `phi` plus the atoms of its pairs asserted together. -/
theorem size_eq_phi_add_together (G : St) : G.size = phi G + (together G.A).length := by
  have := length_split G.A
  simp only [PairExcessCost.phi, St.size]
  omega

/-! ### `phi = n + Σ |excess|` -/

/-- `rowSum n g = g 0 + … + g (n − 1)`. -/
def rowSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, g => rowSum k g + g k

/-- Sum of `f x y` over the grid `x, y < n`. -/
def gridSum (n : Nat) (f : Nat → Nat → Nat) : Nat := rowSum n fun x => rowSum n fun y => f x y

theorem rowSum_congr {n : Nat} {g h : Nat → Nat} (e : ∀ x, x < n → g x = h x) :
    rowSum n g = rowSum n h := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [rowSum]
    rw [ih (fun x hx => e x (by omega)), e k (by omega)]

theorem rowSum_add (n : Nat) (g h : Nat → Nat) :
    rowSum n (fun x => g x + h x) = rowSum n g + rowSum n h := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [rowSum, ih]
    omega

theorem rowSum_zero (n : Nat) : rowSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [rowSum, ih]

theorem rowSum_single {n k : Nat} (hk : k < n) :
    rowSum n (fun x => if x = k then 1 else 0) = 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [rowSum]
    by_cases e : k = m
    · subst e
      have : rowSum k (fun x => if x = k then 1 else 0) = 0 := by
        rw [rowSum_congr (h := fun _ => 0) (fun x hx => by simp; omega), rowSum_zero]
      rw [this]
      simp
    · rw [ih (by omega)]
      simp [Ne.symm e]

/-- Atoms at the cell `(x, y)`, both relations. -/
def cell (l : List Atom) (x y : Nat) : Nat := l.count ⟨.r, x, y⟩ + l.count ⟨.s, x, y⟩

theorem atom_ite (q q' : Rel) (ax ay x y : Nat) :
    (if (⟨q, ax, ay⟩ : Atom) = ⟨q', x, y⟩ then 1 else 0 : Nat) =
      if q = q' then (if x = ax then (if y = ay then 1 else 0) else 0) else 0 := by
  by_cases hq : q = q'
  · subst hq
    by_cases hx : x = ax
    · subst hx
      by_cases hy : y = ay
      · subst hy
        rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl]
      · rw [if_neg (fun h => hy (Atom.mk.inj h).2.2.symm), if_pos rfl, if_pos rfl, if_neg hy]
    · rw [if_neg (fun h => hx (Atom.mk.inj h).2.1.symm), if_pos rfl, if_neg hx]
  · rw [if_neg (fun h => hq (Atom.mk.inj h).1), if_neg hq]

theorem cell_cons (a : Atom) (l : List Atom) (x y : Nat) :
    cell (a :: l) x y = cell l x y + (if x = a.x then (if y = a.y then 1 else 0) else 0) := by
  obtain ⟨q, ax, ay⟩ := a
  simp only [cell, count_cons_if]
  rw [atom_ite, atom_ite]
  cases q
  · rw [if_pos (rfl : Rel.r = Rel.r), if_neg (show Rel.r ≠ Rel.s by decide)]
    omega
  · rw [if_neg (show Rel.s ≠ Rel.r by decide), if_pos (rfl : Rel.s = Rel.s)]
    omega

/-- A list of atoms on the grid `x, y < n` has as many atoms as its cells hold. -/
theorem length_eq_gridSum (n : Nat) :
    ∀ l : List Atom, (∀ a ∈ l, a.x < n ∧ a.y < n) → l.length = gridSum n (cell l)
  | [], _ => by
    simp only [gridSum, cell, List.count_nil, Nat.add_zero, rowSum_zero, List.length_nil]
  | a :: t, h => by
    have ih := length_eq_gridSum n t (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha := h a List.mem_cons_self
    simp only [gridSum, cell_cons, rowSum_add]
    have inner : rowSum n (fun x => rowSum n fun y =>
        if x = a.x then (if y = a.y then 1 else 0) else 0) = 1 := by
      rw [rowSum_congr (h := fun x => if x = a.x then 1 else 0)]
      · exact rowSum_single ha.1
      · intro x _
        by_cases e : x = a.x
        · simp only [e, if_true]
          exact rowSum_single ha.2
        · simp only [e, if_false]
          exact rowSum_zero n
    rw [inner, List.length_cons, ih]
    rfl

theorem cell_plain_eq_natAbs (l : List Atom) (x y : Nat) :
    cell (plain l) x y =
      ((l.count ⟨.r, x, y⟩ : Int) - (l.count ⟨.s, x, y⟩ : Int)).natAbs := by
  simp only [cell, count_plain, Atom.partner, Rel.other]
  omega

/-- On a well-formed state the cost is the term count plus the absolute excess summed over the
grid of present terms: `phi G = n + Σ_{x,y < n} |excess G x y|`. -/
theorem phi_eq_excess {G : St} (hw : G.WF) :
    phi G = G.n + gridSum G.n (fun x y => (excess G x y).natAbs) := by
  have h := length_eq_gridSum G.n (plain G.A) (fun a ha => hw a (mem_of_mem_plain ha))
  simp only [PairExcessCost.phi, h, gridSum]
  rw [rowSum_congr (h := fun x => rowSum G.n fun y => (excess G x y).natAbs)]
  intro x _
  exact rowSum_congr (fun y _ => cell_plain_eq_natAbs G.A x y)

/-! ### One change moves `phi` by at most one -/

theorem length_plain_cons (a : Atom) (l : List Atom) :
    (a.partner ∈ plain l ∧ (plain (a :: l)).length + 1 = (plain l).length) ∨
    (a.partner ∉ plain l ∧ (plain (a :: l)).length = (plain l).length + 1) := by
  rw [plain_cons]
  by_cases h : a.partner ∈ plain l
  · left
    rw [if_pos h]
    exact ⟨h, length_del h⟩
  · right
    rw [if_neg h]
    exact ⟨h, rfl⟩

/-- One change raises the cost by at most one. -/
theorem Step.phi_le {G H : St} (st : Step G H) : phi H ≤ phi G + 1 := by
  cases st with
  | addTerm =>
    simp only [PairExcessCost.phi, St.addTerm]
    omega
  | add a _ _ =>
    simp only [PairExcessCost.phi, St.add]
    rcases length_plain_cons a G.A with ⟨_, e⟩ | ⟨_, e⟩ <;> omega
  | remove a ha =>
    simp only [PairExcessCost.phi, St.remove]
    have e := (plain_perm (perm_cons_del ha)).length_eq
    rcases length_plain_cons a (del a G.A) with ⟨_, e'⟩ | ⟨_, e'⟩ <;> omega
  | identify u v hu hv huv =>
    simp only [PairExcessCost.phi, St.identify]
    have := length_plain_map_le (glue G.n u v) G.A
    omega

theorem Reach.phi_le {G H : St} {k : Nat} (h : Reach G H k) : phi H ≤ phi G + k := by
  induction h with
  | refl => omega
  | step _ st ih =>
    have := st.phi_le
    omega

/-- The cost and the size have the same parity. -/
theorem phi_parity_size (G : St) : phi G % 2 = G.size % 2 := by
  obtain ⟨k, hk⟩ := plain_parity G.A
  simp only [PairExcessCost.phi, St.size]
  omega

/-- Every change flips the parity of the cost. -/
theorem Step.phi_parity {G H : St} (st : Step G H) : (phi G + phi H) % 2 = 1 := by
  have h1 := phi_parity_size G
  have h2 := phi_parity_size H
  rcases st.size_step with ⟨e, _⟩ | e <;> omega

/-- No single change returns to the result it started from. -/
theorem Step.not_same {G H : St} (st : Step G H) : ¬ Same G H := by
  intro h
  have := st.phi_parity
  rw [h.phi] at this
  omega

/-! ### Additions reach `phi`, and `phi` is the minimum -/

theorem addReach_terms (n : Nat) : AddReach empty ⟨n, []⟩ n := by
  induction n with
  | zero => exact AddReach.refl _
  | succ m ih => exact AddReach.step ih (AddStep.addTerm ⟨m, []⟩)

theorem addReach_atoms (n : Nat) :
    ∀ L : List Atom, (∀ a ∈ L, a.x < n ∧ a.y < n) → AddReach ⟨n, []⟩ ⟨n, L⟩ L.length
  | [], _ => AddReach.refl _
  | a :: L, h => by
    have r := addReach_atoms n L (fun b hb => h b (List.mem_cons_of_mem _ hb))
    exact AddReach.step r
      (AddStep.add ⟨n, L⟩ a (h a List.mem_cons_self).1 (h a List.mem_cons_self).2)

/-- From the empty state, `phi G` additions reach the plain state of `G`. -/
theorem reach_plainSt {G : St} (hw : G.WF) : AddReach empty G.plainSt (phi G) := by
  have h1 := addReach_terms G.n
  have h2 := addReach_atoms G.n (plain G.A) (fun a ha => hw a (mem_of_mem_plain ha))
  have := AddReach.trans h1 h2
  simpa [PairExcessCost.phi, St.plainSt] using this

/-- The fewest changes from the empty state to the result of a well-formed state `G` is `phi G`.

Task: reach some state `H` with `Same H G`, starting from `empty`.
Comparison class: every finite sequence of `Step` changes (`Reach empty H k`), each change one of
the four declared kinds (add a term, add an assertion, remove an assertion, identify two terms).
Cost: the number of changes `k`.
The statement carries both halves: some state of the result is reached in `phi G` changes, and
every sequence in the class reaching the result has at least `phi G` changes. -/
theorem fewest_changes {G : St} (hw : G.WF) :
    (∃ H, Same H G ∧ Reach empty H (phi G)) ∧
      ∀ H k, Same H G → Reach empty H k → phi G ≤ k := by
  refine ⟨⟨G.plainSt, (same_plainSt G).symm, (reach_plainSt hw).reach⟩, ?_⟩
  intro H k hs r
  have := r.phi_le
  rw [phi_empty, hs.phi] at this
  omega

/-- A sequence from the empty state as short as `phi` of its end is additions only and ends at a
state asserting no pair in both relations. -/
theorem shortest_additions {H : St} {k : Nat} (r : Reach empty H k) (hk : k = phi H) :
    AddReach empty H k ∧ together H.A = [] := by
  have hs := r.size_le
  have hp := phi_le_size H
  have he := size_eq_phi_add_together H
  have hz : empty.size = 0 := rfl
  rw [hz] at hs
  refine ⟨r.additions (by rw [hz]; omega), ?_⟩
  have : (together H.A).length = 0 := by omega
  cases hl : together H.A with
  | nil => rfl
  | cons b t =>
    rw [hl, List.length_cons] at this
    omega

/-! ## Reachability between results -/

/-- Some sequence of changes from `G` ends at a state of `H`'s result. -/
def ReachR (G H : St) : Prop := ∃ k H', Reach G H' k ∧ Same H' H

theorem reach_clear (n : Nat) : ∀ A : List Atom, Reach ⟨n, A⟩ ⟨n, []⟩ A.length
  | [] => Reach.refl _
  | a :: t => by
    have h1 : Reach ⟨n, a :: t⟩ ⟨n, t⟩ 1 := by
      have st := Step.remove ⟨n, a :: t⟩ a List.mem_cons_self
      simp only [St.remove, del_cons_self] at st
      exact Reach.single st
    have := Reach.trans h1 (reach_clear n t)
    simpa [Nat.add_comm] using this

theorem reach_collapse : ∀ m : Nat, Reach ⟨m + 1, []⟩ ⟨1, []⟩ m
  | 0 => Reach.refl _
  | m + 1 => by
    have st := Step.identify ⟨m + 2, []⟩ 0 (m + 1) (by show 0 < m + 2; omega)
      (by show m + 1 < m + 2; omega) (by omega)
    have e : (⟨m + 2, []⟩ : St).identify 0 (m + 1) = ⟨m + 1, []⟩ := rfl
    rw [e] at st
    have := Reach.trans (Reach.single st) (reach_collapse m)
    rw [Nat.add_comm 1 m] at this
    exact this

theorem reach_grow (n : Nat) : ∀ m : Nat, Reach ⟨n, []⟩ ⟨n + m, []⟩ m
  | 0 => Reach.refl _
  | m + 1 => Reach.step (reach_grow n m) (Step.addTerm ⟨n + m, []⟩)

/-- A result reaches another exactly when the other has a term or the first is the empty state. -/
theorem reach_criterion {G H : St} (hG : G.WF) (hH : H.WF) :
    ReachR G H ↔ 0 < H.n ∨ G.n = 0 := by
  constructor
  · rintro ⟨k, H', r, hs⟩
    by_cases h0 : G.n = 0
    · exact Or.inr h0
    · exact Or.inl (hs.1 ▸ r.n_pos hG (by omega))
  · intro h
    by_cases h0 : G.n = 0
    · rw [eq_empty_of_wf hG h0]
      exact ⟨_, _, (reach_plainSt hH).reach, (same_plainSt H).symm⟩
    · have hn : 0 < H.n := by omega
      obtain ⟨m, hm⟩ : ∃ m, G.n = m + 1 := ⟨G.n - 1, by omega⟩
      have r1 : Reach G ⟨G.n, []⟩ G.A.length := by
        cases G with
        | mk n A => exact reach_clear n A
      rw [hm] at r1
      have r2 := Reach.trans r1 (reach_collapse m)
      have r3 := Reach.trans r2 (reach_grow 1 (H.n - 1))
      have e : 1 + (H.n - 1) = H.n := by omega
      rw [e] at r3
      have r4 := Reach.trans r3
        (addReach_atoms H.n (plain H.A) (fun a ha => hH a (mem_of_mem_plain ha))).reach
      exact ⟨_, _, r4, (same_plainSt H).symm⟩

/-- The first change from the empty state can only add a term. -/
theorem first_change_adds_term {H : St} (st : Step empty H) : H = empty.addTerm := by
  cases st with
  | addTerm => rfl
  | add a hx _ => exact absurd hx (Nat.not_lt_zero _)
  | remove a ha => exact absurd ha List.not_mem_nil
  | identify u v hu _ _ => exact absurd hu (Nat.not_lt_zero _)

/-- The empty result is never returned to from a well-formed state with a term. -/
theorem empty_never_returned {G : St} (hG : G.WF) (g : 0 < G.n) : ¬ ReachR G empty := by
  intro h
  rcases (reach_criterion hG empty_wf).1 h with e | e
  · exact absurd e (by decide)
  · omega

/-! ## Negative fixtures -/

/-- One term, nothing asserted. -/
def oneTerm : St := ⟨1, []⟩

/-- `oneTerm` with `0 r 0` and then `0 s 0` added. -/
def pairState : St := (oneTerm.add ⟨.r, 0, 0⟩).add ⟨.s, 0, 0⟩

/-- Two changes can return to the start's result: adding `0r0` then `0s0` to `oneTerm` lands in
the result of `oneTerm`, so `Step.not_same` does not extend to two changes. -/
theorem two_changes_return : Reach oneTerm pairState 2 ∧ Same pairState oneTerm := by
  refine ⟨?_, ?_⟩
  · have s1 := Step.add oneTerm ⟨.r, 0, 0⟩ (by decide) (by decide)
    have s2 := Step.add (oneTerm.add ⟨.r, 0, 0⟩) ⟨.s, 0, 0⟩ (by decide) (by decide)
    exact Reach.step (Reach.single s1) s2
  · have e : plain pairState.A = [] := by decide
    refine ⟨rfl, ?_⟩
    rw [e]
    exact List.Perm.refl _

/-- On `pairState` the cost is strictly below the size: `phi = 1 < 3 = size`. -/
theorem fixture_phi_lt_size : phi pairState < pairState.size ∧ phi pairState = 1 := by
  decide

end WitnessedDifference.PairExcessCost
