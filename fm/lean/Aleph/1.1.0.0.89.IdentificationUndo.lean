import Aleph.«1.1.0.0.175.TwoRelationChangeCost»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/IdentificationUndo.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# An identification is undone by one change exactly when one of its terms is bare

Source: H3V7N5QF at revision `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`:
`lean4/Tenth/Step.lean` (`leftoverOf`, `leftover_addTerm`, `leftover_addAssertion`,
`leftover_remove`, `clears_remove`, `identify_twoEmpty_restored`, `leftover_identify_twoEmpty`),
`lean4/Tenth/State.lean` (`remove_add_of_pos`, `addTerm_identify_twoEmpty`),
`paper/tenth/paper.md` (D8 and open item O1), `code/tenth/invariants.py` (`bare_criterion`),
`lean4/Twelfth/Step.lean` (`nonempty_not_restored`, `empty_record_restored_by_addTerm`).
The legacy files are Mathlib based and noncomputable; the central criterion D8 was only
checked by a program there (open item O1).  This module derives it in Lean 4.33.0 core on the
state `St` and the four changes `Step` of `WitnessedDifference.PairExcessCost` (through
`WitnessedDifference.TwoRelationChangeCost`, which it imports for the size count `addStep_size`),
and does not restate what those modules carry.

Layer: formal distinction (a finite change system on states; no performed witnessing).

## Contents

* `Renaming K G`: `G` is `K` with its terms renamed by a bijection of the terms `0 .. n-1` (given
  with an explicit inverse), the assertions listed in any order.  `Undone G H`: some state `K`
  with `Step H K` is a renaming of `G`.  `Bare G u`: `u` occurs in no assertion of either relation.
* `Leftover.holds`: the classification of one change `G -> H` under the chosen reading C-L1.
  `addition_nothing_left`: an addition leaves nothing (the size rises by one, so neither of the
  other two outcomes holds).  `removal_clearable`: a removal of an asserted atom of a well-formed
  state leaves a leftover cleared by re-adding it; `removal_needs_wf` is the decided countermodel
  for the hypothesis `G.WF`.
* `undone_identify_iff_bare`: **the criterion.**  For terms `u ≠ v` of a state (no
  well-formedness needed), the identification of `u` and `v` is undone by one later change, up to
  renaming, exactly when `u` or `v` is bare.  Both directions are derived.  The direction
  "bare implies undone" (`undone_of_bare`) exhibits the change (adding a term) and the renaming
  (one or two transpositions of terms).  The direction "undone implies bare"
  (`bare_of_undone`) uses that only adding a term raises the term count (so the undoing change
  is an addition of a term), that the identification sends `u` and `v` to the same term, and a
  count of distinct terms in the endpoint list (`ndist`, invariant under reordering and under
  renaming, lowered by two touched terms that coincide).  This is a different route from the
  legacy bare-count argument of D8; the statement is the same.
* `identify_clearable_iff`, `identify_uncleared_iff`: the leftover classification of an
  identification, read off the criterion.
* `exact_undo_gives_bare`: exact restoration (`Step (G.identify u v) G`) is a renaming with the
  identity, so it also forces a bare term.
* Fixtures: `twoEmpty_identify_restored` (the empty two-term state identified is the one-term state
  and adding a term gives the state back exactly), `twoBetween_not_undone` (identifying `0, 1` in
  the state with the single assertion `0 r 1` is not undone, exactly or up to renaming).

## Exact and up to renaming

Exact: `twoEmpty_identify_restored`, the equality `Step (G.identify u v) G` in
`exact_undo_gives_bare` and in `twoBetween_not_undone` (first conjunct), and the addition and
removal statements (the removal is cleared up to the order of the assertion list, which `Renaming`
ignores).  Up to renaming: `undone_identify_iff_bare` and `identify_clearable_iff`.

## Admissions

* `S0_lean_core_host`: Lean 4.33.0 core only.
* `M3_step_history_dynamics`: the four changes of `PairExcessCost.Step` and sequences of them.
* Chosen reading C-L1 (chosen, not derived): "cleared" means undone by ONE later change.  A
  leftover that needs two changes is not cleared here.
* Chosen carrier: `St` (a term count and a list of atoms); the identification is the sum reading
  of `PairExcessCost` (every atom kept).  `DecidableEq` on `Atom` and `St` (derived there).
* Chosen notion of renaming: bijection of `0 .. n-1` with its inverse supplied, any list order
  of the assertions.  The legacy uses `Equiv.Perm` of all terms and multiplicity functions.

## Differences from the source

* Restated on lists: the multiplicities of the legacy are the list order here; the order is
  ignored by `Renaming`, as the multiplicity function ignores it.
* The legacy classification `leftoverOf` is a noncomputable function using `Classical`; here
  `Leftover.holds` is a relation.  Totality of the classification (one of the three outcomes
  holds for every change) needs excluded middle on `Undone`, which is outside the allowed
  axioms, so it is not stated; pairwise exclusivity is (`outcomes_exclusive_nl_cl`,
  `outcomes_exclusive_cl_un`, `removal_only_clearable`); its three cases are carried
  (`addition_nothing_left`, `removal_clearable`, `identify_clearable_iff`, `identify_uncleared_iff`).
* The criterion is stated without well-formedness of the start state (the spec states it on a
  WF state); a hypothesis not used is dropped.  For a state with terms outside `0 .. n-1` the
  bijection of `Renaming` constrains only `0 .. n-1`; such terms are left as they are.  The
  hypothesis `u ≠ v` is needed: `identify_same_needs_distinct` is the decided countermodel.  `removal_clearable` does use `G.WF`.
* The legacy `identify_twoEmpty_restored` is already an exact equality; the `Equiv.refl` is in the
  legacy `leftover_identify_twoEmpty`.  Here both are carried as exact (`twoEmpty_identify_restored`).
* This discharges the tenth seed's obligation O1 (the Lean statement of D8), both directions.

## Not carried, open or owed

* Totality of the leftover classification as a function; the legacy swap statement O2; the
  python comparison of the legacy program with the criterion (not run here).
* Restoration by two or more changes (C-L2) is not stated.
* Parent nodes IMG-09 (constructor theory, erasure) is mentioned in text only; no reading of
  irreversibility is carried.
-/

namespace WitnessedDifference.IdentificationUndo

open WitnessedDifference.PairExcessCost

/-! ## Transpositions of terms -/

/-- Exchange the terms `a` and `b`. -/
def swp (a b x : Nat) : Nat := if x = a then b else if x = b then a else x

theorem swp_swp (a b x : Nat) : swp a b (swp a b x) = x := by
  unfold swp
  repeat' split
  all_goals omega

theorem swp_lt {a b n x : Nat} (ha : a < n) (hb : b < n) (hx : x < n) : swp a b x < n := by
  unfold swp
  repeat' split
  all_goals omega

/-! ## Renaming, bareness, undoing -/

/-- `f` and `g` are inverse bijections of the terms `0 .. n-1`. -/
def Iso (n : Nat) (f g : Nat → Nat) : Prop :=
  ∀ x, x < n → f x < n ∧ g x < n ∧ g (f x) = x ∧ f (g x) = x

/-- `G` is `K` with its terms renamed by a bijection of the terms (the assertions in any order). -/
def Renaming (K G : St) : Prop :=
  K.n = G.n ∧ ∃ f g : Nat → Nat, Iso K.n f g ∧ G.A.Perm (K.A.map (Atom.mapT f))

/-- `u` occurs in no assertion of either relation, as either term of the pair. -/
def Bare (G : St) (u : Nat) : Prop := ∀ a ∈ G.A, a.x ≠ u ∧ a.y ≠ u

/-- The change `G -> H` is cleared by one later change: some `K` one change after `H` is `G` up
to renaming (reading C-L1). -/
def Undone (G H : St) : Prop := ∃ K, Step H K ∧ Renaming K G

theorem Renaming.refl (G : St) : Renaming G G := by
  refine ⟨rfl, id, id, fun x hx => ⟨hx, hx, rfl, rfl⟩, ?_⟩
  have e : ∀ l : List Atom, l.map (Atom.mapT id) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      cases a
      simp only [List.map_cons, Atom.mapT, id]
      exact congrArg _ ih
  rw [e]

/-! ## Distinct terms of a list -/

/-- The number of distinct entries of a list of terms. -/
def ndist : List Nat → Nat
  | [] => 0
  | a :: l => if a ∈ l then ndist l else ndist l + 1

theorem ndist_perm {l l' : List Nat} (h : l.Perm l') : ndist l = ndist l' := by
  induction h with
  | nil => rfl
  | @cons x l1 l2 p ih =>
    have hm : x ∈ l1 ↔ x ∈ l2 := p.mem_iff
    simp only [ndist]
    by_cases hx : x ∈ l1
    · rw [if_pos hx, if_pos (hm.1 hx), ih]
    · rw [if_neg hx, if_neg (fun h => hx (hm.2 h)), ih]
  | swap x y l =>
    by_cases hxy : x = y
    · subst hxy
      rfl
    · have hyx : y ≠ x := fun h => hxy h.symm
      by_cases hx : x ∈ l <;> by_cases hy : y ∈ l <;> simp [ndist, hx, hy, hxy, hyx]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem ndist_map_le (h : Nat → Nat) : ∀ l : List Nat, ndist (l.map h) ≤ ndist l
  | [] => Nat.le_refl _
  | a :: l => by
    have ih := ndist_map_le h l
    simp only [List.map_cons, ndist]
    by_cases ha : a ∈ l
    · rw [if_pos ha, if_pos (List.mem_map_of_mem ha)]
      exact ih
    · rw [if_neg ha]
      repeat' split
      all_goals omega

/-- Two different terms of the list with the same image lower the number of distinct entries. -/
theorem ndist_map_lt (h : Nat → Nat) {u v : Nat} (huv : u ≠ v) (e : h u = h v) :
    ∀ l : List Nat, u ∈ l → v ∈ l → ndist (l.map h) < ndist l
  | [], hu, _ => absurd hu List.not_mem_nil
  | a :: l, hu, hv => by
    have hle := ndist_map_le h l
    simp only [List.map_cons, ndist]
    rcases List.mem_cons.1 hu with eu | hu'
    · -- u = a, so v is in the tail
      have hv' : v ∈ l := by
        rcases List.mem_cons.1 hv with ev | hv'
        · exact absurd (eu.trans ev.symm) huv
        · exact hv'
      have hh : h a ∈ l.map h := by
        rw [← eu, e]
        exact List.mem_map_of_mem hv'
      rw [if_pos hh]
      by_cases ha : a ∈ l
      · rw [if_pos ha]
        exact Nat.lt_of_le_of_lt (Nat.le_refl _) (ndist_map_lt h huv e l (eu ▸ ha) hv')
      · rw [if_neg ha]
        omega
    · rcases List.mem_cons.1 hv with ev | hv'
      · -- v = a, so u is in the tail
        have hh : h a ∈ l.map h := by
          rw [← ev, ← e]
          exact List.mem_map_of_mem hu'
        rw [if_pos hh]
        by_cases ha : a ∈ l
        · rw [if_pos ha]
          exact ndist_map_lt h huv e l hu' (ev ▸ ha)
        · rw [if_neg ha]
          omega
      · have ih := ndist_map_lt h huv e l hu' hv'
        by_cases ha : a ∈ l
        · rw [if_pos ha, if_pos (List.mem_map_of_mem ha)]
          exact ih
        · rw [if_neg ha]
          repeat' split
          all_goals omega

/-! ## The endpoint list of the assertions -/

/-- Both terms of every assertion, in order. -/
def ends : List Atom → List Nat
  | [] => []
  | a :: l => a.x :: a.y :: ends l

theorem ends_map (f : Nat → Nat) : ∀ l : List Atom, ends (l.map (Atom.mapT f)) = (ends l).map f
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, ends, Atom.mapT]
    rw [ends_map f l]

theorem ends_perm {l l' : List Atom} (h : l.Perm l') : (ends l).Perm (ends l') := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons x _ ih => exact List.Perm.cons _ (List.Perm.cons _ ih)
  | swap x y l =>
    simp only [ends]
    have s1 : (y.x :: y.y :: x.x :: x.y :: ends l).Perm (y.x :: x.x :: y.y :: x.y :: ends l) :=
      List.Perm.cons _ (List.Perm.swap _ _ _)
    have s2 : (y.x :: x.x :: y.y :: x.y :: ends l).Perm (x.x :: y.x :: y.y :: x.y :: ends l) :=
      List.Perm.swap _ _ _
    have s3 : (x.x :: y.x :: y.y :: x.y :: ends l).Perm (x.x :: y.x :: x.y :: y.y :: ends l) :=
      List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))
    have s4 : (x.x :: y.x :: x.y :: y.y :: ends l).Perm (x.x :: x.y :: y.x :: y.y :: ends l) :=
      List.Perm.cons _ (List.Perm.swap _ _ _)
    exact s1.trans (s2.trans (s3.trans s4))
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem bare_iff_not_mem_ends {G : St} {u : Nat} : Bare G u ↔ u ∉ ends G.A := by
  have key : ∀ A : List Atom, (∀ a ∈ A, a.x ≠ u ∧ a.y ≠ u) ↔ u ∉ ends A := by
    intro A
    induction A with
    | nil => exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ a ha => absurd ha List.not_mem_nil⟩
    | cons a t ih =>
      simp only [ends, List.mem_cons]
      constructor
      · intro hall h
        have h1 := hall a (Or.inl rfl)
        rcases h with h | h | h
        · exact h1.1 h.symm
        · exact h1.2 h.symm
        · exact (ih.1 (fun b hb => hall b (Or.inr hb))) h
      · intro h b hb
        rcases hb with hb | hb
        · subst hb
          exact ⟨fun e => h (Or.inl e.symm), fun e => h (Or.inr (Or.inl e.symm))⟩
        · exact (ih.2 (fun e => h (Or.inr (Or.inr e)))) b hb
  exact key G.A

/-! ## Gluing -/

/-- The identification sends `u` and `v` to the same term. -/
theorem glue_same {n u v : Nat} (huv : u ≠ v) : glue n u v u = glue n u v v := by
  unfold glue
  simp only [huv, if_true, if_false]
  repeat' split
  all_goals rfl

/-! ## The criterion -/

/-- With `u` bare, the renaming that restores the state after identifying and adding a term:
`u -> v`, `v -> n-1`, `n-1 -> u` (a product of two transpositions). -/
def backU (n u v : Nat) (x : Nat) : Nat := swp u v (swp v (n - 1) x)

def fwdU (n u v : Nat) (x : Nat) : Nat := swp v (n - 1) (swp u v x)

theorem backU_glue {n u v w : Nat} (hu : u < n) (hv : v < n) (huv : u ≠ v) (hw : w ≠ u) :
    backU n u v (glue n u v w) = w := by
  unfold backU glue swp
  repeat' split
  all_goals omega

theorem backV_glue {n u v w : Nat} (hu : u < n) (hv : v < n) (huv : u ≠ v) (hw : w ≠ v) :
    swp v (n - 1) (glue n u v w) = w := by
  unfold glue swp
  repeat' split
  all_goals omega

/-- The restoring renaming, as a structure the criterion uses. -/
theorem iso_swp {n a b : Nat} (ha : a < n) (hb : b < n) : Iso n (swp a b) (swp a b) :=
  fun _ hx => ⟨swp_lt ha hb hx, swp_lt ha hb hx, swp_swp _ _ _, swp_swp _ _ _⟩

theorem iso_backU {n u v : Nat} (hu : u < n) (hv : v < n) :
    Iso n (backU n u v) (fwdU n u v) := by
  have hm : n - 1 < n := by omega
  intro x hx
  refine ⟨swp_lt hu hv (swp_lt hv hm hx), swp_lt hv hm (swp_lt hu hv hx), ?_, ?_⟩
  · unfold backU fwdU
    rw [swp_swp, swp_swp]
  · unfold backU fwdU
    rw [swp_swp, swp_swp]

/-- The list of assertions after identifying and re-adding a term, renamed by `f`, is the
original list when `f` undoes the gluing on every term that occurs. -/
theorem map_glue_back (n u v : Nat) (f : Nat → Nat) (A : List Atom)
    (h : ∀ a ∈ A, f (glue n u v a.x) = a.x ∧ f (glue n u v a.y) = a.y) :
    (A.map (Atom.mapT (glue n u v))).map (Atom.mapT f) = A := by
  induction A with
  | nil => rfl
  | cons a t ih =>
    have ha := h a List.mem_cons_self
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    cases a
    simp only [List.map_cons, Atom.mapT] at ha ht ⊢
    rw [ha.1, ha.2, ht]

/-- If `u` is bare, the identification of `u` and `v` is undone by adding a term. -/
theorem undone_of_bare_left {G : St} {u v : Nat} (hu : u < G.n) (hv : v < G.n) (huv : u ≠ v)
    (hb : Bare G u) : Undone G (G.identify u v) := by
  refine ⟨(G.identify u v).addTerm, Step.addTerm _, ?_, backU G.n u v, fwdU G.n u v,
    ?_, ?_⟩
  · show G.n - 1 + 1 = G.n
    omega
  · exact (by
      show Iso (G.n - 1 + 1) _ _
      have : G.n - 1 + 1 = G.n := by omega
      rw [this]
      exact iso_backU hu hv)
  · show G.A.Perm ((G.A.map (Atom.mapT (glue G.n u v))).map (Atom.mapT (backU G.n u v)))
    rw [map_glue_back G.n u v (backU G.n u v) G.A
      (fun a ha => ⟨backU_glue hu hv huv (hb a ha).1, backU_glue hu hv huv (hb a ha).2⟩)]

/-- If `v` is bare, the identification of `u` and `v` is undone by adding a term. -/
theorem undone_of_bare_right {G : St} {u v : Nat} (hu : u < G.n) (hv : v < G.n) (huv : u ≠ v)
    (hb : Bare G v) : Undone G (G.identify u v) := by
  refine ⟨(G.identify u v).addTerm, Step.addTerm _, ?_, swp v (G.n - 1), swp v (G.n - 1),
    ?_, ?_⟩
  · show G.n - 1 + 1 = G.n
    omega
  · show Iso (G.n - 1 + 1) _ _
    have : G.n - 1 + 1 = G.n := by omega
    rw [this]
    exact iso_swp hv (by omega)
  · show G.A.Perm ((G.A.map (Atom.mapT (glue G.n u v))).map (Atom.mapT (swp v (G.n - 1))))
    rw [map_glue_back G.n u v (swp v (G.n - 1)) G.A
      (fun a ha => ⟨backV_glue hu hv huv (hb a ha).1, backV_glue hu hv huv (hb a ha).2⟩)]

theorem undone_of_bare {G : St} {u v : Nat} (hu : u < G.n) (hv : v < G.n) (huv : u ≠ v)
    (hb : Bare G u ∨ Bare G v) : Undone G (G.identify u v) :=
  hb.elim (undone_of_bare_left hu hv huv) (undone_of_bare_right hu hv huv)

/-- Only adding a term can undo an identification: the term count of the result is the start's. -/
theorem undoing_step_is_addTerm {G : St} {u v : Nat} (hu : u < G.n) {K : St}
    (st : Step (G.identify u v) K) (hn : K.n = G.n) :
    K = (G.identify u v).addTerm := by
  have e : (G.identify u v).n = G.n - 1 := rfl
  generalize G.identify u v = G' at st e
  cases st with
  | addTerm => rfl
  | add a _ _ =>
    have : (G'.add a).n = G'.n := rfl
    omega
  | remove a _ =>
    have : (G'.remove a).n = G'.n := rfl
    omega
  | identify p q _ _ _ =>
    have : (G'.identify p q).n = G'.n - 1 := rfl
    omega

/-- If the identification of `u` and `v` is undone by one change, up to renaming, then `u` or `v`
is bare. -/
theorem bare_of_undone {G : St} {u v : Nat} (hu : u < G.n) (huv : u ≠ v)
    (h : Undone G (G.identify u v)) : Bare G u ∨ Bare G v := by
  obtain ⟨K, st, hn, f, g, _, hP⟩ := h
  have hK := undoing_step_is_addTerm hu st hn
  have hA : K.A = G.A.map (Atom.mapT (glue G.n u v)) := by rw [hK]; rfl
  rw [hA, List.map_map] at hP
  have hE := ndist_perm (ends_perm hP)
  have hc : (Atom.mapT f) ∘ (Atom.mapT (glue G.n u v)) =
      Atom.mapT (fun x => f (glue G.n u v x)) := by
    funext a
    rfl
  rw [hc, ends_map] at hE
  rcases Decidable.em (u ∈ ends G.A) with hmu | hmu
  · rcases Decidable.em (v ∈ ends G.A) with hmv | hmv
    · exfalso
      have := ndist_map_lt (fun x => f (glue G.n u v x)) huv (by simp only [glue_same huv])
        (ends G.A) hmu hmv
      omega
    · exact Or.inr (bare_iff_not_mem_ends.2 hmv)
  · exact Or.inl (bare_iff_not_mem_ends.2 hmu)

/-- **An identification is undone by one change, up to renaming, iff a term is bare.**  For
terms `u ≠ v` of a state: some single change after identifying `u` and `v` gives back the state
up to renaming of its terms (and order of its assertions) exactly when `u` or `v` occurs in no
assertion of either relation. -/
theorem undone_identify_iff_bare {G : St} {u v : Nat} (hu : u < G.n) (hv : v < G.n)
    (huv : u ≠ v) : Undone G (G.identify u v) ↔ Bare G u ∨ Bare G v :=
  ⟨bare_of_undone hu huv, undone_of_bare hu hv huv⟩

/-- Exact restoration is restoration up to renaming, so it also forces a bare term. -/
theorem exact_undo_gives_bare {G : St} {u v : Nat} (hu : u < G.n) (huv : u ≠ v)
    (h : Step (G.identify u v) G) : Bare G u ∨ Bare G v :=
  bare_of_undone hu huv ⟨G, h, Renaming.refl G⟩

/-! ## The leftover classification (reading C-L1) -/

/-- Leftover outcomes of a change `G -> H`: nothing left (the size rose), a leftover cleared by
one later change, a leftover no one later change clears. -/
inductive Leftover where
  | nothingLeft
  | clearable
  | uncleared

/-- The outcome holds for the change from `G` to `H`. -/
def Leftover.holds : Leftover → St → St → Prop
  | .nothingLeft, G, H => H.size = G.size + 1
  | .clearable, G, H => H.size + 1 = G.size ∧ Undone G H
  | .uncleared, G, H => H.size + 1 = G.size ∧ ¬ Undone G H

/-- An addition leaves nothing, and neither of the other two outcomes holds. -/
theorem addition_nothing_left {G H : St} (h : AddStep G H) :
    Leftover.holds .nothingLeft G H ∧ ¬ Leftover.holds .clearable G H ∧
      ¬ Leftover.holds .uncleared G H := by
  have e := TwoRelationChangeCost.addStep_size h
  exact ⟨e, fun c => by have := c.1; omega, fun c => by have := c.1; omega⟩

/-- A removal of an asserted atom of a well-formed state leaves a leftover cleared by adding the
atom again. -/
theorem removal_clearable {G : St} (hw : G.WF) {a : Atom} (ha : a ∈ G.A) :
    Leftover.holds .clearable G (G.remove a) := by
  refine ⟨?_, (G.remove a).add a, Step.add _ a (hw a ha).1 (hw a ha).2, rfl, id, id,
    fun x hx => ⟨hx, hx, rfl, rfl⟩, ?_⟩
  · have := length_del ha
    simp only [St.size, St.remove]
    omega
  · have e : ∀ l : List Atom, l.map (Atom.mapT id) = l := by
      intro l
      induction l with
      | nil => rfl
      | cons b t ih =>
        cases b
        simp only [List.map_cons, Atom.mapT, id]
        rw [ih]
    show G.A.Perm (((G.remove a).add a).A.map (Atom.mapT id))
    rw [e]
    exact perm_cons_del ha

/-- Nothing left and clearable exclude each other. -/
theorem outcomes_exclusive_nl_cl {G H : St} :
    ¬ (Leftover.holds .nothingLeft G H ∧ Leftover.holds .clearable G H) :=
  fun ⟨a, b⟩ => by
    have := b.1
    simp only [Leftover.holds] at a
    omega

/-- Clearable and uncleared exclude each other. -/
theorem outcomes_exclusive_cl_un {G H : St} :
    ¬ (Leftover.holds .clearable G H ∧ Leftover.holds .uncleared G H) :=
  fun ⟨a, b⟩ => b.2 a.2

/-- A removal of an asserted atom of a well-formed state is neither nothing-left nor uncleared. -/
theorem removal_only_clearable {G : St} (hw : G.WF) {a : Atom} (ha : a ∈ G.A) :
    ¬ Leftover.holds .nothingLeft G (G.remove a) ∧ ¬ Leftover.holds .uncleared G (G.remove a) :=
  ⟨fun h => outcomes_exclusive_nl_cl ⟨h, removal_clearable hw ha⟩,
    fun h => outcomes_exclusive_cl_un ⟨removal_clearable hw ha, h⟩⟩

/-- A removal that is not of a well-formed state need not be cleared: the state with no term and
the atom `0 r 0` loses it and no one change restores it. -/
theorem removal_needs_wf :
    ¬ (⟨0, [⟨.r, 0, 0⟩]⟩ : St).WF ∧
      ¬ Undone ⟨0, [⟨.r, 0, 0⟩]⟩ ((⟨0, [⟨.r, 0, 0⟩]⟩ : St).remove ⟨.r, 0, 0⟩) := by
  refine ⟨fun h => absurd (h ⟨.r, 0, 0⟩ (by simp)).1 (by decide), ?_⟩
  rintro ⟨K, st, hn, _⟩
  have e : (⟨0, [⟨.r, 0, 0⟩]⟩ : St).remove ⟨.r, 0, 0⟩ = ⟨0, []⟩ := by decide
  rw [e] at st
  have h0 : (⟨0, []⟩ : St).n = 0 := rfl
  have h1 : (⟨0, [⟨.r, 0, 0⟩]⟩ : St).n = 0 := rfl
  cases st with
  | addTerm => simp only [St.addTerm] at hn; omega
  | add a hx _ => omega
  | remove a h => exact absurd h List.not_mem_nil
  | identify p q hp _ _ => omega

/-- An identification leaves a leftover (the size drops by one), cleared exactly when a
term is bare. -/
theorem identify_clearable_iff {G : St} {u v : Nat} (hu : u < G.n) (hv : v < G.n)
    (huv : u ≠ v) : Leftover.holds .clearable G (G.identify u v) ↔ Bare G u ∨ Bare G v := by
  have hs : (G.identify u v).size + 1 = G.size := by
    simp only [St.size, St.identify, List.length_map]
    omega
  exact ⟨fun h => (undone_identify_iff_bare hu hv huv).1 h.2,
    fun h => ⟨hs, (undone_identify_iff_bare hu hv huv).2 h⟩⟩

/-- The identification is left uncleared exactly when neither term is bare. -/
theorem identify_uncleared_iff {G : St} {u v : Nat} (hu : u < G.n) (hv : v < G.n)
    (huv : u ≠ v) : Leftover.holds .uncleared G (G.identify u v) ↔ ¬ (Bare G u ∨ Bare G v) := by
  have hs : (G.identify u v).size + 1 = G.size := by
    simp only [St.size, St.identify, List.length_map]
    omega
  exact ⟨fun h c => h.2 ((undone_identify_iff_bare hu hv huv).2 c),
    fun h => ⟨hs, fun c => h ((undone_identify_iff_bare hu hv huv).1 c)⟩⟩

/-! ## Fixtures -/

/-- The hypothesis `u ≠ v` of the criterion is needed: with `u = v = 0` in the one-term state
with the assertion `0 r 0`, adding a term gives the state back, yet the term is not bare. -/
theorem identify_same_needs_distinct :
    Undone (⟨1, [⟨.r, 0, 0⟩]⟩ : St) ((⟨1, [⟨.r, 0, 0⟩]⟩ : St).identify 0 0) ∧
      ¬ (Bare (⟨1, [⟨.r, 0, 0⟩]⟩ : St) 0 ∨ Bare (⟨1, [⟨.r, 0, 0⟩]⟩ : St) 0) := by
  have e : ((⟨1, [⟨.r, 0, 0⟩]⟩ : St).identify 0 0).addTerm = ⟨1, [⟨.r, 0, 0⟩]⟩ := by decide
  refine ⟨⟨_, Step.addTerm _, ?_⟩, ?_⟩
  · rw [e]
    exact Renaming.refl _
  · rintro (h | h) <;> exact (h ⟨.r, 0, 0⟩ (by simp)).1 rfl

/-- The empty state with two terms. -/
def twoEmpty : St := ⟨2, []⟩

/-- Two terms and the single assertion `0 r 1`. -/
def twoBetween : St := ⟨2, [⟨.r, 0, 1⟩]⟩

/-- Identifying the two terms of the empty two-term state gives the one-term state, adding a term
restores the state exactly, and the identification is cleared. -/
theorem twoEmpty_identify_restored :
    twoEmpty.identify 0 1 = oneTerm ∧ Step (twoEmpty.identify 0 1) twoEmpty ∧
      Leftover.holds .clearable twoEmpty (twoEmpty.identify 0 1) := by
  have e : twoEmpty.identify 0 1 = oneTerm := rfl
  refine ⟨e, ?_, ?_⟩
  · rw [e]
    exact Step.addTerm oneTerm
  · refine (identify_clearable_iff (by decide) (by decide) (by decide)).2 (Or.inl ?_)
    intro a ha
    exact absurd ha List.not_mem_nil

/-- Identifying `0, 1` in the state with the single assertion `0 r 1` is not undone by any one
change, exactly or up to renaming, and the leftover is uncleared. -/
theorem twoBetween_not_undone :
    ¬ Step (twoBetween.identify 0 1) twoBetween ∧ ¬ Undone twoBetween (twoBetween.identify 0 1) ∧
      Leftover.holds .uncleared twoBetween (twoBetween.identify 0 1) := by
  have hnb : ¬ (Bare twoBetween 0 ∨ Bare twoBetween 1) := by
    rintro (h | h)
    · exact (h ⟨.r, 0, 1⟩ (by simp [twoBetween])).1 rfl
    · exact (h ⟨.r, 0, 1⟩ (by simp [twoBetween])).2 rfl
  have h3 := (identify_uncleared_iff (G := twoBetween) (u := 0) (v := 1) (by decide) (by decide)
    (by decide)).2 hnb
  refine ⟨fun h => hnb (exact_undo_gives_bare (by decide) (by decide) h),
    h3.2, h3⟩

end WitnessedDifference.IdentificationUndo
