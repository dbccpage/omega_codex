/-!
# Solution A: Natural-Number Structure through S(n)

Standalone Lean 4.33.0 (Init-only, no Mathlib, zero `sorry`, zero `admit`).
`AuthorityEffect: None`. Experimental formalization under `experiments/myasi/`.

Three separate ledgers are maintained throughout:
- **Ledger 1 (Host metatheory):** Lean 4.33.0 dependent type theory (inductive types,
  structural recursion/induction, `Eq`, `Prop`, `Type`).
- **Ledger 2 (Presentation grammar & allowed operations):** The inductive base-and-extension
  carrier `Tally`, finite distinct repertoires `Repertoire`, and the declared glyph
  grammars G1, G2, G3 in Section 5.
- **Ledger 3 (Problem-specific demands):** Self-counting repertoire demands and the
  atomic structural basis `B_Nat = {D_sep, D_inj, D_gen}` on pointed endomorphisms.

No part of `Tally`, `tAdd`, `TallyLt`, `Repertoire`, or `repCount` uses `Nat` or
`List.length`. Lean's `Nat` and `Fin` appear ONLY in:
- Section 5 (explicitly labeled external metatheoretic audit accounting for S(n) budgets), and
- Section 6 (post-construction isomorphism comparison with conventional `Nat`).
-/

namespace SnNat

/-! ## 1. Generated counting object (`Tally`) — zero `Nat` dependency -/

/-- Generated counting carrier admitting a base count (`empty`) and one extension step
(`extend`). This explicitly admits a base-and-extension grammar in Ledger 2. -/
inductive Tally : Type where
  | empty  : Tally
  | extend : Tally → Tally
  deriving DecidableEq, Repr

def tZero  : Tally := .empty
def tOne   : Tally := .extend .empty
def tTwo   : Tally := .extend (.extend .empty)
def tThree : Tally := .extend (.extend (.extend .empty))

/-! ## 2. Intrinsic properties, initiality, addition, cancellation, and order -/

/-- Base/extension separation (`D_sep`). -/
theorem tally_sep (n : Tally) : Tally.extend n ≠ Tally.empty :=
  fun h => Tally.noConfusion h

/-- Preservation of predecessor distinctions (`D_inj`). -/
theorem tally_inj {m n : Tally} (h : Tally.extend m = Tally.extend n) : m = n :=
  Tally.noConfusion h id

/-- Generated-only / induction principle (`D_gen`). -/
theorem tally_ind (P : Tally → Prop) (h0 : P .empty)
    (hs : ∀ n, P n → P (.extend n)) : ∀ n, P n
  | .empty => h0
  | .extend n => hs n (tally_ind P h0 hs n)

/-- Structural recursor on `Tally`. -/
def tallyRec {X : Type} (x0 : X) (f : X → X) : Tally → X
  | .empty => x0
  | .extend n => f (tallyRec x0 f n)

theorem tallyRec_empty {X : Type} (x0 : X) (f : X → X) :
    tallyRec x0 f .empty = x0 := rfl

theorem tallyRec_extend {X : Type} (x0 : X) (f : X → X) (n : Tally) :
    tallyRec x0 f (.extend n) = f (tallyRec x0 f n) := rfl

/-- **Universal property (initiality in pointed endomorphisms)**:
For any `(X, x0, f)`, there exists a unique morphism `h : Tally → X` preserving base and step. -/
theorem tally_initial {X : Type} (x0 : X) (f : X → X) :
    ∃ h : Tally → X,
      (h .empty = x0 ∧ ∀ n, h (.extend n) = f (h n)) ∧
      (∀ g : Tally → X, (g .empty = x0 ∧ ∀ n, g (.extend n) = f (g n)) → ∀ n, g n = h n) := by
  refine ⟨tallyRec x0 f, ⟨rfl, fun _ => rfl⟩, ?_⟩
  intro g ⟨hg0, hgs⟩ n
  induction n with
  | empty => exact hg0
  | extend n ih =>
      rw [hgs n, tallyRec_extend, ih]

/-- Positive apartness `(· ≠ ·)` is DERIVED on `Tally` from `DecidableEq` (not assumed separately). -/
structure IsApart {X : Type} (r : X → X → Prop) : Prop where
  irrefl  : ∀ x, ¬ r x x
  symm    : ∀ x y, r x y → r y x
  cotrans : ∀ x y, r x y → ∀ z, r x z ∨ r z y

theorem tally_ne_isApart : IsApart (fun x y : Tally => x ≠ y) where
  irrefl  := fun _ h => h rfl
  symm    := fun _ _ h => Ne.symm h
  cotrans := fun x y hxy z => by
    by_cases hxz : x = z
    · right
      intro hzy
      exact hxy (hxz.trans hzy)
    · left
      exact hxz

/-- Intrinsic addition on `Tally`, defined directly without `Nat`. -/
def tAdd (a : Tally) : Tally → Tally
  | .empty    => a
  | .extend b => .extend (tAdd a b)

theorem tAdd_empty_right (a : Tally) : tAdd a .empty = a := rfl

theorem tAdd_extend_right (a b : Tally) :
    tAdd a (.extend b) = .extend (tAdd a b) := rfl

theorem tAdd_empty_left (a : Tally) : tAdd .empty a = a := by
  induction a with
  | empty => rfl
  | extend a ih =>
      rw [tAdd_extend_right, ih]

theorem tAdd_extend_left (a b : Tally) :
    tAdd (.extend a) b = .extend (tAdd a b) := by
  induction b with
  | empty => rfl
  | extend b ih =>
      rw [tAdd_extend_right, ih, tAdd_extend_right]

theorem tAdd_assoc (a b c : Tally) :
    tAdd (tAdd a b) c = tAdd a (tAdd b c) := by
  induction c with
  | empty => rfl
  | extend c ih =>
      rw [tAdd_extend_right, tAdd_extend_right, tAdd_extend_right, ih]

theorem tAdd_comm (a b : Tally) : tAdd a b = tAdd b a := by
  induction b with
  | empty => exact (tAdd_empty_left a).symm
  | extend b ih =>
      rw [tAdd_extend_right, tAdd_extend_left, ih]

theorem tAdd_cancel_right {a b c : Tally} (h : tAdd a c = tAdd b c) : a = b := by
  induction c with
  | empty => exact h
  | extend c ih =>
      exact ih (tally_inj h)

theorem tAdd_cancel_left {a b c : Tally} (h : tAdd c a = tAdd c b) : a = b := by
  rw [tAdd_comm c a, tAdd_comm c b] at h
  exact tAdd_cancel_right h

theorem tAdd_eq_empty_iff (a b : Tally) :
    tAdd a b = .empty ↔ a = .empty ∧ b = .empty := by
  constructor
  · intro h
    cases b with
    | empty => exact ⟨h, rfl⟩
    | extend b => exact False.elim (tally_sep (tAdd a b) h)
  · intro ⟨ha, hb⟩
    rw [ha, hb]
    rfl

/-- Intrinsic strict order on `Tally` (no `Nat`). -/
inductive TallyLt : Tally → Tally → Prop where
  | zero_lt (n : Tally) : TallyLt .empty (.extend n)
  | extend_lt {m n : Tally} : TallyLt m n → TallyLt (.extend m) (.extend n)

theorem tallyLt_irrefl : ∀ n : Tally, ¬ TallyLt n n
  | .empty, h => nomatch h
  | .extend n, .extend_lt h => tallyLt_irrefl n h

theorem tallyLt_trans : ∀ {a b c : Tally}, TallyLt a b → TallyLt b c → TallyLt a c
  | _, _, _, .zero_lt _, .extend_lt _ => .zero_lt _
  | _, _, _, .extend_lt hab, .extend_lt hbc => .extend_lt (tallyLt_trans hab hbc)

theorem tallyLt_extend_self : ∀ n : Tally, TallyLt n (.extend n)
  | .empty => .zero_lt .empty
  | .extend n => .extend_lt (tallyLt_extend_self n)

theorem tallyLt_of_lt_extend {k n : Tally} (h : TallyLt k (.extend n)) :
    k = n ∨ TallyLt k n := by
  induction k generalizing n with
  | empty =>
      cases n with
      | empty => exact Or.inl rfl
      | extend m => exact Or.inr (.zero_lt m)
  | extend k ih =>
      cases n with
      | empty =>
          cases h with
          | extend_lt h0 => exact nomatch h0
      | extend m =>
          cases h with
          | extend_lt hkm =>
              cases ih hkm with
              | inl heq => exact Or.inl (congrArg Tally.extend heq)
              | inr hlt => exact Or.inr (.extend_lt hlt)

theorem tallyLt_extend_iff {k n : Tally} :
    TallyLt k (.extend n) ↔ k = n ∨ TallyLt k n := by
  constructor
  · exact tallyLt_of_lt_extend
  · intro h
    cases h with
    | inl heq =>
        rw [heq]
        exact tallyLt_extend_self n
    | inr hlt =>
        exact tallyLt_trans hlt (tallyLt_extend_self n)

/-! ## 3. Finite Repertoires & The Self-Counting Bridge (zero `Nat`, zero `List.length`) -/

/-- Raw finite sequence of admitted reports (constructed directly without `Nat`). -/
inductive RepList (R : Type) : Type where
  | nil  : RepList R
  | cons : R → RepList R → RepList R

/-- Membership in a finite report sequence. -/
def MemList {R : Type} (x : R) : RepList R → Prop
  | .nil => False
  | .cons r xs => x = r ∨ MemList x xs

/-- Witnessed pairwise distinctness of a finite report sequence. -/
inductive Distinct {R : Type} : RepList R → Prop where
  | nil : Distinct .nil
  | cons {r : R} {xs : RepList R} : ¬ MemList r xs → Distinct xs → Distinct (.cons r xs)

/-- A finite repertoire of admitted reports carrying its witnessed distinctness. -/
structure Repertoire (R : Type) where
  entries  : RepList R
  distinct : Distinct entries

def Mem {R : Type} (x : R) (rep : Repertoire R) : Prop :=
  MemList x rep.entries

def repNil {R : Type} : Repertoire R :=
  ⟨.nil, .nil⟩

def repAdmit {R : Type} (r : R) (rep : Repertoire R) (hfresh : ¬ Mem r rep) : Repertoire R :=
  ⟨.cons r rep.entries, .cons hfresh rep.distinct⟩

/-- Internal count of a finite report sequence valued in any `(C, z, s)` — no `Nat`. -/
def repListCount {R C : Type} (z : C) (s : C → C) : RepList R → C
  | .nil => z
  | .cons _ xs => s (repListCount z s xs)

def repCount {R C : Type} (z : C) (s : C → C) (rep : Repertoire R) : C :=
  repListCount z s rep.entries

/-- Swapping two adjacent distinct admissions preserves `repCount`. -/
theorem repCount_swap {R C : Type} (z : C) (s : C → C)
    (a b : R) (rep : Repertoire R)
    (hb : ¬ Mem b rep) (ha : ¬ Mem a (repAdmit b rep hb))
    (ha' : ¬ Mem a rep) (hb' : ¬ Mem b (repAdmit a rep ha')) :
    repCount z s (repAdmit a (repAdmit b rep hb) ha) =
    repCount z s (repAdmit b (repAdmit a rep ha') hb') := rfl

/-- Removing an entry from a `RepList`. -/
def repListRemove {R : Type} [DecidableEq R] (target : R) : RepList R → RepList R
  | .nil => .nil
  | .cons r xs =>
      if r = target then xs else .cons r (repListRemove target xs)

theorem memList_remove_iff {R : Type} [DecidableEq R] (target x : R) :
    ∀ (xs : RepList R), Distinct xs →
      (MemList x (repListRemove target xs) ↔ x ≠ target ∧ MemList x xs)
  | .nil, .nil => ⟨fun h => False.elim h, fun ⟨_, h⟩ => False.elim h⟩
  | .cons r xs, .cons hfresh hdist => by
      dsimp only [repListRemove]
      split
      · rename_i hrt
        subst hrt
        constructor
        · intro hmx
          refine ⟨?_, Or.inr hmx⟩
          intro hxr
          subst hxr
          exact hfresh hmx
        · intro ⟨hne, hmem⟩
          cases hmem with
          | inl hxr => exact False.elim (hne hxr)
          | inr hmx => exact hmx
      · rename_i hrt
        have ih := memList_remove_iff target x xs hdist
        constructor
        · intro hmem
          cases hmem with
          | inl hxr =>
              subst hxr
              exact ⟨hrt, Or.inl rfl⟩
          | inr hmr =>
              have ⟨hne, hmx⟩ := ih.mp hmr
              exact ⟨hne, Or.inr hmx⟩
        · intro ⟨hne, hmem⟩
          cases hmem with
          | inl hxr => exact Or.inl hxr
          | inr hmx => exact Or.inr (ih.mpr ⟨hne, hmx⟩)

theorem distinct_remove {R : Type} [DecidableEq R] (target : R) :
    ∀ {xs : RepList R}, Distinct xs → Distinct (repListRemove target xs)
  | .nil, .nil => .nil
  | .cons r xs, .cons hfresh hdist => by
      dsimp only [repListRemove]
      split
      · exact hdist
      · refine .cons ?_ (distinct_remove target hdist)
        intro hmr
        exact hfresh ((memList_remove_iff target r xs hdist).mp hmr).2

theorem repListCount_remove {R C : Type} [DecidableEq R] (z : C) (s : C → C) (target : R) :
    ∀ (xs : RepList R), MemList target xs →
      repListCount z s xs = s (repListCount z s (repListRemove target xs))
  | .nil, h => False.elim h
  | .cons r xs, hmem => by
      dsimp only [repListRemove]
      split
      · rfl
      · rename_i hne
        cases hmem with
        | inl htr => exact False.elim (hne htr.symm)
        | inr hmx =>
            dsimp only [repListCount]
            rw [repListCount_remove z s target xs hmx]

theorem repListCount_ext {R C : Type} [DecidableEq R] (z : C) (s : C → C) :
    ∀ (xs ys : RepList R), Distinct xs → Distinct ys →
      (∀ x, MemList x xs ↔ MemList x ys) →
      repListCount z s xs = repListCount z s ys
  | .nil, .nil, _, _, _ => rfl
  | .nil, .cons y _, _, _, heq => False.elim ((heq y).mpr (Or.inl rfl))
  | .cons x xs, ys, .cons hfresh hdx, hdy, heq => by
      have hxys : MemList x ys := (heq x).mp (Or.inl rfl)
      have hsub : ∀ u, MemList u xs ↔ MemList u (repListRemove x ys) := by
        intro u
        rw [memList_remove_iff x u ys hdy]
        constructor
        · intro huxs
          refine ⟨?_, (heq u).mp (Or.inr huxs)⟩
          intro hux
          subst hux
          exact hfresh huxs
        · intro ⟨hne, huys⟩
          cases (heq u).mpr huys with
          | inl hux => exact False.elim (hne hux)
          | inr huxs => exact huxs
      rw [repListCount_remove z s x ys hxys]
      dsimp only [repListCount]
      exact congrArg s (repListCount_ext z s xs (repListRemove x ys) hdx (distinct_remove x hdy) hsub)

/-- **Order-independence / extensionality invariance of `repCount`**:
any two finite repertoires containing the same admitted reports have the exact same
internal count in `(C, z, s)` — proved without `Nat`. -/
theorem repCount_ext {R C : Type} [DecidableEq R] (z : C) (s : C → C)
    (r₁ r₂ : Repertoire R) (heq : ∀ x, Mem x r₁ ↔ Mem x r₂) :
    repCount z s r₁ = repCount z s r₂ :=
  repListCount_ext z s r₁.entries r₂.entries r₁.distinct r₂.distinct heq

/-- Counterexample showing "count the repertoire" alone does NOT force growth:
the repertoire `{0, 1, 3}` has count `3`, which is already in `{0, 1, 3}`. -/
def rep013 : Repertoire Tally :=
  repAdmit tZero
    (repAdmit tOne
      (repAdmit tThree repNil (fun h => h))
      (by intro h; cases h with
        | inl heq => exact absurd heq (by decide)
        | inr h => exact h))
    (by intro h; cases h with
      | inl heq => exact absurd heq (by decide)
      | inr h =>
          cases h with
          | inl heq => exact absurd heq (by decide)
          | inr h => exact h)

theorem cm_repertoire_013_contains_own_count :
    repCount .empty .extend rep013 = tThree ∧ Mem (repCount .empty .extend rep013) rep013 :=
  ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩

/-- Consecutive self-counting repertoire tower:
- `tower empty` is `∅` (count = `empty`, missing).
- `tower (extend empty)` is `{empty}` (count = `extend empty`, separating zero from
  an occurrence of a report denoting zero).
- `tower (extend n)` admits `n` (the exact count of `tower n`) while retaining all prior reports. -/
def towerAux : (n : Tally) → { rep : Repertoire Tally // ∀ k, Mem k rep ↔ TallyLt k n }
  | .empty =>
      ⟨repNil, fun k => ⟨fun h => False.elim h, fun h => nomatch h⟩⟩
  | .extend n =>
      let ⟨prev, hprev⟩ := towerAux n
      have hfresh : ¬ Mem n prev := fun h => tallyLt_irrefl n ((hprev n).mp h)
      ⟨repAdmit n prev hfresh, fun k => by
        rw [tallyLt_extend_iff]
        constructor
        · intro hm
          cases hm with
          | inl heq => exact Or.inl heq
          | inr hmp => exact Or.inr ((hprev k).mp hmp)
        · intro h
          cases h with
          | inl heq => exact Or.inl heq
          | inr hlt => exact Or.inr ((hprev k).mpr hlt)⟩

def tower (n : Tally) : Repertoire Tally := (towerAux n).1

theorem tower_mem_iff (n k : Tally) : Mem k (tower n) ↔ TallyLt k n :=
  (towerAux n).2 k

/-- Each newly admitted report `n` is the exact internal count of `tower n`. -/
theorem repCount_tower (n : Tally) :
    repCount .empty .extend (tower n) = n := by
  induction n with
  | empty => rfl
  | extend n ih =>
      show Tally.extend (repCount .empty .extend (tower n)) = Tally.extend n
      rw [ih]

/-- The current repertoire `tower n` lacks its own exact count `n`. -/
theorem not_mem_tower (n : Tally) : ¬ Mem n (tower n) :=
  fun h => tallyLt_irrefl n ((tower_mem_iff n n).mp h)

/-- Zero (`tZero`) vs. the occurrence of a report denoting zero (`tower tOne`):
`tower tZero` has count `0`; admitting `0` gives `tower tOne` with count `1 ≠ 0`. -/
theorem zero_distinct_from_occurrence_of_zero :
    repCount .empty .extend (tower tZero) = tZero ∧
    repCount .empty .extend (tower tOne) = tOne ∧
    Mem tZero (tower tOne) ∧
    tZero ≠ tOne :=
  ⟨rfl, rfl, Or.inl rfl, fun h => Tally.noConfusion h⟩

/-- Admitting `n` supplies an adequate answer to the preceding demand while retaining
every prior admitted report unchanged. -/
theorem admit_answers_preceding (n : Tally) :
    Mem n (tower (.extend n)) ∧
    ∀ k, Mem k (tower n) → Mem k (tower (.extend n)) :=
  ⟨Or.inl rfl, fun _ hk => Or.inr hk⟩

/-- Retaining `n` renews the counting demand on the enlarged repertoire `tower (.extend n)`. -/
theorem renewed_demand (n : Tally) :
    repCount Tally.empty Tally.extend (tower (.extend n)) = Tally.extend n ∧
    ¬ Mem (.extend n) (tower (.extend n)) :=
  ⟨repCount_tower (.extend n), not_mem_tower (.extend n)⟩

/-! ## 4. Minimum-demand analysis and countermodels (Atomic basis `B_Nat = {D_sep, D_inj, D_gen}`) -/

/-- A pointed endomorphism `(C, z, s)` — the declared comparison class for `B_Nat`. -/
structure PointedEndo where
  C : Type
  z : C
  s : C → C

/-- Atomic demand `D_sep`: base/extension separation. -/
def D_sep (M : PointedEndo) : Prop := ∀ x : M.C, M.s x ≠ M.z

/-- Atomic demand `D_inj`: predecessor distinction preservation. -/
def D_inj (M : PointedEndo) : Prop := ∀ x y : M.C, M.s x = M.s y → x = y

/-- Atomic demand `D_gen`: generated-only / induction. -/
def D_gen (M : PointedEndo) : Prop :=
  ∀ P : M.C → Prop, P M.z → (∀ x, P x → P (M.s x)) → ∀ x, P x

/-- Sufficiency: any `PointedEndo` satisfying `D_sep ∧ D_inj ∧ D_gen` is uniquely
bijective with `Tally` via the canonical map `tallyRec M.z M.s`. -/
theorem bNat_sufficient (M : PointedEndo)
    (hSep : D_sep M) (hInj : D_inj M) (hGen : D_gen M) :
    let φ : Tally → M.C := tallyRec M.z M.s
    (φ .empty = M.z ∧ ∀ n, φ (.extend n) = M.s (φ n)) ∧
    (∀ m n, φ m = φ n → m = n) ∧
    (∀ y : M.C, ∃ n : Tally, φ n = y) := by
  dsimp only
  refine ⟨⟨rfl, fun _ => rfl⟩, ?_, ?_⟩
  · intro m
    induction m with
    | empty =>
        intro n h
        cases n with
        | empty => rfl
        | extend n => exact False.elim (hSep (tallyRec M.z M.s n) h.symm)
    | extend m ih =>
        intro n h
        cases n with
        | empty => exact False.elim (hSep (tallyRec M.z M.s m) h)
        | extend n => exact congrArg Tally.extend (ih n (hInj _ _ h))
  · exact hGen (fun y => ∃ n : Tally, tallyRec M.z M.s n = y)
      ⟨.empty, rfl⟩
      (fun x ⟨n, hn⟩ => ⟨.extend n, by rw [tallyRec_extend, hn]⟩)

/-- Countermodel 1 (drop `D_sep`, keep `D_inj` and `D_gen`): 2-cycle on `Bool`. -/
def cmCycle : PointedEndo := ⟨Bool, false, Bool.not⟩

theorem cm_drop_sep_cycle :
    ¬ D_sep cmCycle ∧ D_inj cmCycle ∧ D_gen cmCycle := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact h true rfl
  · intro x y h
    cases x <;> cases y <;> first | rfl | exact Bool.noConfusion h
  · intro P h0 hs x
    cases x with
    | false => exact h0
    | true => exact hs false h0

/-- Countermodel 2 (drop `D_inj`, keep `D_sep` and `D_gen`): fixed point on `Bool`. -/
def cmFixedPoint : PointedEndo := ⟨Bool, false, fun _ => true⟩

theorem cm_drop_inj_fixedpoint :
    D_sep cmFixedPoint ∧ ¬ D_inj cmFixedPoint ∧ D_gen cmFixedPoint := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ h
    exact Bool.noConfusion h
  · intro h
    exact Bool.noConfusion (h false true rfl)
  · intro P h0 hs x
    cases x with
    | false => exact h0
    | true => exact hs false h0

/-- Countermodel 3 (drop `D_gen`, keep `D_sep` and `D_inj`): extra ungenerated copy `Bool × Tally`. -/
def cmExtraCopy : PointedEndo :=
  ⟨Bool × Tally, (false, .empty), fun p => (p.1, .extend p.2)⟩

theorem cm_drop_gen_extra_copy :
    D_sep cmExtraCopy ∧ D_inj cmExtraCopy ∧ ¬ D_gen cmExtraCopy := by
  refine ⟨?_, ?_, ?_⟩
  · intro p h
    have hsnd : Tally.extend p.2 = Tally.empty := congrArg Prod.snd h
    exact Tally.noConfusion hsnd
  · intro p q h
    dsimp only [cmExtraCopy] at h
    have ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (tally_inj h2)
  · intro hGen
    have hfalse : ∀ p : Bool × Tally, p.1 = false :=
      hGen (fun p => p.1 = false) rfl (fun _ hx => hx)
    exact Bool.noConfusion (hfalse (true, .empty))

/-- Countermodel 4 (missing extension possibility): partial step on `Fin 3` stops at `2`. -/
def partialStepFin3 : Fin 3 → Option (Fin 3)
  | ⟨0, _⟩ => some ⟨1, by decide⟩
  | ⟨1, _⟩ => some ⟨2, by decide⟩
  | ⟨2, _⟩ => none

theorem cm_missing_extension : partialStepFin3 ⟨2, by decide⟩ = none := rfl

/-- Countermodel 5 (rebinding an existing report's meaning):
a 2-token repertoire `{false, true}` whose count is `tTwo` already contains a report
denoting `tTwo` once `meaning false` is rebound from `tZero` to `tTwo`. -/
def repTwoTokens : Repertoire Bool :=
  repAdmit false (repAdmit true repNil (fun h => h)) (fun h => by
    cases h with
    | inl hft => exact Bool.noConfusion hft
    | inr hf => exact hf)

def reboundMeaning : Bool → Tally
  | false => tTwo
  | true  => tOne

theorem cm_rebinding_meaning :
    repCount .empty .extend repTwoTokens = tTwo ∧
    ∃ tok : Bool, Mem tok repTwoTokens ∧ reboundMeaning tok = tTwo :=
  ⟨rfl, false, Or.inl rfl, rfl⟩

/-- Countermodel 6 (erasing retained distinctions): collapsing `{0, 1}` to `{0}`
drops the repertoire count back to `tOne`. -/
def collapsedRep : Repertoire Tally :=
  repAdmit tZero repNil (fun h => h)

theorem cm_erasing_distinctions :
    repCount .empty .extend (tower tTwo) = tTwo ∧
    repCount .empty .extend collapsedRep = tOne := ⟨rfl, rfl⟩

/-- Countermodel 7 (counting a frozen prior snapshot instead of the enlarged repertoire):
answering the fixed snapshot `tower tOne` leaves the answer `tOne` already present in `tower tTwo`. -/
theorem cm_frozen_snapshot :
    repCount .empty .extend (tower tOne) = tOne ∧
    Mem (repCount .empty .extend (tower tOne)) (tower tTwo) :=
  ⟨rfl, Or.inl rfl⟩

/-- Countermodel 8 (idempotent / non-cancellative commutative monoid): `(Bool, false, or)`. -/
theorem cm_idempotent_addition :
    (∀ a : Bool, (false || a) = a) ∧
    (∀ a b : Bool, (a || b) = (b || a)) ∧
    (∀ a b c : Bool, ((a || b) || c) = (a || (b || c))) ∧
    ((true || false) = (true || true) ∧ false ≠ true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a; cases a <;> rfl
  · intro a b; cases a <;> cases b <;> rfl
  · intro a b c; cases a <;> cases b <;> cases c <;> rfl
  · exact ⟨rfl, by decide⟩

/-! ## 5. S(n) Presentation Budgets (External Metatheoretic Accounting in `Nat`/`Fin`) -/

/- Note: Lean's `Nat` and `Fin` are used in this section strictly as external
metatheoretic audit accounting for finite alphabets, word lengths, and Pigeonhole
lower bounds — NOT as the generated counting object. -/

/-- Auxiliary: deleting one element from `Fin (n + 1)` to land in `Fin n`. -/
def finDrop {n : Nat} (a x : Fin (n + 1)) (h : x ≠ a) : Fin n :=
  if hlt : x.val < a.val then
    ⟨x.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ a.isLt)⟩
  else
    ⟨x.val - 1, by
      have hgt : a.val < x.val := by
        have hle : a.val ≤ x.val := Nat.le_of_not_lt hlt
        have hne : x.val ≠ a.val := fun heq => h (Fin.ext heq)
        exact Nat.lt_of_le_of_ne hle (Ne.symm hne)
      have hxlt : x.val < n + 1 := x.isLt
      omega⟩

theorem finDrop_val_lt {n : Nat} (a x : Fin (n + 1)) (hx : x ≠ a) (hlt : x.val < a.val) :
    (finDrop a x hx).val = x.val := by
  simp [finDrop, hlt]

theorem finDrop_val_ge {n : Nat} (a x : Fin (n + 1)) (hx : x ≠ a) (hge : ¬ x.val < a.val) :
    (finDrop a x hx).val = x.val - 1 := by
  simp [finDrop, hge]

theorem finDrop_inj {n : Nat} (a : Fin (n + 1))
    {x y : Fin (n + 1)} (hx : x ≠ a) (hy : y ≠ a)
    (heq : finDrop a x hx = finDrop a y hy) : x = y := by
  have hval : (finDrop a x hx).val = (finDrop a y hy).val := congrArg Fin.val heq
  by_cases hxl : x.val < a.val <;> by_cases hyl : y.val < a.val
  · rw [finDrop_val_lt a x hx hxl, finDrop_val_lt a y hy hyl] at hval
    exact Fin.ext hval
  · rw [finDrop_val_lt a x hx hxl, finDrop_val_ge a y hy hyl] at hval
    have hya : a.val < y.val := by
      have hle : a.val ≤ y.val := Nat.le_of_not_lt hyl
      have hne : y.val ≠ a.val := fun h => hy (Fin.ext h)
      exact Nat.lt_of_le_of_ne hle (Ne.symm hne)
    omega
  · rw [finDrop_val_ge a x hx hxl, finDrop_val_lt a y hy hyl] at hval
    have hxa : a.val < x.val := by
      have hle : a.val ≤ x.val := Nat.le_of_not_lt hxl
      have hne : x.val ≠ a.val := fun h => hx (Fin.ext h)
      exact Nat.lt_of_le_of_ne hle (Ne.symm hne)
    omega
  · rw [finDrop_val_ge a x hx hxl, finDrop_val_ge a y hy hyl] at hval
    have hxa : a.val < x.val := by
      have hle : a.val ≤ x.val := Nat.le_of_not_lt hxl
      have hne : x.val ≠ a.val := fun h => hx (Fin.ext h)
      exact Nat.lt_of_le_of_ne hle (Ne.symm hne)
    have hya : a.val < y.val := by
      have hle : a.val ≤ y.val := Nat.le_of_not_lt hyl
      have hne : y.val ≠ a.val := fun h => hy (Fin.ext h)
      exact Nat.lt_of_le_of_ne hle (Ne.symm hne)
    exact Fin.ext (by omega)

/-- Pigeonhole principle on `Fin`: no injective map `Fin (n + 1) → Fin n`. -/
theorem pigeonhole_fin : ∀ n : Nat, ¬ ∃ f : Fin (n + 1) → Fin n,
    ∀ x y, f x = f y → x = y
  | 0, ⟨f, _⟩ =>
      let y : Fin 0 := f ⟨0, Nat.zero_lt_succ 0⟩
      Nat.not_lt_zero y.val y.isLt
  | n + 1, ⟨f, hinj⟩ => by
      let last : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
      let g : Fin (n + 1) → Fin n := fun i =>
        let i' : Fin (n + 2) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        have hne : f i' ≠ f last := by
          intro h
          have heq := hinj i' last h
          have hval : i.val = n + 1 := congrArg Fin.val heq
          have hilt := i.isLt
          omega
        finDrop (f last) (f i') hne
      apply pigeonhole_fin n
      refine ⟨g, ?_⟩
      intro x y hxy
      have hfeq := finDrop_inj (f last) _ _ hxy
      have hval := congrArg Fin.val
        (hinj ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ hfeq)
      exact Fin.ext hval

/-- General Pigeonhole lower bound: if `m < n`, no injective map `Fin n → Fin m`. -/
theorem pigeonhole_lt {n m : Nat} (h : m < n) :
    ¬ ∃ f : Fin n → Fin m, ∀ x y, f x = f y → x = y := by
  intro ⟨f, hinj⟩
  apply pigeonhole_fin m
  refine ⟨fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩, ?_⟩
  intro x y hxy
  have hEq := hinj ⟨x.val, Nat.lt_of_lt_of_le x.isLt h⟩ ⟨y.val, Nat.lt_of_lt_of_le y.isLt h⟩ hxy
  exact Fin.ext (Fin.mk.inj hEq)

def natToTally : Nat → Tally
  | 0     => .empty
  | n + 1 => .extend (natToTally n)

theorem natToTally_inj : ∀ a b : Nat, natToTally a = natToTally b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Tally.noConfusion h)
  | _ + 1, 0, h => False.elim (Tally.noConfusion h)
  | a + 1, b + 1, h => congrArg Nat.succ (natToTally_inj a b (tally_inj h))

/-- **No finite carrier satisfies `D_sep ∧ D_inj`**: any model of `D_sep + D_inj`
must be infinite (explaining why Countermodel 3 for dropping `D_gen` must be infinite). -/
theorem sep_and_inj_force_no_fin (n : Nat) (M : PointedEndo)
    (hC : M.C = Fin n) (hSep : D_sep M) (hInj : D_inj M) : False := by
  cases M with
  | mk C z s =>
      dsimp only at hC hSep hInj
      subst hC
      have hInjTally : ∀ a b : Tally, tallyRec z s a = tallyRec z s b → a = b := by
        intro a
        induction a with
        | empty =>
            intro b h
            cases b with
            | empty => rfl
            | extend b => exact False.elim (hSep (tallyRec z s b) h.symm)
        | extend a ih =>
            intro b h
            cases b with
            | empty => exact False.elim (hSep (tallyRec z s a) h)
            | extend b => exact congrArg Tally.extend (ih b (hInj _ _ h))
      apply pigeonhole_fin n
      refine ⟨fun i => tallyRec z s (natToTally i.val), ?_⟩
      intro x y hxy
      exact Fin.ext (natToTally_inj x.val y.val (hInjTally _ _ hxy))

/-- **S(n) Budget Result — Grammar G1 (Fixed-length-1 single-glyph reports)**:
Exact minimum primitive glyph-type budget for `n` distinct counts is `g = n`. -/
theorem g1_exact_threshold (n : Nat) :
    (∃ enc : Fin n → Fin n, ∀ x y, enc x = enc y → x = y) ∧
    (∀ m : Nat, m < n → ¬ ∃ enc : Fin n → Fin m, ∀ x y, enc x = enc y → x = y) :=
  ⟨⟨id, fun _ _ h => h⟩, fun _ hm => pigeonhole_lt hm⟩

/-- **S(n) Budget Result — Grammar G2 (Delimited unary stroke words over `{|, #}`)**:
Two primitive glyph types (`mark` and explicit end-of-report delimiter `delim`) suffice
for all finite counts with linear occurrence length `n + 1`, while 1 glyph type in
fixed-length-1 grammar fails for `≥ 2` counts. -/
inductive UnaryGlyph where
  | mark  : UnaryGlyph
  | delim : UnaryGlyph
  deriving DecidableEq, Repr

def encodeUnary : Tally → List UnaryGlyph
  | .empty    => [.delim]
  | .extend n => .mark :: encodeUnary n

theorem encodeUnary_inj : ∀ m n : Tally, encodeUnary m = encodeUnary n → m = n
  | .empty, .empty, _ => rfl
  | .empty, .extend _, h => by cases h
  | .extend _, .empty, h => by cases h
  | .extend m, .extend n, h =>
      congrArg Tally.extend (encodeUnary_inj m n (List.cons.inj h).2)

/-- Self-delimiting / prefix-free property of `encodeUnary` (explicitly earned by `#`). -/
theorem encodeUnary_prefix_free :
    ∀ m n : Tally, ∀ rest₁ rest₂ : List UnaryGlyph,
      encodeUnary m ++ rest₁ = encodeUnary n ++ rest₂ → m = n ∧ rest₁ = rest₂
  | .empty, .empty, r₁, r₂, h => by
      simp only [encodeUnary, List.cons_append, List.nil_append] at h
      exact ⟨rfl, (List.cons.inj h).2⟩
  | .empty, .extend _, _, _, h => by
      simp only [encodeUnary, List.cons_append, List.nil_append] at h
      cases h
  | .extend _, .empty, _, _, h => by
      simp only [encodeUnary, List.cons_append, List.nil_append] at h
      cases h
  | .extend m, .extend n, r₁, r₂, h => by
      simp only [encodeUnary, List.cons_append] at h
      have ⟨hmn, hr⟩ := encodeUnary_prefix_free m n r₁ r₂ (List.cons.inj h).2
      exact ⟨congrArg Tally.extend hmn, hr⟩

/-- **S(n) Budget Result — Grammar G3 (Fixed-width `L` binary words over `{0, 1}`)**:
Binary words of fixed width `L` encode into `Fin (2^L)`, so any injective encoding of `n`
distinct counts into width-`L` binary words requires `n ≤ 2^L` (exact capacity bound). -/
def bitsToFin : (L : Nat) → (Fin L → Bool) → Fin (2 ^ L)
  | 0, _ => ⟨0, by decide⟩
  | L + 1, f =>
      let tail := bitsToFin L (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      let bit : Nat := if f ⟨0, Nat.zero_lt_succ L⟩ then 1 else 0
      ⟨bit + 2 * tail.val, by
        have ht := tail.isLt
        have hpow : 2 ^ (L + 1) = 2 ^ L * 2 := Nat.pow_succ 2 L
        have hbit : bit ≤ 1 := by
          dsimp only [bit]
          split <;> decide
        omega⟩

theorem bitsToFin_inj : ∀ (L : Nat) (f g : Fin L → Bool),
    bitsToFin L f = bitsToFin L g → f = g
  | 0, f, g, _ => by
      funext i
      exact False.elim (Nat.not_lt_zero i.val i.isLt)
  | L + 1, f, g, h => by
      have hval := congrArg Fin.val h
      dsimp only [bitsToFin] at hval
      let z : Fin (L + 1) := ⟨0, Nat.zero_lt_succ L⟩
      have h0 : f z = g z := by
        cases hf0 : f z <;> cases hg0 : g z
        · rfl
        · rw [hf0, hg0] at hval; simp at hval; omega
        · rw [hf0, hg0] at hval; simp at hval; omega
        · rfl
      have htailVal :
          (bitsToFin L (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).val =
          (bitsToFin L (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).val := by
        have h0' : f ⟨0, Nat.zero_lt_succ L⟩ = g ⟨0, Nat.zero_lt_succ L⟩ := h0
        rw [h0'] at hval
        omega
      have htail := bitsToFin_inj L _ _ (Fin.ext htailVal)
      funext i
      cases hi : i.val with
      | zero =>
          have hi0 : i = z := Fin.ext hi
          rw [hi0]
          exact h0
      | succ k =>
          have hklt : k < L := by
            have := i.isLt
            omega
          have hi' : i = ⟨k + 1, Nat.succ_lt_succ hklt⟩ := Fin.ext hi
          rw [hi']
          exact congrFun htail ⟨k, hklt⟩

theorem g3_binary_width_lower_bound (L n : Nat) (h : 2 ^ L < n) :
    ¬ ∃ enc : Fin n → (Fin L → Bool), ∀ x y, enc x = enc y → x = y := by
  intro ⟨enc, hinj⟩
  apply pigeonhole_lt h
  refine ⟨fun x => bitsToFin L (enc x), ?_⟩
  intro x y hxy
  exact hinj x y (bitsToFin_inj L _ _ hxy)

/-! ## 6. Post-construction comparison with conventional `Nat` -/

def tallyToNat : Tally → Nat
  | .empty    => 0
  | .extend n => Nat.succ (tallyToNat n)

theorem tallyToNat_natToTally (n : Nat) : tallyToNat (natToTally n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem natToTally_tallyToNat (t : Tally) : natToTally (tallyToNat t) = t := by
  induction t with
  | empty => rfl
  | extend t ih => exact congrArg Tally.extend ih

theorem tallyToNat_add (a b : Tally) :
    tallyToNat (tAdd a b) = tallyToNat a + tallyToNat b := by
  induction b with
  | empty => rfl
  | extend b ih =>
      simp only [tAdd, tallyToNat, Nat.add_succ]
      exact congrArg Nat.succ ih

/-- Full algebraic isomorphism between constructed `Tally` and conventional `Nat`,
proved strictly AFTER constructing `Tally` and proving its intrinsic laws. -/
theorem tally_iso_nat :
    (∀ n : Nat, tallyToNat (natToTally n) = n) ∧
    (∀ t : Tally, natToTally (tallyToNat t) = t) ∧
    (tallyToNat .empty = 0) ∧
    (∀ t : Tally, tallyToNat (.extend t) = Nat.succ (tallyToNat t)) ∧
    (∀ a b : Tally, tallyToNat (tAdd a b) = tallyToNat a + tallyToNat b) :=
  ⟨tallyToNat_natToTally, natToTally_tallyToNat, rfl, fun _ => rfl, tallyToNat_add⟩

/-! ## Axiom reports for all main theorems -/

#print axioms tally_sep
#print axioms tally_inj
#print axioms tally_ind
#print axioms tally_initial
#print axioms tally_ne_isApart
#print axioms tAdd_assoc
#print axioms tAdd_comm
#print axioms tAdd_cancel_left
#print axioms tAdd_cancel_right
#print axioms repCount_swap
#print axioms repCount_ext
#print axioms cm_repertoire_013_contains_own_count
#print axioms tower_mem_iff
#print axioms repCount_tower
#print axioms not_mem_tower
#print axioms zero_distinct_from_occurrence_of_zero
#print axioms admit_answers_preceding
#print axioms renewed_demand
#print axioms bNat_sufficient
#print axioms cm_drop_sep_cycle
#print axioms cm_drop_inj_fixedpoint
#print axioms cm_drop_gen_extra_copy
#print axioms cm_missing_extension
#print axioms cm_rebinding_meaning
#print axioms cm_erasing_distinctions
#print axioms cm_frozen_snapshot
#print axioms cm_idempotent_addition
#print axioms pigeonhole_fin
#print axioms sep_and_inj_force_no_fin
#print axioms g1_exact_threshold
#print axioms encodeUnary_inj
#print axioms encodeUnary_prefix_free
#print axioms g3_binary_width_lower_bound
#print axioms tally_iso_nat

end SnNat
