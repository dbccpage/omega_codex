import Aleph.«0.1.1.0.0.GeneratedCounting»
import Aleph.«0.0.1.2.0.Apartness»
import Aleph.«0.1.5.0.0.ReportCapacity»
import Aleph.«0.1.1.1.0.TallyArithmetic»

/-!
# Generated tally laws, finite repertoires, and Peano demand analysis

AuthorityEffect: None.

Extends `Aleph.GeneratedCounting.Tally` with induction, recursor, initiality,
semiring laws, order laws, Nat-free finite repertoires, Peano demand
independence countermodels, and finite encoding bounds.
-/

set_option autoImplicit false

/-!
# Arithmetic of generated tallies

The empty tally and its extension supply the carriers for recursion, addition, multiplication and order. The capacity and encoding results name their additional finite hosts.

Source: TheLibraryOfBabel/aleph_001.lean at 62385639f939, lines 1818–2551.
-/

namespace Aleph.GeneratedCounting

/-! ## 2.1 Generated counting object (`Tally`) — zero `Nat` dependency -/

def tTwo   : Tally := .extend (.extend .empty)
def tThree : Tally := .extend (.extend (.extend .empty))

/-! ## 2.2 Intrinsic properties, initiality, addition, multiplication, cancellation, and order -/

theorem tally_ind (P : Tally → Prop) (h0 : P .empty)
    (hs : ∀ n, P n → P (.extend n)) : ∀ n, P n
  | .empty => h0
  | .extend n => hs n (tally_ind P h0 hs n)

def tallyRec {X : Type} (x0 : X) (f : X → X) : Tally → X
  | .empty => x0
  | .extend n => f (tallyRec x0 f n)

theorem tallyRec_empty {X : Type} (x0 : X) (f : X → X) :
    tallyRec x0 f .empty = x0 := rfl

theorem tallyRec_extend {X : Type} (x0 : X) (f : X → X) (n : Tally) :
    tallyRec x0 f (.extend n) = f (tallyRec x0 f n) := rfl

theorem tally_initial {X : Type} (x0 : X) (f : X → X) :
    ∃ h : Tally → X,
      (h .empty = x0 ∧ ∀ n, h (.extend n) = f (h n)) ∧
      (∀ g : Tally → X, (g .empty = x0 ∧ ∀ n, g (.extend n) = f (g n)) → ∀ n, g n = h n) := by
  refine ⟨tallyRec x0 f, ⟨rfl, fun _ => rfl⟩, ?_⟩
  intro g ⟨hg0, hgs⟩ n
  induction n with
  | empty => exact hg0
  | extend n ih => rw [hgs n, tallyRec_extend, ih]

theorem tally_ne_isApart : Aleph.Apartness.IsApart (fun x y : Tally => x ≠ y) :=
  Aleph.Apartness.decidableEq_ne_isApart

theorem tMul_empty_right (a : Tally) : tMul a .empty = .empty := rfl
theorem tMul_extend_right (a b : Tally) : tMul a (.extend b) = tAdd (tMul a b) a := rfl

theorem tMul_empty_left (b : Tally) : tMul .empty b = .empty := by
  induction b with
  | empty => rfl
  | extend b ih => rw [tMul_extend_right, ih]; rfl

theorem tMul_extend_left (a b : Tally) :
    tMul (.extend a) b = tAdd (tMul a b) b := by
  induction b with
  | empty => rfl
  | extend b ih =>
      rw [tMul_extend_right, ih, tMul_extend_right]
      rw [tAdd_extend_right, tAdd_extend_right]
      apply congrArg Tally.extend
      rw [tAdd_assoc, tAdd_comm b a, ← tAdd_assoc]

theorem tMul_comm (a b : Tally) : tMul a b = tMul b a := by
  induction b with
  | empty => exact (tMul_empty_left a).symm
  | extend b ih => rw [tMul_extend_right, tMul_extend_left, ih]

theorem tMul_one_right (a : Tally) : tMul a tOne = a := tAdd_empty_left a
theorem tMul_one_left (a : Tally) : tMul tOne a = a := (tMul_comm tOne a).trans (tMul_one_right a)

theorem tMul_distrib_left (a b c : Tally) :
    tMul a (tAdd b c) = tAdd (tMul a b) (tMul a c) := by
  induction c with
  | empty => rfl
  | extend c ih => rw [tAdd_extend_right, tMul_extend_right, ih, tMul_extend_right, tAdd_assoc]

theorem tMul_distrib_right (a b c : Tally) :
    tMul (tAdd a b) c = tAdd (tMul a c) (tMul b c) := by
  rw [tMul_comm (tAdd a b) c, tMul_distrib_left, tMul_comm c a, tMul_comm c b]

theorem tMul_assoc (a b c : Tally) :
    tMul (tMul a b) c = tMul a (tMul b c) := by
  induction c with
  | empty => rfl
  | extend c ih => rw [tMul_extend_right, ih, tMul_extend_right, tMul_distrib_left]

theorem tMul_eq_empty_iff (a b : Tally) :
    tMul a b = .empty ↔ a = .empty ∨ b = .empty := by
  constructor
  · intro h
    cases a with
    | empty => exact Or.inl rfl
    | extend a' =>
      cases b with
      | empty => exact Or.inr rfl
      | extend b' =>
        rw [tMul_extend_right, tAdd_extend_right] at h
        exact False.elim (tally_sep _ h)
  · intro h
    cases h with
    | inl ha => rw [ha]; exact tMul_empty_left b
    | inr hb => rw [hb]; rfl

inductive TallyLt : Tally → Tally → Prop where
  | zero_lt (n : Tally) : TallyLt .empty (.extend n)
  | extend_lt {m n : Tally} : TallyLt m n → TallyLt (.extend m) (.extend n)

theorem tallyLt_irrefl : ∀ n : Tally, ¬ TallyLt n n
  | .empty, h => nomatch h
  | .extend n, .extend_lt h => tallyLt_irrefl n h

theorem tallyLt_not_lt_empty (x : Tally) : ¬ TallyLt x .empty := by
  intro h; cases h

theorem tallyLt_trans : ∀ {a b c : Tally}, TallyLt a b → TallyLt b c → TallyLt a c
  | _, _, _, .zero_lt _, .extend_lt _ => .zero_lt _
  | _, _, _, .extend_lt hab, .extend_lt hbc => .extend_lt (tallyLt_trans hab hbc)

theorem tallyLt_extend_self : ∀ n : Tally, TallyLt n (.extend n)
  | .empty => .zero_lt .empty
  | .extend n => .extend_lt (tallyLt_extend_self n)

theorem tallyLt_of_add_right (a x : Tally) : ¬ TallyLt (tAdd a x) a := by
  induction a with
  | empty => exact tallyLt_not_lt_empty (tAdd .empty x)
  | extend a ih =>
      intro h
      rw [tAdd_extend_left] at h
      cases h with
      | extend_lt h' => exact ih h'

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
    | inl heq => rw [heq]; exact tallyLt_extend_self n
    | inr hlt => exact tallyLt_trans hlt (tallyLt_extend_self n)

/-! ## 2.3 Finite Repertoires & The Self-Counting Bridge (zero `Nat`, zero `List.length`) -/

inductive RepList (R : Type) : Type where
  | nil  : RepList R
  | cons : R → RepList R → RepList R

def MemList {R : Type} (x : R) : RepList R → Prop
  | .nil => False
  | .cons r xs => x = r ∨ MemList x xs

inductive Distinct {R : Type} : RepList R → Prop where
  | nil : Distinct .nil
  | cons {r : R} {xs : RepList R} : ¬ MemList r xs → Distinct xs → Distinct (.cons r xs)

structure Repertoire (R : Type) where
  entries  : RepList R
  distinct : Distinct entries

def Mem {R : Type} (x : R) (rep : Repertoire R) : Prop :=
  MemList x rep.entries

def repNil {R : Type} : Repertoire R :=
  ⟨.nil, .nil⟩

def repAdmit {R : Type} (r : R) (rep : Repertoire R) (hfresh : ¬ Mem r rep) : Repertoire R :=
  ⟨.cons r rep.entries, .cons hfresh rep.distinct⟩

def repListCount {R C : Type} (z : C) (s : C → C) : RepList R → C
  | .nil => z
  | .cons _ xs => s (repListCount z s xs)

def repCount {R C : Type} (z : C) (s : C → C) (rep : Repertoire R) : C :=
  repListCount z s rep.entries

theorem repCount_swap {R C : Type} (z : C) (s : C → C)
    (a b : R) (rep : Repertoire R)
    (hb : ¬ Mem b rep) (ha : ¬ Mem a (repAdmit b rep hb))
    (ha' : ¬ Mem a rep) (hb' : ¬ Mem b (repAdmit a rep ha')) :
    repCount z s (repAdmit a (repAdmit b rep hb) ha) =
    repCount z s (repAdmit b (repAdmit a rep ha') hb') := rfl

def repListRemove {R : Type} [DecidableEq R] (target : R) : RepList R → RepList R
  | .nil => .nil
  | .cons r xs => if r = target then xs else .cons r (repListRemove target xs)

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
          intro hxr; subst hxr; exact hfresh hmx
        · intro ⟨hne, hmem⟩
          cases hmem with
          | inl hxr => exact False.elim (hne hxr)
          | inr hmx => exact hmx
      · rename_i hrt
        have ih := memList_remove_iff target x xs hdist
        constructor
        · intro hmem
          cases hmem with
          | inl hxr => subst hxr; exact ⟨hrt, Or.inl rfl⟩
          | inr hmr => have ⟨hne, hmx⟩ := ih.mp hmr; exact ⟨hne, Or.inr hmx⟩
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
          intro hux; subst hux; exact hfresh huxs
        · intro ⟨hne, huys⟩
          cases (heq u).mpr huys with
          | inl hux => exact False.elim (hne hux)
          | inr huxs => exact huxs
      rw [repListCount_remove z s x ys hxys]
      dsimp only [repListCount]
      exact congrArg s (repListCount_ext z s xs (repListRemove x ys) hdx (distinct_remove x hdy) hsub)

theorem repCount_ext {R C : Type} [DecidableEq R] (z : C) (s : C → C)
    (r₁ r₂ : Repertoire R) (heq : ∀ x, Mem x r₁ ↔ Mem x r₂) :
    repCount z s r₁ = repCount z s r₂ :=
  repListCount_ext z s r₁.entries r₂.entries r₁.distinct r₂.distinct heq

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

theorem repCount_tower (n : Tally) :
    repCount .empty .extend (tower n) = n := by
  induction n with
  | empty => rfl
  | extend n ih =>
      show Tally.extend (repCount .empty .extend (tower n)) = Tally.extend n
      rw [ih]

theorem not_mem_tower (n : Tally) : ¬ Mem n (tower n) :=
  fun h => tallyLt_irrefl n ((tower_mem_iff n n).mp h)

theorem zero_distinct_from_occurrence_of_zero :
    repCount .empty .extend (tower tZero) = tZero ∧
    repCount .empty .extend (tower tOne) = tOne ∧
    Mem tZero (tower tOne) ∧
    tZero ≠ tOne :=
  ⟨rfl, rfl, Or.inl rfl, fun h => Tally.noConfusion h⟩

theorem admit_answers_preceding (n : Tally) :
    Mem n (tower (.extend n)) ∧
    ∀ k, Mem k (tower n) → Mem k (tower (.extend n)) :=
  ⟨Or.inl rfl, fun _ hk => Or.inr hk⟩

theorem renewed_demand (n : Tally) :
    repCount Tally.empty Tally.extend (tower (.extend n)) = Tally.extend n ∧
    ¬ Mem (.extend n) (tower (.extend n)) :=
  ⟨repCount_tower (.extend n), not_mem_tower (.extend n)⟩

/-! ## 2.4 Minimum-demand analysis and countermodels (`B_Nat = {D_sep, D_inj, D_gen}`) -/

structure PointedEndo where
  C : Type
  z : C
  s : C → C

def D_sep (M : PointedEndo) : Prop := ∀ x : M.C, M.s x ≠ M.z
def D_inj (M : PointedEndo) : Prop := ∀ x y : M.C, M.s x = M.s y → x = y
def D_gen (M : PointedEndo) : Prop :=
  ∀ P : M.C → Prop, P M.z → (∀ x, P x → P (M.s x)) → ∀ x, P x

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

def cmCycle : PointedEndo := ⟨Bool, false, Bool.not⟩

theorem cm_drop_sep_cycle :
    ¬ D_sep cmCycle ∧ D_inj cmCycle ∧ D_gen cmCycle := by
  refine ⟨fun h => h true rfl, ?_, ?_⟩
  · intro x y h
    cases x <;> cases y <;> first | rfl | exact Bool.noConfusion h
  · intro P h0 hs x
    cases x with
    | false => exact h0
    | true => exact hs false h0

def cmFixedPoint : PointedEndo := ⟨Bool, false, fun _ => true⟩

theorem cm_drop_inj_fixedpoint :
    D_sep cmFixedPoint ∧ ¬ D_inj cmFixedPoint ∧ D_gen cmFixedPoint := by
  refine ⟨fun _ h => Bool.noConfusion h, fun h => Bool.noConfusion (h false true rfl), ?_⟩
  intro P h0 hs x
  cases x with
  | false => exact h0
  | true => exact hs false h0

def cmExtraCopy : PointedEndo :=
  ⟨Bool × Tally, (false, .empty), fun p => (p.1, .extend p.2)⟩

theorem cm_drop_gen_extra_copy :
    D_sep cmExtraCopy ∧ D_inj cmExtraCopy ∧ ¬ D_gen cmExtraCopy := by
  refine ⟨?_, ?_, ?_⟩
  · intro p h
    exact Tally.noConfusion (congrArg Prod.snd h)
  · intro p q h
    dsimp only [cmExtraCopy] at h
    have ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (tally_inj h2)
  · intro hGen
    have hfalse : ∀ p : Bool × Tally, p.1 = false :=
      hGen (fun p => p.1 = false) rfl (fun _ hx => hx)
    exact Bool.noConfusion (hfalse (true, .empty))

def partialStepFin3 : Fin 3 → Option (Fin 3)
  | ⟨0, _⟩ => some ⟨1, by decide⟩
  | ⟨1, _⟩ => some ⟨2, by decide⟩
  | ⟨2, _⟩ => none

theorem cm_missing_extension : partialStepFin3 ⟨2, by decide⟩ = none := rfl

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

def collapsedRep : Repertoire Tally :=
  repAdmit tZero repNil (fun h => h)

theorem cm_erasing_distinctions :
    repCount .empty .extend (tower tTwo) = tTwo ∧
    repCount .empty .extend collapsedRep = tOne := ⟨rfl, rfl⟩

theorem cm_frozen_snapshot :
    repCount .empty .extend (tower tOne) = tOne ∧
    Mem (repCount .empty .extend (tower tOne)) (tower tTwo) :=
  ⟨rfl, Or.inl rfl⟩

theorem cm_idempotent_addition :
    (∀ a : Bool, (false || a) = a) ∧
    (∀ a b : Bool, (a || b) = (b || a)) ∧
    (∀ a b c : Bool, ((a || b) || c) = (a || (b || c))) ∧
    ((true || false) = (true || true) ∧ false ≠ true) := by
  refine ⟨?_, ?_, ?_, ⟨rfl, by decide⟩⟩
  · intro a; cases a <;> rfl
  · intro a b; cases a <;> cases b <;> rfl
  · intro a b c; cases a <;> cases b <;> cases c <;> rfl

/-! ## 2.5 S(n) Presentation Budgets & `Ch03` Bridge (External Accounting in `Nat`/`Fin`) -/

theorem pigeonhole_fin (n : Nat) : ¬ ∃ f : Fin (n + 1) → Fin n, ∀ x y, f x = f y → x = y := by
  rintro ⟨f, hinj⟩
  rcases Aleph.ReportCapacity.fin_pigeonhole f with ⟨i, j, hne, heq⟩
  exact hne (hinj i j heq)

theorem pigeonhole_lt {n m : Nat} (h : m < n) :
    ¬ ∃ f : Fin n → Fin m, ∀ x y, f x = f y → x = y := by
  intro ⟨f, hinj⟩
  apply pigeonhole_fin m
  refine ⟨fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩, ?_⟩
  intro x y hxy
  have hEq := hinj ⟨x.val, Nat.lt_of_lt_of_le x.isLt h⟩ ⟨y.val, Nat.lt_of_lt_of_le y.isLt h⟩ hxy
  exact Fin.ext (Fin.mk.inj hEq)

abbrev natToTally := Aleph.Arithmetic.Tally.ofNat

theorem natToTally_inj : ∀ a b : Nat, natToTally a = natToTally b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Tally.noConfusion h)
  | _ + 1, 0, h => False.elim (Tally.noConfusion h)
  | a + 1, b + 1, h => congrArg Nat.succ (natToTally_inj a b (tally_inj h))

/-- Three related facts: consecutive self-counts are distinct; the supplied stage `S` is obstructed;
and a separate canonical finite stage built from `repS` has an exact cost-one extension.
No equation here identifies `S.rep` with `repS`. This theorem does not itself repair arbitrary `S`. -/
theorem ch03_bridge_tower_exact_obstruction (n : Nat)
    (S : Aleph.ReportCapacity.Stage.{0, 0} (Fin (n + 2)))
    (hCnt : S.glyphCount = n + 1) (hCap : Aleph.ReportCapacity.HasCapacity id S)
    (repS : Fin (n + 2) → Fin (n + 1)) :
    (∀ i j : Fin (n + 2),
      repCount Tally.empty Tally.extend (tower (natToTally i.val)) =
      repCount Tally.empty Tally.extend (tower (natToTally j.val)) → i = j) ∧
    (∃ _ : Aleph.ReportCapacity.Obstruction (Aleph.ReportCapacity.ReportTask.mk S.rep (id : Fin (n + 2) → Fin (n + 2))), True) ∧
    Nonempty (Aleph.ReportCapacity.EvolutionStep
      { glyphCount := n + 1, Expr := Fin (n + 1), rep := repS }
      (id : Fin (n + 2) → Fin (n + 2))
      { Admissible := fun S' _ => Aleph.ReportCapacity.HasCapacity id S' }) := by
  refine ⟨?_, (Aleph.ReportCapacity.ch03_counting_obstruction_at_stage S hCnt hCap).1,
          ⟨Aleph.ReportCapacity.ch03MinimalCountingStep n repS⟩⟩
  intro i j hEq
  rw [repCount_tower, repCount_tower] at hEq
  exact Fin.ext (natToTally_inj i.val j.val hEq)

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

theorem g1_exact_threshold (n : Nat) :
    (∃ enc : Fin n → Fin n, ∀ x y, enc x = enc y → x = y) ∧
    (∀ m : Nat, m < n → ¬ ∃ enc : Fin n → Fin m, ∀ x y, enc x = enc y → x = y) :=
  ⟨⟨id, fun _ _ h => h⟩, fun _ hm => pigeonhole_lt hm⟩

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

theorem encodeUnary_prefix_free :
    ∀ m n : Tally, ∀ rest₁ rest₂ : List UnaryGlyph,
      encodeUnary m ++ rest₁ = encodeUnary n ++ rest₂ → m = n ∧ rest₁ = rest₂
  | .empty, .empty, r₁, r₂, h => by
      simp only [encodeUnary, List.cons_append, List.nil_append] at h
      exact ⟨rfl, (List.cons.inj h).2⟩
  | .empty, .extend _, _, _, h => by
      simp only [encodeUnary, List.cons_append, List.nil_append] at h; cases h
  | .extend _, .empty, _, _, h => by
      simp only [encodeUnary, List.cons_append, List.nil_append] at h; cases h
  | .extend m, .extend n, r₁, r₂, h => by
      simp only [encodeUnary, List.cons_append] at h
      have ⟨hmn, hr⟩ := encodeUnary_prefix_free m n r₁ r₂ (List.cons.inj h).2
      exact ⟨congrArg Tally.extend hmn, hr⟩

def bitsToFin : (L : Nat) → (Fin L → Bool) → Fin (2 ^ L)
  | 0, _ => ⟨0, by decide⟩
  | L + 1, f =>
      let tail := bitsToFin L (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      let bit : Nat := if f ⟨0, Nat.zero_lt_succ L⟩ then 1 else 0
      ⟨bit + 2 * tail.val, by
        have ht := tail.isLt
        have hpow : 2 ^ (L + 1) = 2 ^ L * 2 := Nat.pow_succ 2 L
        have hbit : bit ≤ 1 := by dsimp only [bit]; split <;> decide
        omega⟩

theorem bitsToFin_inj : ∀ (L : Nat) (f g : Fin L → Bool),
    bitsToFin L f = bitsToFin L g → f = g
  | 0, _, _, _ => by
      funext i; exact False.elim (Nat.not_lt_zero i.val i.isLt)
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
          rw [hi0]; exact h0
      | succ k =>
          have hklt : k < L := by have := i.isLt; omega
          have hi' : i = ⟨k + 1, Nat.succ_lt_succ hklt⟩ := Fin.ext hi
          rw [hi']; exact congrFun htail ⟨k, hklt⟩

theorem g3_binary_width_lower_bound (L n : Nat) (h : 2 ^ L < n) :
    ¬ ∃ enc : Fin n → (Fin L → Bool), ∀ x y, enc x = enc y → x = y := by
  intro ⟨enc, hinj⟩
  apply pigeonhole_lt h
  refine ⟨fun x => bitsToFin L (enc x), ?_⟩
  intro x y hxy
  exact hinj x y (bitsToFin_inj L _ _ hxy)

/-! ## 2.6 Post-construction comparison with conventional `Nat` -/

abbrev tallyToNat := Aleph.Arithmetic.Tally.toNat

theorem tallyToNat_natToTally (n : Nat) : tallyToNat (natToTally n) = n :=
  Aleph.Arithmetic.Tally.toNat_ofNat n

theorem natToTally_tallyToNat (t : Tally) : natToTally (tallyToNat t) = t :=
  Aleph.Arithmetic.Tally.ofNat_toNat t

theorem tallyToNat_add (a b : Tally) :
    tallyToNat (tAdd a b) = tallyToNat a + tallyToNat b :=
  Aleph.Arithmetic.Tally.toNat_add a b

theorem tallyToNat_mul (a b : Tally) :
    tallyToNat (tMul a b) = tallyToNat a * tallyToNat b :=
  Aleph.Arithmetic.Tally.toNat_mul a b

theorem tally_iso_nat :
    (∀ n : Nat, tallyToNat (natToTally n) = n) ∧
    (∀ t : Tally, natToTally (tallyToNat t) = t) ∧
    (tallyToNat .empty = 0) ∧
    (∀ t : Tally, tallyToNat (.extend t) = Nat.succ (tallyToNat t)) ∧
    (∀ a b : Tally, tallyToNat (tAdd a b) = tallyToNat a + tallyToNat b) ∧
    (∀ a b : Tally, tallyToNat (tMul a b) = tallyToNat a * tallyToNat b) :=
  ⟨tallyToNat_natToTally, natToTally_tallyToNat, rfl, fun _ => rfl, tallyToNat_add, tallyToNat_mul⟩

theorem tallyLt_iff_before (a b : Tally) :
    TallyLt a b ↔ Aleph.Arithmetic.Tally.before a b := by
  induction a generalizing b with
  | empty =>
      cases b with
      | empty => exact ⟨fun h => False.elim (tallyLt_not_lt_empty _ h), fun h => False.elim (Nat.lt_irrefl _ h)⟩
      | extend b => exact ⟨fun _ => Nat.zero_lt_succ _, fun _ => .zero_lt b⟩
  | extend a ih =>
      cases b with
      | empty => exact ⟨fun h => False.elim (tallyLt_not_lt_empty _ h), fun h => False.elim (Nat.not_lt_zero _ h)⟩
      | extend b =>
          constructor
          · intro h
            cases h with | extend_lt h => exact Nat.succ_lt_succ ((ih b).mp h)
          · intro h
            exact .extend_lt ((ih b).mpr (Nat.lt_of_succ_lt_succ h))

#print axioms tallyLt_iff_before

end Aleph.GeneratedCounting

/-! ## Public theorem axiom census -/

#print axioms Aleph.GeneratedCounting.admit_answers_preceding
#print axioms Aleph.GeneratedCounting.bNat_sufficient
#print axioms Aleph.GeneratedCounting.bitsToFin_inj
#print axioms Aleph.GeneratedCounting.ch03_bridge_tower_exact_obstruction
#print axioms Aleph.GeneratedCounting.cm_drop_gen_extra_copy
#print axioms Aleph.GeneratedCounting.cm_drop_inj_fixedpoint
#print axioms Aleph.GeneratedCounting.cm_drop_sep_cycle
#print axioms Aleph.GeneratedCounting.cm_erasing_distinctions
#print axioms Aleph.GeneratedCounting.cm_frozen_snapshot
#print axioms Aleph.GeneratedCounting.cm_idempotent_addition
#print axioms Aleph.GeneratedCounting.cm_missing_extension
#print axioms Aleph.GeneratedCounting.cm_rebinding_meaning
#print axioms Aleph.GeneratedCounting.cm_repertoire_013_contains_own_count
#print axioms Aleph.GeneratedCounting.distinct_remove
#print axioms Aleph.GeneratedCounting.encodeUnary_inj
#print axioms Aleph.GeneratedCounting.encodeUnary_prefix_free
#print axioms Aleph.GeneratedCounting.g1_exact_threshold
#print axioms Aleph.GeneratedCounting.g3_binary_width_lower_bound
#print axioms Aleph.GeneratedCounting.memList_remove_iff
#print axioms Aleph.GeneratedCounting.natToTally_inj
#print axioms Aleph.GeneratedCounting.natToTally_tallyToNat
#print axioms Aleph.GeneratedCounting.not_mem_tower
#print axioms Aleph.GeneratedCounting.pigeonhole_fin
#print axioms Aleph.GeneratedCounting.pigeonhole_lt
#print axioms Aleph.GeneratedCounting.renewed_demand
#print axioms Aleph.GeneratedCounting.repCount_ext
#print axioms Aleph.GeneratedCounting.repCount_swap
#print axioms Aleph.GeneratedCounting.repCount_tower
#print axioms Aleph.GeneratedCounting.repListCount_ext
#print axioms Aleph.GeneratedCounting.repListCount_remove
#print axioms Aleph.GeneratedCounting.sep_and_inj_force_no_fin
#print axioms Aleph.GeneratedCounting.tMul_assoc
#print axioms Aleph.GeneratedCounting.tMul_comm
#print axioms Aleph.GeneratedCounting.tMul_distrib_left
#print axioms Aleph.GeneratedCounting.tMul_distrib_right
#print axioms Aleph.GeneratedCounting.tMul_empty_left
#print axioms Aleph.GeneratedCounting.tMul_empty_right
#print axioms Aleph.GeneratedCounting.tMul_eq_empty_iff
#print axioms Aleph.GeneratedCounting.tMul_extend_left
#print axioms Aleph.GeneratedCounting.tMul_extend_right
#print axioms Aleph.GeneratedCounting.tMul_one_left
#print axioms Aleph.GeneratedCounting.tMul_one_right
#print axioms Aleph.GeneratedCounting.tallyLt_extend_iff
#print axioms Aleph.GeneratedCounting.tallyLt_extend_self
#print axioms Aleph.GeneratedCounting.tallyLt_irrefl
#print axioms Aleph.GeneratedCounting.tallyLt_not_lt_empty
#print axioms Aleph.GeneratedCounting.tallyLt_of_add_right
#print axioms Aleph.GeneratedCounting.tallyLt_of_lt_extend
#print axioms Aleph.GeneratedCounting.tallyLt_trans
#print axioms Aleph.GeneratedCounting.tallyRec_empty
#print axioms Aleph.GeneratedCounting.tallyRec_extend
#print axioms Aleph.GeneratedCounting.tallyToNat_add
#print axioms Aleph.GeneratedCounting.tallyToNat_mul
#print axioms Aleph.GeneratedCounting.tallyToNat_natToTally
#print axioms Aleph.GeneratedCounting.tally_ind
#print axioms Aleph.GeneratedCounting.tally_initial
#print axioms Aleph.GeneratedCounting.tally_iso_nat
#print axioms Aleph.GeneratedCounting.tally_ne_isApart
#print axioms Aleph.GeneratedCounting.tower_mem_iff
#print axioms Aleph.GeneratedCounting.zero_distinct_from_occurrence_of_zero
