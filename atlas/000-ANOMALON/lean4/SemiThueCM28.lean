import Core

set_option autoImplicit false

/-!
# AnomalonV000.SemiThueCM28

AuthorityEffect: None.
Terms: `AnomalonV000.Core` (`Init` only). Zero Mathlib, zero `sorry`, zero `admit`,
zero custom axioms, zero `native_decide`, zero `unsafe`.
Formalizes `CM28` (`GAP-07`): finite Semi-Thue rewriting systems have decidable single-step
execution (`mem_execOneStep_iff`), escape every fixed search depth (`cm28_bounded_depth_incomplete`),
faithfully simulate deterministic 1-tape Turing machine halting (`tm_halts_iff_stReach`),
(`cm28_semithue_reach_undecidable_of_universal` is kept as a record: its term `hdiag` cannot hold; use
`AuditRepairs.reach_not_in_class_of_halting`), and contrast with a decidable
length-reducing fragment (`length_reducing_stReach_decidable`, `execReachLengthReducing`).
-/

namespace AnomalonV000.SemiThueCM28

/-! ## 1. Finite Semi-Thue rewriting systems -/

structure STRule (α : Type) where
  lhs : List α
  rhs : List α
  deriving DecidableEq, Repr

/-- Single Semi-Thue rewrite step matching `PFP.Rewriting.SemiThue`. -/
def STStep {α : Type} (R : List (STRule α)) (u v : List α) : Prop :=
  ∃ r ∈ R, ∃ l s : List α, u = l ++ r.lhs ++ s ∧ v = l ++ r.rhs ++ s

/-- Reflexive-transitive closure of `STStep`. -/
inductive STReach {α : Type} (R : List (STRule α)) : List α → List α → Prop
  | refl (u : List α) : STReach R u u
  | step {u v w : List α} : STStep R u v → STReach R v w → STReach R u w

theorem STReach.single {α : Type} {R : List (STRule α)} {u v : List α}
    (h : STStep R u v) : STReach R u v :=
  .step h (.refl v)

theorem STReach.trans {α : Type} {R : List (STRule α)} {u v w : List α}
    (h1 : STReach R u v) (h2 : STReach R v w) : STReach R u w := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

/-- Bounded-depth Semi-Thue reachability (at most `d` steps). -/
inductive STReachIn {α : Type} (R : List (STRule α)) : Nat → List α → List α → Prop
  | refl {d : Nat} (u : List α) : STReachIn R d u u
  | step {d : Nat} {u v w : List α} :
      STStep R u v → STReachIn R d v w → STReachIn R (d + 1) u w

theorem STReachIn.toReach {α : Type} {R : List (STRule α)} {d : Nat} {u v : List α}
    (h : STReachIn R d u v) : STReach R u v := by
  induction h with
  | refl u => exact .refl u
  | step hs _ ih => exact .step hs ih

theorem STReachIn.mono {α : Type} {R : List (STRule α)} {d d' : Nat} {u v : List α}
    (h : STReachIn R d u v) (hd : d ≤ d') : STReachIn R d' u v := by
  induction h generalizing d' with
  | refl u => exact .refl u
  | step hs _ ih =>
    cases d' with
    | zero => omega
    | succ k => exact .step hs (ih (Nat.le_of_succ_le_succ hd))

/-! ## 2. Executable single-step semantics (sound and complete) -/

def listSplits {α : Type} : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: xs => ([], x :: xs) :: (listSplits xs).map fun (l, s) => (x :: l, s)

theorem mem_listSplits_iff {α : Type} (u l s : List α) :
    (l, s) ∈ listSplits u ↔ u = l ++ s := by
  induction u generalizing l s with
  | nil =>
    simp only [listSplits, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; rfl
    · intro h; exact List.append_eq_nil_iff.mp h.symm
  | cons x xs ih =>
    simp only [listSplits, List.mem_cons, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨⟨l', s'⟩, hm, rfl, rfl⟩)
      · rfl
      · simp [(ih l' s').mp hm]
    · intro h
      cases l with
      | nil => left; exact ⟨rfl, by simpa using h.symm⟩
      | cons y ys =>
        right
        simp only [List.cons_append, List.cons.injEq] at h
        exact ⟨(ys, s), (ih ys s).mpr h.2, by simp [h.1], rfl⟩

def stripPrefix? {α : Type} [DecidableEq α] : List α → List α → Option (List α)
  | [], rest => some rest
  | _ :: _, [] => none
  | p :: ps, x :: xs => if p = x then stripPrefix? ps xs else none

theorem stripPrefix?_eq_some_iff {α : Type} [DecidableEq α] (p rest s : List α) :
    stripPrefix? p rest = some s ↔ rest = p ++ s := by
  induction p generalizing rest with
  | nil => simp [stripPrefix?, eq_comm]
  | cons a ps ih =>
    cases rest with
    | nil => simp [stripPrefix?]
    | cons x xs =>
      unfold stripPrefix?
      by_cases hax : a = x
      · subst hax; simp only [↓reduceIte, ih, List.cons_append, List.cons.injEq, true_and]
      · simp [hax, Ne.symm hax]

/-- Executable enumeration of all one-step Semi-Thue successors of `u`. -/
def execOneStep {α : Type} [DecidableEq α] (R : List (STRule α)) (u : List α) :
    List (List α) :=
  R.flatMap fun r =>
    (listSplits u).filterMap fun (l, rest) =>
      (stripPrefix? r.lhs rest).map fun s => l ++ r.rhs ++ s

/-- Single-step execution of any finite Semi-Thue system is exact and decidable. -/
theorem mem_execOneStep_iff {α : Type} [DecidableEq α] (R : List (STRule α))
    (u v : List α) : v ∈ execOneStep R u ↔ STStep R u v := by
  simp only [execOneStep, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff,
    STStep, Prod.exists]
  constructor
  · rintro ⟨r, hr, l, rest, hsp, s, hpre, rfl⟩
    have hu := (mem_listSplits_iff u l rest).mp hsp
    have hrest := (stripPrefix?_eq_some_iff r.lhs rest s).mp hpre
    exact ⟨r, hr, l, s, by rw [hu, hrest, List.append_assoc], rfl⟩
  · rintro ⟨r, hr, l, s, hu, hv⟩
    refine ⟨r, hr, l, r.lhs ++ s, ?_, s, ?_, hv.symm⟩
    · exact (mem_listSplits_iff u l (r.lhs ++ s)).mpr (by rw [hu, List.append_assoc])
    · exact (stripPrefix?_eq_some_iff r.lhs (r.lhs ++ s) s).mpr rfl

/-! ## 3. Concrete unbounded-depth witness (`CM28` bounded-depth failure) -/

private theorem stStep_dup_len {u v : List Unit}
    (h : STStep [⟨[()], [(), ()]⟩] u v) : v.length = u.length + 1 := by
  obtain ⟨r, hr, l, s, rfl, rfl⟩ := h
  simp only [List.mem_singleton] at hr
  subst hr
  simp [List.length_append]
  omega

private theorem stReachIn_dup_len {d : Nat} {u v : List Unit}
    (h : STReachIn [⟨[()], [(), ()]⟩] d u v) : v.length ≤ u.length + d := by
  induction h with
  | refl u => omega
  | step hs _ ih =>
    have hl := stStep_dup_len hs
    omega

private theorem stReach_dup_exists : ∀ k : Nat,
    STReach [⟨[()], [(), ()]⟩] [()] (List.replicate (k + 1) ())
  | 0 => .refl _
  | k + 1 =>
    .trans (stReach_dup_exists k)
      (.single ⟨⟨[()], [(), ()]⟩, List.mem_cons_self .., [], List.replicate k (),
        by simp [List.replicate_succ], by simp [List.replicate_succ]⟩)

/-- A 1-rule executable Semi-Thue system whose reachability language escapes every fixed depth `d`. -/
theorem cm28_bounded_depth_incomplete :
    let R : List (STRule Unit) := [⟨[()], [(), ()]⟩]
    ∀ d : Nat, ∃ v : List Unit, STReach R [()] v ∧ ¬ STReachIn R d [()] v := by
  intro R d
  refine ⟨List.replicate (d + 2) (), stReach_dup_exists (d + 1), ?_⟩
  intro h
  have hle := stReachIn_dup_len h
  simp [List.length_replicate] at hle
  omega

/-! ## 4. Unique-marker list splitting helper -/

private theorem split_unique_marker {α : Type} {m : α}
    {l₁ l₂ r₁ r₂ : List α} (h₁ : m ∉ l₁) (h₂ : m ∉ l₂)
    (heq : l₁ ++ m :: r₁ = l₂ ++ m :: r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simpa using heq
    | cons b bs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1 ▸ List.mem_cons_self ..) h₂
  | cons a as ih =>
    cases l₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact absurd (heq.1.symm ▸ List.mem_cons_self ..) h₁
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have h1' : m ∉ as := fun hm => h₁ (List.mem_cons_of_mem _ hm)
      have h2' : m ∉ bs := fun hm => h₂ (List.mem_cons_of_mem _ hm)
      obtain ⟨hl, hr⟩ := ih h1' h2' heq.2
      exact ⟨by rw [heq.1, hl], hr⟩

private theorem split_at_single_occ {α : Type} {m : α}
    {l₁ l₂ r₁ r₂ : List α} (hm_l2 : m ∉ l₂) (hm_r2 : m ∉ r₂)
    (heq : l₁ ++ m :: r₁ = l₂ ++ m :: r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  have haux : ∀ (bs as : List α), m ∉ bs → as ++ m :: r₁ = bs ++ m :: r₂ → m ∉ as := by
    intro bs
    induction bs with
    | nil =>
      intro as _ h hmem
      cases as with
      | nil => cases hmem
      | cons a as' =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        have : m ∈ as' ++ m :: r₁ := by
          rcases List.mem_cons.mp hmem with rfl | hm'
          · exact List.mem_append_right _ (List.mem_cons_self ..)
          · exact List.mem_append_left _ hm'
        rw [h.2] at this
        exact hm_r2 this
    | cons b bs' ih =>
      intro as hbs h hmem
      cases as with
      | nil => cases hmem
      | cons a as' =>
        simp only [List.cons_append, List.cons.injEq] at h
        rcases List.mem_cons.mp hmem with rfl | hm'
        · exact hbs (h.1 ▸ List.mem_cons_self ..)
        · exact ih as' (fun hm => hbs (List.mem_cons_of_mem _ hm)) h.2 hm'
  exact split_unique_marker (haux l₂ l₁ hm_l2 heq) hm_l2 heq

/-- Match the last element of `xs.reverse` when `xs = l ++ [y]`. -/
private theorem eq_append_singleton_of_rev_cons {α : Type} {xs l : List α} {a y : α}
    (h : l ++ [a] = xs ++ [y]) : l = xs ∧ a = y := by
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons.injEq] at hr
  exact ⟨by have := congrArg List.reverse hr.2; simpa using this, hr.1⟩

private theorem rev_eq_empty_of_eq_nil {α : Type} {xs : List α} (h : xs.reverse = []) :
    xs = [] := by
  have := congrArg List.reverse h
  simpa using this

/-! ## 5. Faithful reduction from deterministic 1-tape Turing machine halting -/

inductive Dir
  | left
  | right
  deriving DecidableEq, Repr

structure FinTM (q s : Nat) where
  hq : 0 < q
  hs : 0 < s
  halt : Fin q
  delta : Fin q → Fin s → Fin q × Fin s × Dir

def FinTM.blank {q s : Nat} (M : FinTM q s) : Fin s := ⟨0, M.hs⟩

structure TMConfig (q s : Nat) where
  state : Fin q
  leftRev : List (Fin s)
  head : Fin s
  right : List (Fin s)
  deriving DecidableEq, Repr

def TMStep {q s : Nat} (M : FinTM q s) (c c' : TMConfig q s) : Prop :=
  c.state ≠ M.halt ∧
  let (q', w, d) := M.delta c.state c.head
  match d with
  | .right =>
    match c.right with
    | [] => c' = ⟨q', w :: c.leftRev, M.blank, []⟩
    | r :: rs => c' = ⟨q', w :: c.leftRev, r, rs⟩
  | .left =>
    match c.leftRev with
    | [] => c' = ⟨q', [], M.blank, w :: c.right⟩
    | l :: ls => c' = ⟨q', ls, l, w :: c.right⟩

inductive TMReach {q s : Nat} (M : FinTM q s) : TMConfig q s → TMConfig q s → Prop
  | refl (c : TMConfig q s) : TMReach M c c
  | step {c1 c2 c3 : TMConfig q s} : TMStep M c1 c2 → TMReach M c2 c3 → TMReach M c1 c3

def TMHalts {q s : Nat} (M : FinTM q s) (init : TMConfig q s) : Prop :=
  ∃ cf : TMConfig q s, TMReach M init cf ∧ cf.state = M.halt

inductive TMSym (q s : Nat)
  | L
  | R
  | tape (a : Fin s)
  | st (p : Fin q)
  | halted
  deriving DecidableEq, Repr

def encodeConfig {q s : Nat} (c : TMConfig q s) : List (TMSym q s) :=
  [.L] ++ c.leftRev.reverse.map .tape ++ [.st c.state, .tape c.head] ++
    c.right.map .tape ++ [.R]

def haltWord (q s : Nat) : List (TMSym q s) := [.halted]

def IsHaltingWord {q s : Nat} (w : List (TMSym q s)) : Prop :=
  ∃ ls rs : List (Fin s), w = [.L] ++ ls.map .tape ++ [.halted] ++ rs.map .tape ++ [.R]

def tmTransRules {q s : Nat} (M : FinTM q s) : List (STRule (TMSym q s)) :=
  (List.finRange q).flatMap fun p =>
    if p = M.halt then []
    else
      (List.finRange s).flatMap fun a =>
        let (q', w, d) := M.delta p a
        match d with
        | .right =>
          [⟨[.st p, .tape a, .R], [.tape w, .st q', .tape M.blank, .R]⟩] ++
          (List.finRange s).map fun r =>
            ⟨[.st p, .tape a, .tape r], [.tape w, .st q', .tape r]⟩
        | .left =>
          [⟨[.L, .st p, .tape a], [.L, .st q', .tape M.blank, .tape w]⟩] ++
          (List.finRange s).map fun l =>
            ⟨[.tape l, .st p, .tape a], [.st q', .tape l, .tape w]⟩

def tmHaltRules {q s : Nat} (M : FinTM q s) : List (STRule (TMSym q s)) :=
  [⟨[.st M.halt], [.halted]⟩, ⟨[.L, .halted, .R], [.halted]⟩] ++
  (List.finRange s).flatMap fun a =>
    [⟨[.tape a, .halted], [.halted]⟩, ⟨[.halted, .tape a], [.halted]⟩]

def tmToSemiThue {q s : Nat} (M : FinTM q s) : List (STRule (TMSym q s)) :=
  tmTransRules M ++ tmHaltRules M

private theorem marker_not_in_tape {q s : Nat} (xs : List (Fin s)) {m : TMSym q s}
    (hm : ∀ a, m ≠ .tape a) : m ∉ xs.map .tape := by
  intro h
  obtain ⟨a, _, ha⟩ := List.mem_map.mp h
  exact hm a ha.symm

private theorem st_not_in_tape {q s : Nat} (xs : List (Fin s)) (p : Fin q) :
    TMSym.st p ∉ xs.map .tape :=
  marker_not_in_tape xs (fun _ h => by cases h)

private theorem halted_not_in_tape {q s : Nat} (xs : List (Fin s)) :
    (TMSym.halted : TMSym q s) ∉ xs.map .tape :=
  marker_not_in_tape xs (fun _ h => by cases h)

private theorem L_not_in_tape {q s : Nat} (xs : List (Fin s)) :
    (TMSym.L : TMSym q s) ∉ xs.map .tape :=
  marker_not_in_tape xs (fun _ h => by cases h)

private theorem split_encode_at_st {q s : Nat} (c : TMConfig q s) (p : Fin q)
    {l tail : List (TMSym q s)}
    (heq : l ++ .st p :: tail = encodeConfig c) :
    p = c.state ∧
    l = .L :: c.leftRev.reverse.map .tape ∧
    tail = .tape c.head :: (c.right.map .tape ++ [.R]) := by
  have hp : p = c.state := by
    have hmem : TMSym.st p ∈ encodeConfig c := by rw [← heq]; simp
    unfold encodeConfig at hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (((hL | hlr) | (hst | hhd)) | hrr) | hR
    · cases hL
    · exact absurd hlr (st_not_in_tape _ p)
    · exact TMSym.st.inj hst
    · cases hhd
    · exact absurd hrr (st_not_in_tape _ p)
    · cases hR
  subst hp
  have hnl : TMSym.st c.state ∉ (.L :: c.leftRev.reverse.map .tape) := by
    intro hm
    rcases List.mem_cons.mp hm with h1 | h2
    · cases h1
    · exact st_not_in_tape _ c.state h2
  have hnr : TMSym.st c.state ∉ (.tape c.head :: (c.right.map .tape ++ [.R])) := by
    intro hm
    rcases List.mem_cons.mp hm with h1 | h2
    · cases h1
    · rcases List.mem_append.mp h2 with h2a | h2b
      · exact st_not_in_tape _ c.state h2a
      · cases List.mem_singleton.mp h2b
  have heq' : l ++ .st c.state :: tail =
      (.L :: c.leftRev.reverse.map .tape) ++ .st c.state :: (.tape c.head :: (c.right.map .tape ++ [.R])) := by
    simpa [encodeConfig, List.append_assoc] using heq
  obtain ⟨hl, ht⟩ := split_at_single_occ hnl hnr heq'
  exact ⟨rfl, hl, ht⟩

private theorem split_halting_at_halted {q s : Nat} (ls rs : List (Fin s))
    {l tail : List (TMSym q s)}
    (heq : l ++ .halted :: tail = [.L] ++ ls.map .tape ++ [.halted] ++ rs.map .tape ++ [.R]) :
    l = .L :: ls.map .tape ∧ tail = rs.map .tape ++ [.R] := by
  have heq' : l ++ .halted :: tail = (.L :: ls.map .tape) ++ .halted :: (rs.map .tape ++ [.R]) := by
    simpa [List.append_assoc] using heq
  have hnl : (TMSym.halted : TMSym q s) ∉ (.L :: ls.map .tape) := by
    intro hm
    rcases List.mem_cons.mp hm with h1 | h2
    · cases h1
    · exact halted_not_in_tape _ h2
  have hnr : (TMSym.halted : TMSym q s) ∉ (rs.map .tape ++ [.R]) := by
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact halted_not_in_tape _ h1
    · cases List.mem_singleton.mp h2
  exact split_at_single_occ hnl hnr heq'

private theorem no_st_in_halting {q s : Nat} (ls rs : List (Fin s)) (p : Fin q) :
    TMSym.st p ∉ [.L] ++ ls.map .tape ++ [.halted] ++ rs.map .tape ++ [.R] := by
  intro hm
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with (((hL | h1) | h2) | h3) | hR
  · cases hL
  · exact st_not_in_tape _ p h1
  · cases h2
  · exact st_not_in_tape _ p h3
  · cases hR

private theorem no_halted_in_encode {q s : Nat} (c : TMConfig q s) :
    (TMSym.halted : TMSym q s) ∉ encodeConfig c := by
  intro hm
  unfold encodeConfig at hm
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with (((hL | h1) | (h2 | h3)) | h4) | hR
  · cases hL
  · exact halted_not_in_tape _ h1
  · cases h2
  · cases h3
  · exact halted_not_in_tape _ h4
  · cases hR

private theorem tm_step_implies_stStep {q s : Nat} (M : FinTM q s) {c c' : TMConfig q s}
    (h : TMStep M c c') : STStep (tmToSemiThue M) (encodeConfig c) (encodeConfig c') := by
  obtain ⟨hnh, hstep⟩ := h
  unfold tmToSemiThue
  cases hd : M.delta c.state c.head with
  | mk q' rest =>
    cases rest with
    | mk w d =>
      simp only [hd] at hstep
      have hmem_trans : ∀ r ∈ (match d with
          | .right =>
            [(⟨[.st c.state, .tape c.head, .R], [.tape w, .st q', .tape M.blank, .R]⟩ : STRule (TMSym q s))] ++
            (List.finRange s).map fun r0 =>
              (⟨[.st c.state, .tape c.head, .tape r0], [.tape w, .st q', .tape r0]⟩ : STRule (TMSym q s))
          | .left =>
            [(⟨[.L, .st c.state, .tape c.head], [.L, .st q', .tape M.blank, .tape w]⟩ : STRule (TMSym q s))] ++
            (List.finRange s).map fun l0 =>
              (⟨[.tape l0, .st c.state, .tape c.head], [.st q', .tape l0, .tape w]⟩ : STRule (TMSym q s))),
          r ∈ tmTransRules M := by
        intro r hr
        unfold tmTransRules
        refine List.mem_flatMap.mpr ⟨c.state, List.mem_finRange _, ?_⟩
        simp only [hnh, ↓reduceIte]
        refine List.mem_flatMap.mpr ⟨c.head, List.mem_finRange _, ?_⟩
        simpa [hd] using hr
      cases d with
      | right =>
        cases hr : c.right with
        | nil =>
          simp only [hr] at hstep; subst hstep
          refine ⟨⟨[.st c.state, .tape c.head, .R], [.tape w, .st q', .tape M.blank, .R]⟩,
            List.mem_append_left _ (hmem_trans _ (by simp)),
            [.L] ++ c.leftRev.reverse.map .tape, [], ?_, ?_⟩
          · simp [encodeConfig, hr, List.append_assoc]
          · simp [encodeConfig, List.reverse_cons, List.append_assoc]
        | cons r rs =>
          simp only [hr] at hstep; subst hstep
          refine ⟨⟨[.st c.state, .tape c.head, .tape r], [.tape w, .st q', .tape r]⟩,
            List.mem_append_left _ (hmem_trans _ (by
              simp only [List.mem_append, List.mem_map]
              exact Or.inr ⟨r, List.mem_finRange _, rfl⟩)),
            [.L] ++ c.leftRev.reverse.map .tape, rs.map .tape ++ [.R], ?_, ?_⟩
          · simp [encodeConfig, hr, List.append_assoc]
          · simp [encodeConfig, List.reverse_cons, List.append_assoc]
      | left =>
        cases hl : c.leftRev with
        | nil =>
          simp only [hl] at hstep; subst hstep
          refine ⟨⟨[.L, .st c.state, .tape c.head], [.L, .st q', .tape M.blank, .tape w]⟩,
            List.mem_append_left _ (hmem_trans _ (by simp)),
            [], c.right.map .tape ++ [.R], ?_, ?_⟩
          · simp [encodeConfig, hl]
          · simp [encodeConfig]
        | cons l ls =>
          simp only [hl] at hstep; subst hstep
          refine ⟨⟨[.tape l, .st c.state, .tape c.head], [.st q', .tape l, .tape w]⟩,
            List.mem_append_left _ (hmem_trans _ (by
              simp only [List.mem_append, List.mem_map]
              exact Or.inr ⟨l, List.mem_finRange _, rfl⟩)),
            [.L] ++ ls.reverse.map .tape, c.right.map .tape ++ [.R], ?_, ?_⟩
          · simp [encodeConfig, hl, List.reverse_cons, List.append_assoc]
          · simp [encodeConfig, List.append_assoc]

private theorem halting_erase_right {q s : Nat} (M : FinTM q s) :
    ∀ rs : List (Fin s),
      STReach (tmToSemiThue M) ([.L, .halted] ++ rs.map .tape ++ [.R]) (haltWord q s)
  | [] =>
    .single ⟨⟨[.L, .halted, .R], [.halted]⟩,
      List.mem_append_right _ (by simp [tmHaltRules]), [], [], by simp, by simp [haltWord]⟩
  | a :: rs =>
    .step ⟨⟨[.halted, .tape a], [.halted]⟩,
      List.mem_append_right _ (by
        simp only [tmHaltRules, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨a, List.mem_finRange _, by simp⟩),
      [.L], rs.map .tape ++ [.R], by simp, by simp⟩
      (halting_erase_right M rs)

private theorem halting_erase_left {q s : Nat} (M : FinTM q s) :
    ∀ (lsRev rs : List (Fin s)),
      STReach (tmToSemiThue M) ([.L] ++ lsRev.reverse.map .tape ++ [.halted] ++ rs.map .tape ++ [.R])
        (haltWord q s)
  | [], rs => by simpa [List.append_assoc] using halting_erase_right M rs
  | a :: lsRev, rs => by
    refine .step ⟨⟨[.tape a, .halted], [.halted]⟩,
      List.mem_append_right _ (by
        simp only [tmHaltRules, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨a, List.mem_finRange _, by simp⟩),
      [.L] ++ lsRev.reverse.map .tape, rs.map .tape ++ [.R], ?_, ?_⟩
      (halting_erase_left M lsRev rs)
    · simp [List.reverse_cons, List.append_assoc]
    · simp [List.append_assoc]

private theorem halted_config_reaches_haltWord {q s : Nat} (M : FinTM q s) (c : TMConfig q s)
    (hh : c.state = M.halt) : STReach (tmToSemiThue M) (encodeConfig c) (haltWord q s) := by
  have hstep : STStep (tmToSemiThue M) (encodeConfig c)
      ([.L] ++ c.leftRev.reverse.map .tape ++ [.halted] ++ (c.head :: c.right).map .tape ++ [.R]) :=
    ⟨⟨[.st M.halt], [.halted]⟩,
      List.mem_append_right _ (by simp [tmHaltRules]),
      [.L] ++ c.leftRev.reverse.map .tape, (c.head :: c.right).map .tape ++ [.R],
      by simp [encodeConfig, hh, List.append_assoc],
      by simp [List.append_assoc]⟩
  exact .step hstep (halting_erase_left M c.leftRev (c.head :: c.right))

/-- Forward simulation: if `M` halts from `init`, its Semi-Thue encoding reaches `haltWord`. -/
theorem tm_halts_to_stReach {q s : Nat} (M : FinTM q s) {init : TMConfig q s}
    (h : TMHalts M init) : STReach (tmToSemiThue M) (encodeConfig init) (haltWord q s) := by
  obtain ⟨cf, hr, hhalt⟩ := h
  induction hr with
  | refl c => exact halted_config_reaches_haltWord M c hhalt
  | step hs _ ih => exact .step (tm_step_implies_stStep M hs) (ih hhalt)

/-- Backward single-step classification from a valid TM configuration word. -/
private theorem stStep_from_encodeConfig {q s : Nat} (M : FinTM q s) (c : TMConfig q s)
    {v : List (TMSym q s)} (h : STStep (tmToSemiThue M) (encodeConfig c) v) :
    (∃ c', TMStep M c c' ∧ v = encodeConfig c') ∨
    (c.state = M.halt ∧ IsHaltingWord v) := by
  obtain ⟨r, hr, l, tail, hu, hv⟩ := h
  simp only [tmToSemiThue, List.mem_append] at hr
  rcases hr with hrT | hrH
  · unfold tmTransRules at hrT
    obtain ⟨p, _, hrp⟩ := List.mem_flatMap.mp hrT
    by_cases hph : p = M.halt
    · simp [hph] at hrp
    · simp only [hph, ↓reduceIte] at hrp
      obtain ⟨a, _, hra⟩ := List.mem_flatMap.mp hrp
      cases hd : M.delta p a with
      | mk q' rest =>
        cases rest with
        | mk w d =>
          simp only [hd] at hra
          cases d with
          | right =>
            simp only [List.mem_append, List.mem_singleton, List.mem_map] at hra
            rcases hra with rfl | ⟨rx, _, rfl⟩
            · obtain ⟨hp, hl, ht⟩ := split_encode_at_st c p (l := l) (tail := .tape a :: .R :: tail)
                (by simpa [List.append_assoc] using hu.symm)
              subst hp
              simp only [List.cons.injEq, TMSym.tape.injEq] at ht
              have ha : a = c.head := ht.1
              subst ha
              cases hcr : c.right with
              | nil =>
                simp only [hcr, List.map_nil, List.nil_append, List.cons.injEq, true_and] at ht
                left
                refine ⟨⟨q', w :: c.leftRev, M.blank, []⟩, ⟨hph, by simp [hd, hcr]⟩, ?_⟩
                rw [hv, hl, ht]
                simp [encodeConfig, List.reverse_cons, List.append_assoc]
              | cons y ys =>
                simp [hcr] at ht
            · obtain ⟨hp, hl, ht⟩ := split_encode_at_st c p (l := l) (tail := .tape a :: .tape rx :: tail)
                (by simpa [List.append_assoc] using hu.symm)
              subst hp
              simp only [List.cons.injEq, TMSym.tape.injEq] at ht
              have ha : a = c.head := ht.1
              subst ha
              cases hcr : c.right with
              | nil => simp [hcr] at ht
              | cons y ys =>
                have ht' : .tape rx :: tail = .tape y :: (ys.map .tape ++ [.R]) := by
                  simpa [hcr] using ht.2
                simp only [List.cons.injEq, TMSym.tape.injEq] at ht'
                have hrx : rx = y := ht'.1
                subst hrx
                left
                refine ⟨⟨q', w :: c.leftRev, rx, ys⟩, ⟨hph, by simp [hd, hcr]⟩, ?_⟩
                rw [hv, hl, ht'.2]
                simp [encodeConfig, List.reverse_cons, List.append_assoc]
          | left =>
            simp only [List.mem_append, List.mem_singleton, List.mem_map] at hra
            rcases hra with rfl | ⟨lx, _, rfl⟩
            · obtain ⟨hp, hl, ht⟩ := split_encode_at_st c p (l := l ++ [.L]) (tail := .tape a :: tail)
                (by simpa [List.append_assoc] using hu.symm)
              subst hp
              simp only [List.cons.injEq, TMSym.tape.injEq] at ht
              have ha : a = c.head := ht.1
              subst ha
              cases hl0 : l with
              | nil =>
                simp only [hl0, List.nil_append, List.cons.injEq, true_and] at hl
                have hrev : c.leftRev.reverse = [] := by
                  cases hrr : c.leftRev.reverse with
                  | nil => rfl
                  | cons _ _ => simp [hrr] at hl
                have hcl : c.leftRev = [] := rev_eq_empty_of_eq_nil hrev
                left
                refine ⟨⟨q', [], M.blank, w :: c.right⟩, ⟨hph, by simp [hd, hcl]⟩, ?_⟩
                rw [hv, hl0, ht.2]
                simp [encodeConfig]
              | cons x xs =>
                simp only [hl0, List.cons_append, List.cons.injEq] at hl
                have hmem : (TMSym.L : TMSym q s) ∈ c.leftRev.reverse.map .tape := by
                  rw [← hl.2]; simp
                exact absurd hmem (L_not_in_tape _)
            · obtain ⟨hp, hl, ht⟩ := split_encode_at_st c p (l := l ++ [.tape lx]) (tail := .tape a :: tail)
                (by simpa [List.append_assoc] using hu.symm)
              subst hp
              simp only [List.cons.injEq, TMSym.tape.injEq] at ht
              have ha : a = c.head := ht.1
              subst ha
              cases hcl : c.leftRev with
              | nil =>
                simp only [hcl, List.reverse_nil, List.map_nil] at hl
                cases l with
                | nil => simp at hl
                | cons x xs =>
                  simp only [List.cons_append, List.cons.injEq] at hl
                  have := congrArg List.getLast? hl.2
                  simp at this
              | cons y ys =>
                have hl' : l ++ [.tape lx] = (.L :: ys.reverse.map .tape) ++ [.tape y] := by
                  simpa [hcl, List.reverse_cons, List.append_assoc] using hl
                obtain ⟨hpre, hlast⟩ := eq_append_singleton_of_rev_cons hl'
                have hlx : lx = y := TMSym.tape.inj hlast
                subst hlx
                left
                refine ⟨⟨q', ys, lx, w :: c.right⟩, ⟨hph, by simp [hd, hcl]⟩, ?_⟩
                rw [hv, hpre, ht.2]
                simp [encodeConfig, List.append_assoc]
  · simp only [tmHaltRules, List.mem_append, List.mem_cons, List.mem_flatMap,
      List.not_mem_nil, or_false] at hrH
    rcases hrH with (rfl | rfl) | ⟨a, _, (rfl | rfl)⟩
    · obtain ⟨hp, hl, ht⟩ := split_encode_at_st c M.halt (l := l) (tail := tail)
        (by simpa [List.append_assoc] using hu.symm)
      right
      refine ⟨hp.symm, c.leftRev.reverse, c.head :: c.right, ?_⟩
      rw [hv, hl, ht]
      simp [List.append_assoc]
    · exfalso; exact no_halted_in_encode c (by rw [hu]; simp)
    · exfalso; exact no_halted_in_encode c (by rw [hu]; simp)
    · exfalso; exact no_halted_in_encode c (by rw [hu]; simp)

/-- Backward single-step classification from a halting cleanup word: stays halting or finishes at `haltWord`. -/
private theorem stStep_from_halting {q s : Nat} (M : FinTM q s) {u v : List (TMSym q s)}
    (hu_h : IsHaltingWord u) (h : STStep (tmToSemiThue M) u v) :
    IsHaltingWord v ∨ v = haltWord q s := by
  obtain ⟨ls, rs, rfl⟩ := hu_h
  obtain ⟨r, hr, l, tail, hu, hv⟩ := h
  simp only [tmToSemiThue, List.mem_append] at hr
  rcases hr with hrT | hrH
  · exfalso
    unfold tmTransRules at hrT
    obtain ⟨p, _, hrp⟩ := List.mem_flatMap.mp hrT
    by_cases hph : p = M.halt
    · simp [hph] at hrp
    · simp only [hph, ↓reduceIte] at hrp
      obtain ⟨a, _, hra⟩ := List.mem_flatMap.mp hrp
      cases hd : M.delta p a with
      | mk q' rest =>
        cases rest with
        | mk w d =>
          simp only [hd] at hra
          have hmem_st : TMSym.st p ∈ r.lhs := by
            cases d <;> simp only [List.mem_append, List.mem_singleton, List.mem_map] at hra <;>
            rcases hra with rfl | ⟨_, _, rfl⟩ <;> simp
          exact no_st_in_halting ls rs p (by rw [hu]; simp [hmem_st])
  · simp only [tmHaltRules, List.mem_append, List.mem_cons, List.mem_flatMap,
      List.not_mem_nil, or_false] at hrH
    rcases hrH with (rfl | rfl) | ⟨a, _, (rfl | rfl)⟩
    · exfalso; exact no_st_in_halting ls rs M.halt (by rw [hu]; simp)
    · obtain ⟨hl, ht⟩ := split_halting_at_halted ls rs (l := l ++ [.L]) (tail := .R :: tail)
        (by simpa [List.append_assoc] using hu.symm)
      cases l with
      | nil =>
        cases rs with
        | nil =>
          simp only [List.map_nil, List.nil_append, List.cons.injEq, true_and] at ht
          right
          rw [hv, ht]
          simp [haltWord]
        | cons _ _ => simp at ht
      | cons x xs =>
        simp only [List.cons_append, List.cons.injEq] at hl
        have hmem : (TMSym.L : TMSym q s) ∈ ls.map .tape := by rw [← hl.2]; simp
        exact absurd hmem (L_not_in_tape _)
    · obtain ⟨hl, ht⟩ := split_halting_at_halted ls rs (l := l ++ [.tape a]) (tail := tail)
        (by simpa [List.append_assoc] using hu.symm)
      cases hrev : ls.reverse with
      | nil =>
        have hls : ls = [] := rev_eq_empty_of_eq_nil hrev
        subst hls
        simp only [List.map_nil] at hl
        cases l with
        | nil => simp at hl
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at hl
          have := congrArg List.getLast? hl.2
          simp at this
      | cons y ys =>
        have hls : ls = ys.reverse ++ [y] := by
          have := congrArg List.reverse hrev
          simpa using this
        have hl' : l ++ [.tape a] = (.L :: ys.reverse.map .tape) ++ [.tape y] := by
          simpa [hls, List.append_assoc] using hl
        obtain ⟨hpre, _⟩ := eq_append_singleton_of_rev_cons hl'
        left
        refine ⟨ys.reverse, rs, ?_⟩
        rw [hv, hpre, ht]
        simp [List.append_assoc]
    · obtain ⟨hl, ht⟩ := split_halting_at_halted ls rs (l := l) (tail := .tape a :: tail)
        (by simpa [List.append_assoc] using hu.symm)
      cases rs with
      | nil => simp at ht
      | cons y ys =>
        simp only [List.map_cons, List.cons_append, List.cons.injEq, TMSym.tape.injEq] at ht
        left
        refine ⟨ls, ys, ?_⟩
        rw [hv, hl, ht.2]
        simp [List.append_assoc]

private theorem stStep_from_haltWord_false {q s : Nat} (M : FinTM q s)
    {v : List (TMSym q s)} (h : STStep (tmToSemiThue M) (haltWord q s) v) : False := by
  obtain ⟨r, hr, l, tail, hu, _⟩ := h
  have hlen : r.lhs.length ≤ 1 := by
    have := congrArg List.length hu
    simp [haltWord, List.length_append] at this
    omega
  simp only [tmToSemiThue, List.mem_append] at hr
  rcases hr with hrT | hrH
  · unfold tmTransRules at hrT
    obtain ⟨p, _, hrp⟩ := List.mem_flatMap.mp hrT
    by_cases hph : p = M.halt
    · simp [hph] at hrp
    · simp only [hph, ↓reduceIte] at hrp
      obtain ⟨a, _, hra⟩ := List.mem_flatMap.mp hrp
      cases hd : M.delta p a with
      | mk q' rest =>
        cases rest with
        | mk w d =>
          simp only [hd] at hra
          cases d <;> simp only [List.mem_append, List.mem_singleton, List.mem_map] at hra <;>
          rcases hra with rfl | ⟨_, _, rfl⟩ <;> simp at hlen
  · simp only [tmHaltRules, List.mem_append, List.mem_cons, List.mem_flatMap,
      List.not_mem_nil, or_false] at hrH
    rcases hrH with (rfl | rfl) | ⟨a, _, (rfl | rfl)⟩
    · have : TMSym.st M.halt ∈ haltWord q s := by rw [hu]; simp
      simp [haltWord] at this
    · simp at hlen
    · simp at hlen
    · simp at hlen

private theorem encodeConfig_ne_haltWord {q s : Nat} (c : TMConfig q s) :
    encodeConfig c ≠ haltWord q s := by
  intro h
  have := congrArg List.length h
  simp [encodeConfig, haltWord] at this

private theorem stReach_to_tmHalts_aux {q s : Nat} (M : FinTM q s)
    {u v : List (TMSym q s)} (hr : STReach (tmToSemiThue M) u v) :
    v = haltWord q s → ∀ c : TMConfig q s, u = encodeConfig c → TMHalts M c := by
  induction hr with
  | refl _ =>
    intro hv c hc
    exact absurd (hc.symm.trans hv) (encodeConfig_ne_haltWord c)
  | step hs _ ih =>
    intro hv c hc
    subst hc
    rcases stStep_from_encodeConfig M c hs with ⟨c', hstep, hveq⟩ | ⟨hh, _⟩
    · obtain ⟨cf, hrc, hcf⟩ := ih hv c' hveq
      exact ⟨cf, .step hstep hrc, hcf⟩
    · exact ⟨c, .refl c, hh⟩

/-- Exact faithful simulation equivalence (`CM28`): a deterministic 1-tape Turing machine
halts from `init` iff its finite Semi-Thue encoding reaches `haltWord`. -/
theorem tm_halts_iff_stReach {q s : Nat} (M : FinTM q s) (init : TMConfig q s) :
    TMHalts M init ↔ STReach (tmToSemiThue M) (encodeConfig init) (haltWord q s) :=
  ⟨tm_halts_to_stReach M, fun h => stReach_to_tmHalts_aux M h rfl init rfl⟩

/-! ## 6. Diagonalization undecidability barrier (`CM28`) -/

theorem diagonal_halting_undecidable {Code : Type} (H : Code → Code → Prop)
    (diag : (Code → Bool) → Code)
    (hdiag : ∀ f : Code → Bool, ∀ x : Code, H (diag f) x ↔ f x = false) :
    ¬ ∃ D : Code → Code → Bool, ∀ p x : Code, D p x = true ↔ H p x := by
  rintro ⟨D, hD⟩
  let e := diag fun x => D x x
  have h1 : H e e ↔ D e e = false := hdiag (fun x => D x x) e
  have h2 : D e e = true ↔ H e e := hD e e
  cases hv : D e e
  · have hh : H e e := h1.mpr hv
    have ht : D e e = true := h2.mpr hh
    rw [hv] at ht; cases ht
  · have hh : H e e := h2.mp hv
    have hf : D e e = false := h1.mp hh
    rw [hv] at hf; cases hf

theorem cm28_semithue_reach_undecidable_of_universal
    {Code : Type} {q s : Nat}
    (encodeM : Code → FinTM q s) (encodeIn : Code → TMConfig q s)
    (diag : (Code → Bool) → Code)
    (hdiag : ∀ f : Code → Bool, ∀ x : Code,
      TMHalts (encodeM (diag f)) (encodeIn x) ↔ f x = false) :
    ¬ ∃ decideReach : List (STRule (TMSym q s)) → List (TMSym q s) → List (TMSym q s) → Bool,
        ∀ (R : List (STRule (TMSym q s))) (u v : List (TMSym q s)),
          decideReach R u v = true ↔ STReach R u v := by
  rintro ⟨dec, hdec⟩
  apply diagonal_halting_undecidable (fun p x => TMHalts (encodeM p) (encodeIn x)) diag hdiag
  refine ⟨fun p x => dec (tmToSemiThue (encodeM p)) (encodeConfig (encodeIn x)) (haltWord q s), ?_⟩
  intro p x
  rw [hdec, tm_halts_iff_stReach]

/-! ## 7. Decidable fragment contrast: length-reducing Semi-Thue systems -/

def IsLengthReducing {α : Type} (R : List (STRule α)) : Prop :=
  ∀ r ∈ R, r.rhs.length < r.lhs.length

private theorem stStep_len_lt {α : Type} {R : List (STRule α)} (hred : IsLengthReducing R)
    {u v : List α} (h : STStep R u v) : v.length < u.length := by
  obtain ⟨r, hr, l, s, rfl, rfl⟩ := h
  have hlt := hred r hr
  simp only [List.length_append]
  omega

/-- Every derivation in a length-reducing Semi-Thue system finishes in at most `u.length` steps. -/
theorem length_reducing_stReach_iff_bounded {α : Type} {R : List (STRule α)}
    (hred : IsLengthReducing R) (u v : List α) :
    STReach R u v ↔ STReachIn R u.length u v := by
  constructor
  · intro hr
    induction hr with
    | refl w => exact .refl w
    | @step a b c hs _ ih =>
      have hlt : b.length < a.length := stStep_len_lt hred hs
      have hb : STReachIn R (a.length - 1) b c := ih.mono (Nat.le_sub_one_of_lt hlt)
      have hstep : STReachIn R (a.length - 1 + 1) a c := .step hs hb
      exact hstep.mono (by omega)
  · exact STReachIn.toReach

def execReachIn {α : Type} [DecidableEq α] (R : List (STRule α)) :
    Nat → List α → List α → Bool
  | 0, u, v => decide (u = v)
  | d + 1, u, v => decide (u = v) || (execOneStep R u).any (fun w => execReachIn R d w v)

theorem execReachIn_iff {α : Type} [DecidableEq α] (R : List (STRule α))
    (d : Nat) (u v : List α) : execReachIn R d u v = true ↔ STReachIn R d u v := by
  induction d generalizing u with
  | zero =>
    simp only [execReachIn, decide_eq_true_eq]
    constructor
    · rintro rfl; exact .refl _
    · intro h
      cases h with
      | refl _ => rfl
  | succ k ih =>
    simp only [execReachIn, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      mem_execOneStep_iff, ih]
    constructor
    · rintro (rfl | ⟨w, hs, hr⟩)
      · exact .refl _
      · exact .step hs hr
    · intro h
      cases h with
      | refl _ => exact Or.inl rfl
      | step hs hr => exact Or.inr ⟨_, hs, hr⟩

def execReachLengthReducing {α : Type} [DecidableEq α] (R : List (STRule α))
    (u v : List α) : Bool :=
  execReachIn R u.length u v

theorem length_reducing_stReach_decidable {α : Type} [DecidableEq α]
    {R : List (STRule α)} (hred : IsLengthReducing R) (u v : List α) :
    execReachLengthReducing R u v = true ↔ STReach R u v := by
  rw [execReachLengthReducing, execReachIn_iff, length_reducing_stReach_iff_bounded hred]

end AnomalonV000.SemiThueCM28
