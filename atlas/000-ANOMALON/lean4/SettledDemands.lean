/-!
# Settled demands: what each paid discovery buys for every later one

AuthorityEffect: None.
Terms: `Init` only. The report under study is known only through its kernel `k`, an
element of a supplied order with meets and joins (for partitions: "x and y get the
same report"). A demand is known through its own kernel `a`, and it decodes on
realized reports exactly when `k ≤ a`. One paid call settles one demand. When the demand
is obstructed the call also returns a witness `w`: something the report merges and
the demand keeps apart.

A learner keeps two elements: `lo`, the join of all witnesses, and `hi`, the meet of
all demands confirmed so far. No demand distribution, time parameter or future demand
is supplied. Nothing here says how expensive a call is compared with an order test;
that comparison is made in the paper, not here.

What the count needs, and where it stops (section 6): every demand has one right answer
per case; the report does not change during the stream; every witness is honest and
"same report" is an equivalence relation. What falls with each paid call is a ceiling on
the calls still to come. The price of a given stream can rise (`knowing_more_can_cost_more`).
Section 8 allows a change of report between blocks and accounts for the lost budget.
With a third case, keeping one pair apart is not of the form `k ≤ a`, and
verdicts on such demands do not add up (`pair_verdicts_open`).
-/

set_option autoImplicit false

namespace SettledDemands

universe u v

/-- A preorder with meets, joins and a strictly increasing rank on strict steps.
The call bounds also require antisymmetry. -/
structure Ranked (L : Type u) where
  le : L → L → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  meet : L → L → L
  meet_left : ∀ a b, le (meet a b) a
  meet_right : ∀ a b, le (meet a b) b
  le_meet : ∀ {a b c}, le c a → le c b → le c (meet a b)
  join : L → L → L
  left_join : ∀ a b, le a (join a b)
  right_join : ∀ a b, le b (join a b)
  join_le : ∀ {a b c}, le a c → le b c → le (join a b) c
  rk : L → Nat
  rk_strict : ∀ {a b}, le a b → ¬ le b a → rk a < rk b

variable {L : Type u} (R : Ranked L)

theorem Ranked.rk_mono_or {a b : L} (h : R.le a b) : R.rk a < R.rk b ∨ R.le b a :=
  Classical.byContradiction fun n =>
    n (.inl (R.rk_strict h fun h' => n (.inr h')))

/-- What the learner keeps. -/
structure Interval (L : Type u) where
  lo : L
  hi : L

/-- One request: the demand's kernel, and the witness a call would return if the
demand is obstructed. The witness may be chosen by an adversary. -/
structure Request (L : Type u) where
  demand : L
  witness : L

/-- The witness is honest for the true kernel `k`. -/
def Request.Honest (k : L) (q : Request L) : Prop :=
  ¬ R.le k q.demand → R.le q.witness k ∧ ¬ R.le q.witness q.demand

/-- The interval contains the true kernel. -/
def Holds (k : L) (I : Interval L) : Prop := R.le I.lo k ∧ R.le k I.hi

/-- The demand is settled without a call. -/
def Settled (I : Interval L) (a : L) : Prop := R.le I.hi a ∨ ¬ R.le I.lo a

/-! ## 1. The interval loses nothing about later verdicts -/

/-- A verdict is forced exactly when it is settled: every kernel in the interval
gives the same answer if and only if `hi ≤ a` or `lo ≰ a`. -/
theorem forced_iff_settled (I : Interval L) (hI : R.le I.lo I.hi) (a : L) :
    ((∀ k, Holds R k I → R.le k a) ∨ (∀ k, Holds R k I → ¬ R.le k a)) ↔ Settled R I a := by
  constructor
  · rintro (h | h)
    · exact .inl (h I.hi ⟨hI, R.refl _⟩)
    · exact .inr (h I.lo ⟨R.refl _, hI⟩)
  · rintro (h | h)
    · exact .inl fun k hk => R.trans hk.2 h
    · exact .inr fun k hk hka => h (R.trans hk.1 hka)

/-- Every demand is settled exactly when the two ends meet. -/
theorem all_settled_iff (I : Interval L) : (∀ a, Settled R I a) ↔ R.le I.hi I.lo := by
  constructor
  · intro h
    rcases h I.lo with h | h
    · exact h
    · exact absurd (R.refl _) h
  · intro h a
    rcases Classical.em (R.le I.lo a) with h' | h'
    · exact .inl (R.trans h h')
    · exact .inr h'

/-- The interval is exactly the set of kernels consistent with the two kinds of
record: witnesses `w ≤ k` and confirmed demands `k ≤ a`. So two histories with the same
join of witnesses and the same meet of confirmed demands support the same verdicts. -/
theorem consistent_iff_holds (ws as : List L) (lo₀ hi₀ k : L) :
    (R.le lo₀ k ∧ (∀ w ∈ ws, R.le w k) ∧ R.le k hi₀ ∧ ∀ a ∈ as, R.le k a) ↔
      Holds R k ⟨ws.foldr R.join lo₀, as.foldr R.meet hi₀⟩ := by
  have h1 : (R.le lo₀ k ∧ ∀ w ∈ ws, R.le w k) ↔ R.le (ws.foldr R.join lo₀) k := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      constructor
      · intro h
        exact R.join_le (h.2 w (by simp)) (ih.mp ⟨h.1, fun x hx => h.2 x (by simp [hx])⟩)
      · intro h
        have h' := ih.mpr (R.trans (R.right_join _ _) h)
        refine ⟨h'.1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact R.trans (R.left_join _ _) h
        · exact h'.2 x hx
  have h2 : (R.le k hi₀ ∧ ∀ a ∈ as, R.le k a) ↔ R.le k (as.foldr R.meet hi₀) := by
    induction as with
    | nil => simp
    | cons w ws ih =>
      constructor
      · intro h
        exact R.le_meet (h.2 w (by simp)) (ih.mp ⟨h.1, fun x hx => h.2 x (by simp [hx])⟩)
      · intro h
        have h' := ih.mpr (R.trans h (R.meet_right _ _))
        refine ⟨h'.1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact R.trans h (R.meet_left _ _)
        · exact h'.2 x hx
  constructor
  · intro h; exact ⟨h1.mp ⟨h.1, h.2.1⟩, h2.mp ⟨h.2.2.1, h.2.2.2⟩⟩
  · intro h
    have a := h1.mpr h.1
    have b := h2.mpr h.2
    exact ⟨a.1, a.2, b.1, b.2⟩

/-! ## 2. The total number of paid calls, over any stream -/

/-- What one request produces: the verdict (`True`: it factors), the calls that found
an obstruction, the calls that confirmed the demand, and what is kept. -/
structure Out (L : Type u) where
  verdict : Prop
  found : Nat
  confirmed : Nat
  kept : Interval L

open Classical in
/-- Answer one request. A settled demand costs no call. -/
noncomputable def step (k : L) (I : Interval L) (q : Request L) : Out L :=
  if R.le I.hi q.demand then ⟨True, 0, 0, I⟩
  else if ¬ R.le I.lo q.demand then ⟨False, 0, 0, I⟩
  else if R.le k q.demand then ⟨True, 0, 1, ⟨I.lo, R.meet I.hi q.demand⟩⟩
  else ⟨False, 1, 0, ⟨R.join I.lo q.witness, I.hi⟩⟩

theorem step_verdict (k : L) (I : Interval L) (q : Request L) (hI : Holds R k I) :
    (step R k I q).verdict ↔ R.le k q.demand := by
  unfold step
  split
  · rename_i h; simpa using R.trans hI.2 h
  split
  · rename_i h; simpa using fun h' => h (R.trans hI.1 h')
  split
  · rename_i h; simpa using h
  · rename_i h; simpa using h

/-- No call is made exactly when the demand is settled. -/
theorem step_free_iff (k : L) (I : Interval L) (q : Request L) :
    (step R k I q).found + (step R k I q).confirmed = 0 ↔ Settled R I q.demand := by
  unfold step Settled
  split
  · rename_i h; simp [h]
  split
  · rename_i h; simp [h]
  rename_i h1 h2
  have h2' : R.le I.lo q.demand := Classical.byContradiction h2
  split <;> simp [h1, h2']

theorem step_holds (k : L) (I : Interval L) (q : Request L)
    (hq : q.Honest R k) (hI : Holds R k I) : Holds R k (step R k I q).kept := by
  unfold step
  split
  · exact hI
  split
  · exact hI
  split
  · rename_i h; exact ⟨hI.1, R.le_meet hI.2 h⟩
  · rename_i h; exact ⟨R.join_le hI.1 (hq h).1, hI.2⟩

/-- An obstruction found raises `lo`; a demand confirmed lowers `hi`. -/
theorem step_potential (k : L) (I : Interval L) (q : Request L) (hq : q.Honest R k) :
    (step R k I q).found + R.rk I.lo ≤ R.rk (step R k I q).kept.lo ∧
    (step R k I q).confirmed + R.rk (step R k I q).kept.hi ≤ R.rk I.hi := by
  unfold step
  split
  · simp
  split
  · simp
  rename_i h1 h2
  split
  · have : R.rk (R.meet I.hi q.demand) < R.rk I.hi :=
      R.rk_strict (R.meet_left _ _) fun h => h1 (R.trans h (R.meet_right _ _))
    exact ⟨by simp, by simp only; omega⟩
  · rename_i h3
    have h2' : R.le I.lo q.demand := Classical.byContradiction h2
    have : R.rk I.lo < R.rk (R.join I.lo q.witness) :=
      R.rk_strict (R.left_join _ _) fun h =>
        (hq h3).2 (R.trans (R.trans (R.right_join _ _) h) h2')
    exact ⟨by simp only; omega, by simp⟩

/-- Run a whole stream. -/
noncomputable def run (k : L) : Interval L → List (Request L) → List Prop × Nat × Nat × Interval L
  | I, [] => ([], 0, 0, I)
  | I, q :: qs =>
    let s := step R k I q
    let r := run k s.kept qs
    (s.verdict :: r.1, s.found + r.2.1, s.confirmed + r.2.2.1, r.2.2.2)

theorem run_verdicts (k : L) (qs : List (Request L)) :
    ∀ I : Interval L, Holds R k I → (∀ q ∈ qs, q.Honest R k) →
      (run R k I qs).1 = qs.map fun q => R.le k q.demand := by
  induction qs with
  | nil => intro I _ _; rfl
  | cons q qs ih =>
    intro I hI hq
    simp only [run, List.map_cons]
    rw [propext (step_verdict R k I q hI),
      ih _ (step_holds R k I q (hq q (by simp)) hI) fun x hx => hq x (by simp [hx])]

theorem run_potential (k : L) (qs : List (Request L)) :
    ∀ I : Interval L, Holds R k I → (∀ q ∈ qs, q.Honest R k) →
      Holds R k (run R k I qs).2.2.2 ∧
      (run R k I qs).2.1 + R.rk I.lo ≤ R.rk (run R k I qs).2.2.2.lo ∧
      (run R k I qs).2.2.1 + R.rk (run R k I qs).2.2.2.hi ≤ R.rk I.hi := by
  induction qs with
  | nil => intro I hI _; exact ⟨hI, by simp [run], by simp [run]⟩
  | cons q qs ih =>
    intro I hI hq
    have hs := step_holds R k I q (hq q (by simp)) hI
    have hp := step_potential R k I q (hq q (by simp))
    have hr := ih _ hs fun x hx => hq x (by simp [hx])
    refine ⟨hr.1, ?_⟩
    have := hr.2
    simp only [run]
    omega

theorem Ranked.rk_le {a b : L} (hab : R.le a b)
    (anti : ∀ {a b}, R.le a b → R.le b a → a = b) : R.rk a ≤ R.rk b := by
  rcases R.rk_mono_or hab with h | h
  · exact Nat.le_of_lt h
  · rw [anti hab h]; exact Nat.le_refl _

/-- **Upper bound.** For every stream, of any length, in any order, with witnesses
chosen by an adversary, the calls that find an obstruction number at most
`rk k - rk lo` and the calls that confirm a demand at most `rk hi - rk k`. -/
theorem calls_le (anti : ∀ {a b}, R.le a b → R.le b a → a = b)
    (k : L) (I : Interval L) (qs : List (Request L))
    (hI : Holds R k I) (hq : ∀ q ∈ qs, q.Honest R k) :
    (run R k I qs).2.1 + R.rk I.lo ≤ R.rk k ∧ (run R k I qs).2.2.1 + R.rk k ≤ R.rk I.hi := by
  have h := run_potential R k qs I hI hq
  have h1 := R.rk_le h.1.1 anti
  have h2 := R.rk_le h.1.2 anti
  omega

/-! ## 3. No better for a learner that only answers what it is asked -/

/-- **Lower bound for a passive learner.** Let `c 0, c 1, …, c h` be strictly
descending. Ask for `c 1`, then `c 2`, and so on, when the truth is `c h`: every answer
is "it factors". Before the answer to `c (i+1)`, the kernel `c i` agrees with every
answer so far and gives the other answer now. No learner is modelled here; the
statement is the fact behind the bound: a learner that is always right and calls only on
the demand in front of it must call at each of the `h` steps, whatever it stores. A learner that may choose its own question escapes this; see `ask_lo`. -/
theorem every_step_open (c : Nat → L) (h : Nat)
    (down : ∀ i, i < h → R.le (c (i + 1)) (c i))
    (strict : ∀ i, i < h → ¬ R.le (c i) (c (i + 1))) (i : Nat) (hi : i < h) :
    (∀ j, j < i → (R.le (c h) (c (j + 1)) ∧ R.le (c i) (c (j + 1)))) ∧
      R.le (c h) (c (i + 1)) ∧ ¬ R.le (c i) (c (i + 1)) := by
  have desc : ∀ n m, m + n ≤ h → R.le (c (m + n)) (c m) := by
    intro n
    induction n with
    | zero => intro m _; exact R.refl _
    | succ n ih =>
      intro m hm
      exact R.trans (down (m + n) (by omega)) (ih m (by omega))
  have desc' : ∀ m n, m ≤ n → n ≤ h → R.le (c n) (c m) := by
    intro m n hmn hn
    have := desc (n - m) m (by omega)
    rwa [show m + (n - m) = n by omega] at this
  exact ⟨fun j hj => ⟨desc' _ _ (by omega) (Nat.le_refl _), desc' _ _ (by omega) (by omega)⟩,
    desc' _ _ (by omega) (Nat.le_refl _), strict i hi⟩

/-- **Choosing the question.** Ask for the finest demand not yet known to be
obstructed, which is `lo` itself. Either it is obstructed, and `lo` becomes its join
with the witness (which is a strict rise when the witness is honest, `step_potential`),
or it is confirmed, and every demand is then settled. So with this one rule at most one
call ever confirms, against up to `rk hi - rk k` for a passive learner holding the same two
elements. This is the closure learner of the exact-learning literature. It needs `lo`
itself to be a question the checker accepts. -/
theorem ask_lo (k : L) (I : Interval L) (w : L) :
    let s := step R k I ⟨I.lo, w⟩
    (s.found = 1 ∧ s.kept = ⟨R.join I.lo w, I.hi⟩) ∨ (∀ a, Settled R s.kept a) := by
  intro s
  show _ ∨ _
  simp only [s, step, R.refl, not_true]
  split
  · rename_i h; exact .inr ((all_settled_iff R _).mpr h)
  simp only [ite_false]
  split
  · exact .inr ((all_settled_iff R _).mpr (R.meet_right _ _))
  · exact .inl ⟨rfl, rfl⟩

/-! ## 4. Comparing two states without naming a demand -/

/-- One state is at least as good as another for every weighting of demands exactly
when it settles everything the other settles, for additive weights on a finite list of
demands. So without a supplied weighting the comparison is this preorder. It says
nothing about later steps: one call can reverse it. -/
theorem every_weighting_iff {D : Type v} (S T : D → Bool) :
    (∀ (w : D → Nat) (l : List D),
        ((l.filter T).map w).sum ≤ ((l.filter S).map w).sum) ↔
      ∀ d, T d = true → S d = true := by
  constructor
  · intro h d hd
    cases hs : S d with
    | true => rfl
    | false => simpa [hd, hs] using h (fun _ => 1) [d]
  · intro h w l
    induction l with
    | nil => simp
    | cons d l ih =>
      cases ht : T d with
      | true => simp [ht, h d ht]; exact ih
      | false =>
        cases hs : S d with
        | true => simp [ht, hs]; omega
        | false => simpa [ht, hs] using ih

/-- Settling is never lost: a narrower interval settles at least as much. This is a
statement about verdicts, not about the cost of finding them. -/
theorem settled_mono {I J : Interval L} (hlo : R.le I.lo J.lo) (hhi : R.le J.hi I.hi)
    {a : L} (h : Settled R I a) : Settled R J a := by
  rcases h with h | h
  · exact .inl (R.trans hhi h)
  · exact .inr fun h' => h (R.trans hlo h')

/-! ## 5. Partitions of a finite set -/

/-- Equality patterns on `n` cases: `r i j` says the report merges `i` and `j`. -/
abbrev Pattern (n : Nat) := Setoid (Fin n)

def patLe {n : Nat} (S T : Pattern n) : Prop := ∀ i j, S.r i j → T.r i j

@[instance_reducible] def patMeet {n : Nat} (S T : Pattern n) : Pattern n where
  r i j := S.r i j ∧ T.r i j
  iseqv := ⟨fun i => ⟨S.iseqv.refl i, T.iseqv.refl i⟩,
    fun h => ⟨S.iseqv.symm h.1, T.iseqv.symm h.2⟩,
    fun h g => ⟨S.iseqv.trans h.1 g.1, T.iseqv.trans h.2 g.2⟩⟩

/-- The join: whatever every pattern above both merges. -/
@[instance_reducible] def patJoin {n : Nat} (S T : Pattern n) : Pattern n where
  r i j := ∀ U : Pattern n, patLe S U → patLe T U → U.r i j
  iseqv := ⟨fun i U _ _ => U.iseqv.refl i, fun h U a b => U.iseqv.symm (h U a b),
    fun h g U a b => U.iseqv.trans (h U a b) (g U a b)⟩

/-- `i` is redundant when an earlier case already carries its report. -/
def Redundant {n : Nat} (S : Pattern n) (i : Fin n) : Prop := ∃ j, j < i ∧ S.r i j

open Classical in
/-- The number of cases that are not the least of their class: the number of cases
minus the number of classes (see `patRk_add_classes`). -/
noncomputable def patRk {n : Nat} (S : Pattern n) : Nat :=
  (List.finRange n).countP fun i => decide (Redundant S i)

theorem countP_lt {α : Type u} (p q : α → Bool) (l : List α)
    (hpq : ∀ x, p x = true → q x = true) (x : α) (hx : x ∈ l)
    (hp : p x = false) (hq : q x = true) : l.countP p < l.countP q := by
  induction l with
  | nil => cases hx
  | cons y l ih =>
    have hle : l.countP p ≤ l.countP q := List.countP_mono_left fun z _ => hpq z
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hp, hq]; omega
    · have := ih hx
      cases h : p y with
      | true => simp [hpq y h]; omega
      | false => simp; omega

/-- Every class has a least member. -/
theorem least_member {n : Nat} (S : Pattern n) (i : Fin n) :
    ∃ m, S.r i m ∧ ¬ Redundant S m := by
  have key : ∀ b : Nat, ∀ i : Fin n, i.val < b → ∃ m, S.r i m ∧ ¬ Redundant S m := by
    intro b
    induction b with
    | zero => intro i h; omega
    | succ b ih =>
      intro i h
      rcases Classical.em (Redundant S i) with ⟨j, hj, hij⟩ | hr
      · obtain ⟨m, hm, hmr⟩ := ih j (by have : j.val < i.val := hj; omega)
        exact ⟨m, S.iseqv.trans hij hm, hmr⟩
      · exact ⟨i, S.iseqv.refl i, hr⟩
  exact key (i.val + 1) i (by omega)

open Classical in
theorem patRk_strict {n : Nat} {S T : Pattern n} (h : patLe S T) (hn : ¬ patLe T S) :
    patRk S < patRk T := by
  have ⟨i, j, hT, hS⟩ : ∃ i j, T.r i j ∧ ¬ S.r i j :=
    Classical.byContradiction fun hno => hn fun i j ht =>
      Classical.byContradiction fun hs => hno ⟨i, j, ht, hs⟩
  obtain ⟨a, hia, ha⟩ := least_member S i
  obtain ⟨b, hjb, hb⟩ := least_member S j
  have hab : a ≠ b := fun e => hS (S.iseqv.trans hia (e ▸ S.iseqv.symm hjb))
  have tab : T.r a b := T.iseqv.trans (T.iseqv.symm (h _ _ hia)) (T.iseqv.trans hT (h _ _ hjb))
  have mono : ∀ x, Redundant S x → Redundant T x := fun x ⟨y, hy, hxy⟩ => ⟨y, hy, h _ _ hxy⟩
  have ⟨x, hxS, hxT⟩ : ∃ x, ¬ Redundant S x ∧ Redundant T x := by
    rcases Nat.lt_or_gt_of_ne (fun e => hab (Fin.ext e)) with hlt | hgt
    · exact ⟨b, hb, a, hlt, T.iseqv.symm tab⟩
    · exact ⟨a, ha, b, hgt, tab⟩
  exact countP_lt _ _ _ (fun y hy => decide_eq_true (mono y (of_decide_eq_true hy))) x
    (List.mem_finRange x) (decide_eq_false hxS) (decide_eq_true hxT)

noncomputable def patterns (n : Nat) : Ranked (Pattern n) where
  le := patLe
  refl _ _ _ h := h
  trans h g i j x := g i j (h i j x)
  meet := patMeet
  meet_left _ _ _ _ h := h.1
  meet_right _ _ _ _ h := h.2
  le_meet h g i j x := ⟨h i j x, g i j x⟩
  join := patJoin
  left_join _ _ _ _ h _ a _ := a _ _ h
  right_join _ _ _ _ h _ _ b := b _ _ h
  join_le h g _ _ x := x _ h g
  rk := patRk
  rk_strict := patRk_strict

theorem patLe_antisymm {n : Nat} {S T : Pattern n} (h : patLe S T) (g : patLe T S) : S = T := by
  obtain ⟨r, hr⟩ := S
  obtain ⟨t, ht⟩ := T
  have : r = t := funext fun i => funext fun j => propext ⟨h i j, g i j⟩
  subst this
  rfl

/-- The kernel of a report or a demand. -/
@[instance_reducible] def ker {n : Nat} {V : Type u} (f : Fin n → V) : Pattern n where
  r i j := f i = f j
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- `ker s ≤ ker q` is exactly the statement that `q` is answered on the reports that
occur. No decoder on unrealized reports is claimed. -/
theorem ker_le_iff {n : Nat} {V W : Type u} (s : Fin n → V) (q : Fin n → W) :
    patLe (ker s) (ker q) ↔ ∃ d : {v // ∃ i, s i = v} → W, ∀ i, d ⟨s i, i, rfl⟩ = q i := by
  constructor
  · intro h
    exact ⟨fun v => q v.2.choose, fun i => h _ _ (Exists.choose_spec (⟨i, rfl⟩ : ∃ j, s j = s i))⟩
  · rintro ⟨d, hd⟩ i j hij
    have hij : s i = s j := hij
    show q i = q j
    rw [← hd i, ← hd j]
    exact congrArg d (Subtype.ext hij)

/-- Nothing merged, and everything merged: what a learner knows before any call. -/
def start (n : Nat) : Interval (Pattern n) := ⟨ker id, ker fun _ => ()⟩

theorem start_holds {n : Nat} (k : Pattern n) : Holds (patterns n) k (start n) :=
  ⟨fun i j (h : i = j) => h ▸ k.iseqv.refl i, fun _ _ _ => rfl⟩

open Classical in
theorem rk_discrete (n : Nat) : patRk (ker (id : Fin n → Fin n)) = 0 := by
  unfold patRk
  rw [List.countP_eq_zero]
  intro i _ h
  obtain ⟨j, hj, hij⟩ := of_decide_eq_true h
  have : i = j := hij
  exact absurd hj (by rw [this]; exact Nat.lt_irrefl _)

theorem rk_total (n : Nat) : patRk (ker fun _ : Fin (n + 1) => ()) ≤ n := by
  unfold patRk
  rw [List.finRange_succ, List.countP_cons]
  have h0 : ¬ Redundant (ker fun _ : Fin (n + 1) => ()) 0 := fun ⟨j, hj, _⟩ => by
    exact absurd hj (Nat.not_lt_zero _)
  simp only [h0, decide_false]
  exact Nat.le_trans (Nat.add_le_add_right List.countP_le_length _) (by simp)

/-- **The count for partitions.** With `n + 1` cases and an unknown report, any stream of
demands of any answer types costs at most `n` calls in total: at most `patRk k` that find
an obstruction and at most `n - patRk k` that confirm. -/
theorem partition_calls_le {n : Nat} (k : Pattern (n + 1)) (qs : List (Request (Pattern (n + 1))))
    (hq : ∀ q ∈ qs, q.Honest (patterns (n + 1)) k) :
    (run (patterns (n + 1)) k (start (n + 1)) qs).2.1 ≤ patRk k ∧
    (run (patterns (n + 1)) k (start (n + 1)) qs).2.1 +
      (run (patterns (n + 1)) k (start (n + 1)) qs).2.2.1 ≤ n ∧
    (run (patterns (n + 1)) k (start (n + 1)) qs).2.2.1 + patRk k ≤ n := by
  have h := calls_le (patterns (n + 1)) patLe_antisymm k (start (n + 1)) qs (start_holds k) hq
  have e1 : (patterns (n + 1)).rk (start (n + 1)).lo = 0 := rk_discrete (n + 1)
  have e2 : (patterns (n + 1)).rk (start (n + 1)).hi ≤ n := rk_total n
  have e3 : (patterns (n + 1)).rk k = patRk k := rfl
  omega

/-- The demands `min x (i+1)` split off one case at a time, and each is open when it is
asked: a learner that only answers what it is asked must call `n` times on this stream. -/
theorem partition_passive_tight (n i : Nat) (hi : i < n) :
    let c : Nat → Pattern (n + 1) := fun i => ker fun x : Fin (n + 1) => min x.val i
    (∀ j, j < i → (patLe (c n) (c (j + 1)) ∧ patLe (c i) (c (j + 1)))) ∧
      patLe (c n) (c (i + 1)) ∧ ¬ patLe (c i) (c (i + 1)) := by
  intro c
  refine every_step_open (patterns (n + 1)) c n ?_ ?_ i hi
  · intro i _ x y (h : min x.val (i + 1) = min y.val (i + 1))
    show min x.val i = min y.val i
    omega
  · intro i hi h
    have : min i (i + 1) = min (i + 1) (i + 1) :=
      h ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (show min i i = min (i + 1) i by omega)
    omega

/-- Two-valued demands that answer `false` at case `0` and are not constant. The proof of
`verdict_only_lower_bound` constructs `2 ^ n - 1` distinct such kernels. -/
def Proper {n : Nat} (q : Fin (n + 1) → Bool) : Prop := q 0 = false ∧ ∃ i, q i = true

/-- Any demand answered by a two-valued one is constant or asks the same thing. -/
theorem two_valued_top {n : Nat} {W : Type u} (q : Fin n → Bool) (p : Fin n → W)
    (h : patLe (ker q) (ker p)) : (∀ i j, p i = p j) ∨ patLe (ker p) (ker q) := by
  rcases Classical.em (∃ i j, q i ≠ q j ∧ p i = p j) with ⟨i, j, hq, hp⟩ | hno
  · refine .inl fun x y => ?_
    have both : ∀ x, p x = p i := by
      intro x
      rcases Classical.em (q x = q i) with e | e
      · exact h x i e
      · have : q x = q j := by
          revert e hq; cases q x <;> cases q i <;> cases q j <;> simp
        exact (h x j this).trans hp.symm
    exact (both x).trans (both y).symm
  · exact .inr fun i j hp => Classical.byContradiction fun hq => hno ⟨i, j, hq, hp⟩

/-- **What verdict-only feedback costs.** Let the report be constant, and let a learner
receive verdicts alone. For each proper `q`, the report `q` itself agrees
with the verdict "obstructed" on every non-constant demand, of any answer type, that asks
something else, and would answer `q`. So only a call on a demand with the kernel of `q`
settles `q`. By `proper_distinct` the proper demands have different kernels, so settling
all of them takes one call for each, for any learner, including one that chooses its own
questions and draws every logical consequence. See `verdict_only_lower_bound` for the transcript bound.
With witnesses `n` calls are enough (`partition_calls_le`). -/
theorem verdict_only_open {n : Nat} (q : Fin (n + 1) → Bool) (hq : Proper q) :
    ¬ patLe (ker fun _ : Fin (n + 1) => ()) (ker q) ∧ patLe (ker q) (ker q) ∧
      ∀ {W : Type u} (p : Fin (n + 1) → W), ¬ (∀ i j, p i = p j) →
        ¬ (patLe (ker p) (ker q) ∧ patLe (ker q) (ker p)) →
        ¬ patLe (ker fun _ : Fin (n + 1) => ()) (ker p) ∧ ¬ patLe (ker q) (ker p) := by
  refine ⟨?_, fun _ _ h => h, fun p hp hne => ⟨fun h => hp fun i j => h i j rfl, fun h => ?_⟩⟩
  · intro hle
    obtain ⟨i, hi⟩ := hq.2
    have : q i = q 0 := hle i 0 rfl
    rw [hi, hq.1] at this; cases this
  · rcases two_valued_top q p h with h' | h'
    · exact hp h'
    · exact hne ⟨h', h⟩

/-- Different proper demands ask different things, so the calls above are distinct. -/
theorem proper_distinct {n : Nat} {q q' : Fin (n + 1) → Bool}
    (h : Proper q) (h' : Proper q') (hle : patLe (ker q) (ker q')) : q = q' := by
  obtain ⟨i, hi⟩ := h'.2
  have hqi : q i = true := by
    cases hc : q i with
    | true => rfl
    | false =>
      have : q' i = q' 0 := hle i 0 (hc.trans h.1.symm)
      rw [hi, h'.1] at this; cases this
  funext j
  cases hc : q j with
  | true => exact (hi.symm.trans (hle i j (hqi.trans hc.symm)))
  | false => exact (h'.1.symm.trans (hle 0 j (h.1.trans hc.symm)))

/-! ## 6. Where the count stops

The debate round on this file found three limits. Each is stated here so that the count
in section 2 is not read as more than it is. -/

/-- The pattern on `n` cases that merges `i` and `j` and nothing else. -/
@[instance_reducible] def glue {n : Nat} (i j : Fin n) : Pattern n :=
  ker fun x => if x = j then i else x

/-- A demand that only asks for `x` and `y` to be kept apart, and leaves every other case
free. With a third case this is not of the form `k ≤ a` (`apart_not_principal`). -/
def Apart {n : Nat} (k : Pattern n) (x y : Fin n) : Prop := ¬ k.r x y

theorem glue_rel {n : Nat} (i j : Fin n) : (glue i j).r i j := by
  show (if i = j then i else i) = (if j = j then i else j)
  simp

theorem glue_apart_iff {n : Nat} {i j x y : Fin n} (hij : i ≠ j) (hxy : x ≠ y) :
    Apart (glue i j) x y ↔ ¬ ((x = i ∧ y = j) ∨ (x = j ∧ y = i)) := by
  show ¬ ((if x = j then i else x) = (if y = j then i else y)) ↔ _
  by_cases hx : x = j <;> by_cases hy : y = j
  · exact absurd (hx.trans hy.symm) hxy
  · subst hx; rw [ite_eq_left_of_eq_true _ _ (eq_self _), ite_eq_right_of_eq_false _ _ (eq_false hy)]
    constructor
    · intro h h'; rcases h' with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hij h1.symm
      · exact h h2.symm
    · intro h e; exact h (.inr ⟨rfl, e.symm⟩)
  · subst hy; rw [ite_eq_right_of_eq_false _ _ (eq_false hx), ite_eq_left_of_eq_true _ _ (eq_self _)]
    constructor
    · intro h h'; rcases h' with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact h h1
      · exact hx h2
    · intro h e; exact h (.inl ⟨e, rfl⟩)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hx), ite_eq_right_of_eq_false _ _ (eq_false hy)]
    constructor
    · intro _ h'; rcases h' with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hy h2
      · exact hx h1
    · intro _; exact hxy

/-- **Independent pair verdicts on the discrete report.** Let the report keep all cases apart, and let the
learner hold only verdicts of the form "`x` and `y` are kept apart". For each pair `i ≠ j`
the report `glue i j` agrees with every verdict about another pair and gives the other
answer about this one. Counting unordered pairs by hand gives n(n − 1)/2 necessary
pair queries for certainty. A positive verdict on the discrete total demand
would instead certify all pairs at once. -/
theorem pair_verdicts_open {n : Nat} {i j : Fin n} (hij : i ≠ j) :
    Apart (ker (id : Fin n → Fin n)) i j ∧ ¬ Apart (glue i j) i j ∧
      ∀ x y, x ≠ y → ¬ ((x = i ∧ y = j) ∨ (x = j ∧ y = i)) →
        Apart (ker (id : Fin n → Fin n)) x y ∧ Apart (glue i j) x y := by
  exact ⟨hij, fun h => h (glue_rel i j), fun x y hxy h => ⟨hxy, (glue_apart_iff hij hxy).mpr h⟩⟩

theorem run_nil (k : L) (I : Interval L) : run R k I [] = ([], 0, 0, I) := rfl

theorem step_settled {k : L} {I : Interval L} {q : Request L} (h : ¬ R.le I.lo q.demand)
    (h' : ¬ R.le I.hi q.demand) : step R k I q = ⟨False, 0, 0, I⟩ := by
  unfold step; rw [ite_eq_right h', ite_eq_left h]

theorem step_found {k : L} {I : Interval L} {q : Request L} (h : R.le I.lo q.demand)
    (h' : ¬ R.le I.hi q.demand) (hk : ¬ R.le k q.demand) :
    step R k I q = ⟨False, 1, 0, ⟨R.join I.lo q.witness, I.hi⟩⟩ := by
  unfold step; rw [ite_eq_right h', ite_eq_right (fun n => n h), ite_eq_right hk]

/-- The three membership tests in `knowing_more_can_cost_more` use the sets
{1, 3}, {3} and {2}, each with one honest witness. -/
def stream : List (Request (Pattern 4)) :=
  [⟨ker fun x => decide (x = 1 ∨ x = 3), glue 2 3⟩,
   ⟨ker fun x => decide (x = 3), glue 0 3⟩,
   ⟨ker fun x => decide (x = 2), glue 0 2⟩]

/-- **Knowing more can cost more.** Four cases, a constant report, one fixed witness for
each demand. A learner that knows nothing pays one call on this stream. A learner that
already knows cases 0 and 1 are merged pays two, because the first answer is free to it
and brings no witness. The ceiling of `calls_le` falls with every paid call; the cost of
a given stream need not. -/
theorem knowing_more_can_cost_more :
    let k : Pattern 4 := ker fun _ => ()
    (∀ q ∈ stream, q.Honest (patterns 4) k) ∧
    (run (patterns 4) k ⟨ker id, k⟩ stream).2.1 = 1 ∧
    (run (patterns 4) k ⟨glue 0 1, k⟩ stream).2.1 = 2 := by
  intro k
  have top : ∀ (f : Fin 4 → Bool) (i j : Fin 4), f i ≠ f j → ¬ (patterns 4).le k (ker f) :=
    fun f i j h h' => h (h' i j rfl)
  have t1 := top (fun x => decide (x = 1 ∨ x = 3)) 0 1 (by decide)
  have t2 := top (fun x => decide (x = 3)) 0 3 (by decide)
  have t3 := top (fun x => decide (x = 2)) 0 2 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · intro q hq _
    simp only [stream, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨fun _ _ _ => by show () = (); rfl, fun h => absurd (h 2 3 (glue_rel _ _)) (by show _ ≠ _; decide)⟩
    · exact ⟨fun _ _ _ => by show () = (); rfl, fun h => absurd (h 0 3 (glue_rel _ _)) (by show _ ≠ _; decide)⟩
    · exact ⟨fun _ _ _ => by show () = (); rfl, fun h => absurd (h 0 2 (glue_rel _ _)) (by show _ ≠ _; decide)⟩
  · have j23 : ∀ (f : Fin 4 → Bool), f 2 ≠ f 3 →
        ¬ (patterns 4).le ((patterns 4).join (ker id) (glue 2 3)) (ker f) :=
      fun f h h' => h (h' 2 3 ((patterns 4).right_join (ker id) (glue 2 3) 2 3 (glue_rel _ _)))
    have s1 := step_found (patterns 4) (k := k) (I := ⟨ker id, k⟩) (q := stream[0])
      (fun i j (h : i = j) => by subst h; rfl) t1 t1
    simp only [stream, List.getElem_cons_zero] at s1
    simp only [stream, run, s1]
    rw [step_settled (patterns 4) (j23 _ (by decide)) t2]
    simp only
    rw [step_settled (patterns 4) (j23 _ (by decide)) t3]
    rfl
  · have a01 : ∀ (f : Fin 4 → Bool), f 0 ≠ f 1 → ¬ (patterns 4).le (glue 0 1) (ker f) :=
      fun f h h' => h (h' 0 1 (glue_rel _ _))
    have b2 : (patterns 4).le (glue 0 1) (ker fun x => decide (x = 3)) := by
      show ∀ i j : Fin 4, (if i = 1 then 0 else i) = (if j = 1 then 0 else j) →
        decide (i = 3) = decide (j = 3)
      decide
    have b3 : (patterns 4).le ((patterns 4).join (glue 0 1) (glue 0 3))
        (ker fun x => decide (x = 2)) := by
      refine (patterns 4).join_le ?_ ?_
      · show ∀ i j : Fin 4, (if i = 1 then 0 else i) = (if j = 1 then 0 else j) →
          decide (i = 2) = decide (j = 2)
        decide
      · show ∀ i j : Fin 4, (if i = 3 then 0 else i) = (if j = 3 then 0 else j) →
          decide (i = 2) = decide (j = 2)
        decide
    simp only [stream, run]
    rw [step_settled (patterns 4) (a01 _ (by decide)) t1]
    simp only
    rw [step_found (patterns 4) b2 t2 t2]
    simp only
    rw [step_found (patterns 4) b3 t3 t3]
    rfl

/-- Two reports that each fail a demand and together meet it: two bits and their parity.
So the value of a report cannot be read off it alone. -/
theorem jointly_enough :
    let a : Fin 4 → Bool := fun x => decide (2 ≤ x.val)
    let b : Fin 4 → Bool := fun x => decide (x.val % 2 = 1)
    let q : Fin 4 → Bool := fun x => a x != b x
    (¬ ∀ x y, a x = a y → q x = q y) ∧ (¬ ∀ x y, b x = b y → q x = q y) ∧
      ∀ x y, (a x, b x) = (a y, b y) → q x = q y := by decide

/-! ## 7. Counts for actual transcripts -/

open Classical in
/-- Keep the least case in each class. -/
noncomputable def representatives {n : Nat} (S : Pattern n) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (¬ Redundant S i)

open Classical in
theorem representatives_spec {n : Nat} (S : Pattern n) :
    (representatives S).Nodup ∧
    ∀ i, ∃ m ∈ representatives S, S.r i m ∧ ∀ j ∈ representatives S, S.r i j → j = m := by
  refine ⟨List.filter_sublist.nodup (List.nodup_finRange n), fun i => ?_⟩
  obtain ⟨m, hm, hmin⟩ := least_member S i
  refine ⟨m, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hmin⟩, hm, ?_⟩
  intro j hj hij
  have hmin' : ¬ Redundant S j := of_decide_eq_true (List.mem_filter.mp hj).2
  have h := S.iseqv.trans (S.iseqv.symm hm) hij
  apply Fin.ext
  apply Classical.byContradiction
  intro hne
  rcases Nat.lt_or_gt_of_ne hne with lt | gt
  · exact hmin ⟨j, lt, h⟩
  · exact hmin' ⟨m, gt, S.iseqv.symm h⟩

open Classical in
theorem patRk_add_classes {n : Nat} (S : Pattern n) :
    patRk S + (representatives S).length = n := by
  have h := List.length_eq_countP_add_countP (l := List.finRange n)
    (fun i => decide (Redundant S i))
  simpa [patRk, representatives, List.countP_eq_length_filter] using h.symm

/-- A transcript lists the kernels queried, including repeats. The candidate k
gives exactly the same verdicts on that list as the constant report. -/
def SameVerdicts {n : Nat} (asked : List (Pattern n)) (k : Pattern n) : Prop :=
  ∀ a ∈ asked, patLe k a ↔ patLe (ker fun _ : Fin n => ()) a

theorem must_ask {n : Nat} (asked : List (Pattern (n + 1)))
    (q : Fin (n + 1) → Bool)
    (forced : ∀ k, SameVerdicts asked k → ¬ patLe k (ker q)) :
    ker q ∈ asked := by
  apply Classical.byContradiction
  intro absent
  apply forced (ker q) _ (fun _ _ h => h)
  intro a ha
  refine ⟨fun h => ?_, fun h i j _ => h i j rfl⟩
  rcases two_valued_top q (Quotient.mk a) (fun i j e => Quotient.sound (h i j e)) with top | back
  · exact fun i j _ => Quotient.exact (top i j)
  · have eq : ker q = a := patLe_antisymm h (fun i j e => back i j (Quotient.sound e))
    exact False.elim (absent (eq.symm ▸ ha))

/-- Nonzero n-bit words, with the colour at case zero fixed to false. -/
private def cut {n : Nat} (x : Fin (2 ^ n - 1)) : Fin (n + 1) → Bool :=
  Fin.cases false fun i => (x.val + 1).testBit i.val

private theorem high_zero {n : Nat} (x : Fin (2 ^ n - 1)) {i : Nat} (hi : n ≤ i) :
    (x.val + 1).testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : x.val + 1 < 2 ^ n)
    (Nat.pow_le_pow_right (by decide) hi))

private theorem cut_proper {n : Nat} (x : Fin (2 ^ n - 1)) : Proper (cut x) := by
  refine ⟨rfl, Classical.byContradiction fun h => ?_⟩
  have e : x.val + 1 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    by_cases hi : n ≤ i
    · exact high_zero x hi
    · have a : (x.val + 1).testBit i ≠ true :=
        fun ht => h ⟨(⟨i, by omega⟩ : Fin n).succ, ht⟩
      exact Bool.eq_false_iff.mpr a
  omega

/-- Any verdict-only transcript forcing rejection of all proper cuts on a
constant report contains at least 2^n - 1 calls, even with arbitrary partition
queries. This counts a completed transcript regardless of how it was chosen. -/
theorem verdict_only_lower_bound {n : Nat} (asked : List (Pattern (n + 1)))
    (forced : ∀ q, Proper q → ∀ k, SameVerdicts asked k → ¬ patLe k (ker q)) :
    2 ^ n - 1 ≤ asked.length := by
  let f : Fin (2 ^ n - 1) → Pattern (n + 1) := fun x => ker (cut x)
  have inj : ∀ x y, f x = f y → x = y := by
    intro x y h
    have e := proper_distinct (cut_proper x) (cut_proper y)
      (show patLe (f x) (f y) from h ▸ (patterns _).refl _)
    have he : x.val + 1 = y.val + 1 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : n ≤ i
      · rw [high_zero x hi, high_zero y hi]
      · exact congrFun e (⟨i, by omega⟩ : Fin n).succ
    exact Fin.ext (by omega)
  have nd : ((List.finRange _).map f).Nodup :=
    List.Pairwise.map f (fun x y h e => h (inj x y e)) (List.nodup_finRange _)
  have sub : (List.finRange _).map f ⊆ asked := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact must_ask asked _ (forced _ (cut_proper x))
  simpa using nd.length_le_of_subset sub

/-- Two different ways to merge a third case each keep x and y apart.
Any common upper bound also merges x and y by transitivity. -/
theorem apart_not_principal {n : Nat} {x y z : Fin n} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ¬ ∃ a, ∀ k : Pattern n, Apart k x y ↔ patLe k a := by
  rintro ⟨a, ha⟩
  have l := (ha (glue x z)).mp ((glue_apart_iff xz xy).mpr (by simp [yz, xz]))
  have r := (ha (glue z y)).mp ((glue_apart_iff yz.symm xy).mpr (by simp [xz, xy]))
  exact (ha a).mpr (fun _ _ h => h) (a.iseqv.trans (l _ _ (glue_rel _ _)) (r _ _ (glue_rel _ _)))

/-- At every step the requested kernel is the current lower endpoint. -/
def AsksLo (k : L) : Interval L → List (Request L) → Prop
  | _, [] => True
  | I, q :: qs => q.demand = I.lo ∧ AsksLo k (step R k I q).kept qs

theorem ask_lo_confirmed_le_one (k : L) (qs : List (Request L)) (I : Interval L)
    (h : AsksLo R k I qs) : (run R k I qs).2.2.1 ≤ 1 := by
  have done : ∀ (J : Interval L) (rest : List (Request L)), R.le J.hi J.lo →
      (run R k J rest).2.2.1 = 0 := by
    intro J rest
    induction rest generalizing J with
    | nil => simp [run]
    | cons q qs ih =>
      intro hj
      have hs := (step_free_iff R k J q).mpr ((all_settled_iff R J).mpr hj _)
      have same : (step R k J q).kept = J := by
        unfold step at *
        split <;> try rfl
        split <;> try rfl
        split <;> simp_all
      simp only [run, same, ih J hj]
      omega
  induction qs generalizing I with
  | nil => simp [run]
  | cons q qs ih =>
    obtain ⟨a, w⟩ := q
    obtain ⟨rfl, hrest⟩ := h
    simp only [run]
    have later := ih _ hrest
    simp only [step, R.refl, not_true, ite_false] at later ⊢
    by_cases h : R.le I.hi I.lo
    · simpa [h] using later
    by_cases yes : R.le k I.lo
    · simp [h, yes, done ⟨I.lo, R.meet I.hi I.lo⟩ qs (R.meet_right I.hi I.lo)]
    · simpa [h, yes] using later

/-! ## 8. Changing reports on the same ranked order -/

/-- Remaining call budget. -/
def gap (I : Interval L) := R.rk I.hi - R.rk I.lo

/-- Each block uses a fixed report. Between blocks a repair may replace the
interval, charging any increase in its gap. The next block must justify its
starting interval again. Indices record the initial and final intervals,
the number of oracle calls and the total increase charged at repairs. -/
inductive History : Interval L → Interval L → Nat → Nat → Prop where
  | start (I) : History I I 0 0
  | block {I J calls charge} (prev : History I J calls charge)
      (k : L) (qs : List (Request L)) (valid : Holds R k J) (honest : ∀ q ∈ qs, q.Honest R k) :
      History I (run R k J qs).2.2.2
        (calls + (run R k J qs).2.1 + (run R k J qs).2.2.1) charge
  | repair {I J calls charge} (prev : History I J calls charge) (next : Interval L) :
      History I next calls (charge + (gap R next - gap R J))

/-- Variation bound. Revalidating an interval costs no extra *budget* if it
does not widen the rank gap. Work to perform the repair is priced separately. -/
theorem history_calls_le (anti : ∀ {a b}, R.le a b → R.le b a → a = b)
    {I J : Interval L} {calls charge : Nat} (h : History R I J calls charge) :
    calls + gap R J ≤ gap R I + charge := by
  induction h with
  | start => simp
  | repair => omega
  | block prev k qs valid honest ih =>
    obtain ⟨⟨lower, upper⟩, found, confirmed⟩ := run_potential R k qs _ valid honest
    have ordered := R.rk_le (R.trans lower upper) anti
    unfold gap at *
    omega

end SettledDemands
