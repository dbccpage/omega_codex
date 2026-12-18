/-!
# ANA-051 Slice B recovery (standalone, Lean 4.33 core only)

Distinct mechanisms recovered from the 6,907 UNPORTED declarations, stated
generally where originals were section-local records or `sorry` theorems.
Statement equivalence with originals is claimed only where the canonical
report `../PFPCompressionReview.md` says so.  No `sorry`/`axiom`/`admit`; exact Nat/Int only;
nothing here authorizes a state change (`AuthorityEffect: None`).

Final-repair addendum (PR #1508 slice A): custody verification now checks
an independently supplied expected digest (the earlier `verifyToken`
ignored `t.digest` — that limited predicate is renamed `verifyTaskEpoch`);
the vacuous `graft_preserves_colour` (hypothesis = conclusion) is replaced
by coloured-tree plug preservation/composition/obstruction; elementary
`decide`/`rfl`/projection facts are demoted to `example`s or labelled
elementary corollaries and are not counted as mechanism theorems (audit
table in `PFPCompressionReview.md`); §3 gains the holonomy converse
(trivial closed-walk holonomy + rooted paths + reverse-edge compatibility
⇒ gauge, with obstruction certificate otherwise).  Inventory honesty:
6,907 declarations remain UNPORTED in the inventory; this module is
mechanism recovery, not lossless compression, and blocks retirement.
-/

namespace Ana051B

/-! ## 1. MSS-n / contextual grammar -/

inductive MSS0Level where
  | N | L | C2 | F1 | M1 | H1
  deriving DecidableEq, Repr

def MSS0Level.rank : MSS0Level → Nat
  | .N => 1 | .L => 2 | .C2 => 3 | .F1 => 4 | .M1 => 5 | .H1 => 6

theorem mss0_rank_injective : Function.Injective MSS0Level.rank := by
  intro a b h; cases a <;> cases b <;> simp_all [MSS0Level.rank]

-- Elementary (demoted, not counted): constructor distinctness / rank bound.
example : MSS0Level.C2 ≠ MSS0Level.F1 := by decide
example (l : MSS0Level) : 1 ≤ l.rank := by cases l <;> decide

/-- A face needs a declared 2-cell; dimension alone does not promote. -/
structure Cell where
  dim : Nat
  filling : Option Nat
  deriving DecidableEq, Repr

def Cell.IsFace (c : Cell) : Prop := c.dim = 2 ∧ c.filling.isSome

theorem face_requires_declared_two_cell (c : Cell) (h : c.IsFace) :
    ∃ t, c.filling = some t := by
  obtain ⟨_, hf⟩ := h
  cases ht : c.filling with
  | none => rw [ht] at hf; cases hf
  | some t => exact ⟨t, rfl⟩

theorem unfilled_triangle_not_face (c : Cell) (h : c.filling = none) :
    ¬ c.IsFace := fun hf => by obtain ⟨_, hf2⟩ := hf; rw [h] at hf2; cases hf2

/-- MSS packets: atoms and applications (first child always present). -/
inductive Packet where
  | void
  | atom (head : Fin 36) (tail : List (Fin 36))
  | app (first : Packet) (rest : List Packet)

/-- A rule step at an explicit child address (contextual closure). -/
inductive AtRule (rule : Packet → Packet → Prop) :
    List Nat → Packet → Packet → Prop where
  | root : rule a b → AtRule rule [] a b
  | first : AtRule rule p a b → AtRule rule (0 :: p) (.app a xs) (.app b xs)
  | later {l : List Packet} : AtRule rule p a b →
      AtRule rule ((l.length + 1) :: p)
        (.app c (l ++ a :: r)) (.app c (l ++ b :: r))

/-- `P` holds at every node of the packet. -/
inductive AllP (P : Packet → Prop) : Packet → Prop where
  | void : P .void → AllP P .void
  | atom : P (.atom h t) → AllP P (.atom h t)
  | app : P (.app a xs) → AllP P a → (∀ x ∈ xs, AllP P x) → AllP P (.app a xs)

/-- Contextual steps preserve a nodewise invariant, given the base rule
    preserves `P` at the rewritten node and `P` at an application node is
    stable under replacing a child by an `AllP` child.  Locality lifts to
    every address; the two stability hypotheses are exactly what the
    section-local originals left implicit. -/
theorem atRule_preserves_allP {rule : Packet → Packet → Prop} {P : Packet → Prop}
    (hrule : ∀ {a b}, rule a b → AllP P a → AllP P b)
    (hstabFirst : ∀ {a b xs}, P (.app a xs) → AllP P b → P (.app b xs))
    (hstabLater : ∀ {c l a b r}, P (.app c (l ++ a :: r)) → AllP P b →
      P (.app c (l ++ b :: r)))
    {p a b} (h : AtRule rule p a b) (ha : AllP P a) : AllP P b := by
  induction h with
  | root hr => exact hrule hr ha
  | first _ ih =>
      cases ha with
      | app hP ha0 hxs => exact .app (hstabFirst hP (ih ha0)) (ih ha0) hxs
  | later _ ih =>
      cases ha with
      | app hP hc hxs =>
          refine .app (hstabLater hP (ih ?_)) hc ?_
          · exact hxs _ (by simp)
          · intro x hx
            simp only [List.mem_append, List.mem_cons] at hx ⊢
            rcases hx with hx | rfl | hx
            · exact hxs x (by simp [hx])
            · exact ih (hxs _ (by simp))
            · exact hxs x (by simp [hx])

/-- Semi-Thue contextuality: a step inside a word lifts to any context. -/
def SemiThue {α : Type} (lhs rhs a b : List α) : Prop :=
  ∃ l r, a = l ++ lhs ++ r ∧ b = l ++ rhs ++ r

theorem semiThue_context {α : Type} {lhs rhs a b : List α}
    (h : SemiThue lhs rhs a b) (l r : List α) :
    SemiThue lhs rhs (l ++ a ++ r) (l ++ b ++ r) := by
  obtain ⟨l₀, r₀, rfl, rfl⟩ := h
  exact ⟨l ++ l₀, r₀ ++ r, by simp [List.append_assoc],
    by simp [List.append_assoc]⟩

/-! ## 2. Admitted reconstruction / typed refusal -/

/-- Refusals are typed: distinct reasons are distinct values, so a checker
    cannot silently collapse "stale" into "unregistered". -/
inductive Refusal where
  | unregistered | taskMismatch | sourceMismatch | checkerMismatch
  | contextMismatch | staleEpoch | forgedPayload | excessDefect
  deriving DecidableEq, Repr

-- Elementary (demoted, not counted): constructor distinctness.
example :
    Refusal.staleEpoch ≠ Refusal.unregistered ∧
    Refusal.forgedPayload ≠ Refusal.taskMismatch ∧
    Refusal.contextMismatch ≠ Refusal.checkerMismatch := by decide

/-- Admission by a list of Bool checks: admitted iff every check passes,
    and a single failing check refuses (soundness + completeness of the
    checker against its own specification; the specification itself is
    not thereby authorized). -/
def admitAll (checks : List Bool) : Bool := checks.all id

theorem admitAll_iff (checks : List Bool) :
    admitAll checks = true ↔ ∀ c ∈ checks, c = true := by
  simp [admitAll, List.all_eq_true]

theorem admitAll_refuses_of_mem_false {checks : List Bool}
    (h : false ∈ checks) : admitAll checks = false := by
  cases h' : admitAll checks with
  | false => rfl
  | true =>
      have := (admitAll_iff checks).mp h' false h
      cases this

/-- Typed outcome: admission carries the checked value; refusal carries
    only the reason.  No constructor carries both. -/
inductive Outcome (α : Type) where
  | admitted (value : α)
  | refused (reason : Refusal)
  deriving DecidableEq, Repr

-- Elementary (demoted, not counted): constructor disjointness.
example {α : Type} {a : α} {r : Refusal} :
    Outcome.admitted a ≠ Outcome.refused r := by
  intro h; cases h

/-! ## 3. Nonabelian holonomy (BSS-NF generalized from `Bool`) -/

/-- Minimal group interface (core has no `Equiv.Perm` / group library). -/
class Group' (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

namespace Group'
variable {G : Type} [Group' G]
infixl:70 " *' " => Group'.mul
prefix:75 "⁻¹'" => Group'.inv

structure Edge (V : Type) where
  src : V
  dst : V
  transport : G

def IsWalk {V : Type} : V → V → List (Edge (G := G) V) → Prop
  | u, v, [] => u = v
  | u, v, e :: rest => e.src = u ∧ IsWalk e.dst v rest

/-- Holonomy: later transports multiply on the left (apply first edge first). -/
def holonomy {V : Type} : List (Edge (G := G) V) → G
  | [] => one
  | e :: rest => mul (holonomy rest) e.transport

def SatisfiesGauge {V : Type} (α : V → G) (edges : List (Edge (G := G) V)) : Prop :=
  ∀ e ∈ edges, e.transport = mul (α e.dst) (inv (α e.src))

/-- Telescoping: a gauge-trivial walk has holonomy `α v * (α u)⁻¹`.
    The `Bool`/xor original is the abelian special case; no commutativity
    is used. -/
theorem walk_holonomy {V : Type} (α : V → G) :
    ∀ (u v : V) (es : List (Edge (G := G) V)),
      IsWalk u v es → SatisfiesGauge α es →
      holonomy es = mul (α v) (inv (α u))
  | u, v, [], hwalk, _ => by
      subst hwalk; simp [holonomy, mul_inv]
  | u, v, e :: rest, ⟨hsrc, hrest⟩, hgauge => by
      have he := hgauge e (by simp)
      have hsub : SatisfiesGauge α rest :=
        fun e' hm => hgauge e' (List.mem_cons_of_mem e hm)
      have ih := walk_holonomy α e.dst v rest hrest hsub
      simp only [holonomy, ih, he, hsrc]
      rw [mul_assoc (α v) (inv (α e.dst)) (mul (α e.dst) (inv (α u))),
        ← mul_assoc (inv (α e.dst)) (α e.dst) (inv (α u)), inv_mul, one_mul]

/-- Loop obstruction: nontrivial holonomy around a loop admits no gauge. -/
theorem loop_holonomy_obstruction {V : Type} (v₀ : V)
    (C : List (Edge (G := G) V)) (hcycle : IsWalk v₀ v₀ C)
    (hne : holonomy C ≠ one) :
    ¬ ∃ α : V → G, SatisfiesGauge α C := by
  rintro ⟨α, hgauge⟩
  exact hne (by rw [walk_holonomy α v₀ v₀ C hcycle hgauge, mul_inv])

/-! ### Holonomy converse: trivial closed walks ⇒ gauge

Finite graph = finite edge list `E` over `V`; transports are group
elements (invertible by `inv`).  Reverse-edge compatibility is supplied
as data `rev` with, for `e ∈ E`: `rev e ∈ E`, endpoints swapped, and
`(rev e).transport = inv e.transport`.  Rooted paths: a component root
`root v` and a walk `path v` in `E` from `root v` to `v`, with every
edge of `E` staying inside one component (`root e.src = root e.dst`).
This path system is exactly the data a spanning forest would supply;
acyclicity is not needed for the gauge, and *existence* of a spanning
forest in a finite connected graph is not proved here (fence below:
`gauge_of_reachable` takes reachability as hypothesis and extracts paths
by choice, which is all the converse needs). -/

theorem inv_inv (a : G) : inv (inv a) = a := by
  have h : mul (inv (inv a)) (mul (inv a) a) = a := by
    rw [← mul_assoc, inv_mul, one_mul]
  rwa [inv_mul, mul_one] at h

theorem inv_mul_rev (a b : G) : inv (mul a b) = mul (inv b) (inv a) := by
  have hinner : mul (mul a b) (mul (inv b) (inv a)) = one := by
    rw [mul_assoc a b (mul (inv b) (inv a)),
      ← mul_assoc b (inv b) (inv a), mul_inv, one_mul, mul_inv]
  have h : mul (inv (mul a b))
        (mul (mul a b) (mul (inv b) (inv a))) = mul (inv b) (inv a) := by
    rw [← mul_assoc, inv_mul, one_mul]
  rwa [hinner, mul_one] at h

theorem holonomy_append {V : Type} (xs ys : List (Edge (G := G) V)) :
    holonomy (xs ++ ys) = mul (holonomy ys) (holonomy xs) := by
  induction xs with
  | nil => simp [holonomy, mul_one]
  | cons e rest ih =>
      simp only [List.cons_append, holonomy, ih, mul_assoc]

omit [Group' G] in
theorem isWalk_append {V : Type} {u v w : V}
    {xs ys : List (Edge (G := G) V)}
    (hxs : IsWalk u v xs) (hys : IsWalk v w ys) :
    IsWalk u w (xs ++ ys) := by
  induction xs generalizing u with
  | nil => have huv : u = v := hxs; subst huv; simpa using hys
  | cons e rest ih =>
      obtain ⟨hsrc, hrest⟩ := hxs
      exact ⟨hsrc, ih hrest⟩

/-- Reverse a walk edge-by-edge using the supplied reverse-edge map. -/
def revWalk {V : Type} (rev : Edge (G := G) V → Edge (G := G) V) :
    List (Edge (G := G) V) → List (Edge (G := G) V)
  | [] => []
  | e :: rest => revWalk rev rest ++ [rev e]

theorem inv_one : @Group'.inv G _ (@Group'.one G _) = @Group'.one G _ :=
  (mul_one _).symm.trans (inv_mul _)

theorem holonomy_revWalk {V : Type} (rev : Edge (G := G) V → Edge (G := G) V) {E : List (Edge (G := G) V)}
    (hrevT : ∀ e ∈ E, (rev e).transport = inv e.transport)
:
    ∀ es : List (Edge (G := G) V), (∀ e ∈ es, e ∈ E) →
      holonomy (revWalk rev es) = inv (holonomy es)
  | [], _ => by simp [revWalk, holonomy, inv_one]
  | e :: rest, hmem => by
      have he : e ∈ E := hmem e (by simp)
      have hrest : ∀ e' ∈ rest, e' ∈ E :=
        fun e' hm => hmem e' (List.mem_cons_of_mem e hm)
      simp only [revWalk, holonomy_append, holonomy,
        hrevT e he, one_mul, holonomy_revWalk rev hrevT rest hrest]
      rw [inv_mul_rev]

omit [Group' G] in
theorem isWalk_revWalk {V : Type} (rev : Edge (G := G) V → Edge (G := G) V)
    {E : List (Edge (G := G) V)}
    (hrevSrc : ∀ e ∈ E, (rev e).src = e.dst)
    (hrevDst : ∀ e ∈ E, (rev e).dst = e.src) :
    ∀ {u v : V} (es : List (Edge (G := G) V)),
      IsWalk u v es → (∀ e ∈ es, e ∈ E) → IsWalk v u (revWalk rev es)
  | _, _, [], hwalk, _ => by simpa [revWalk, IsWalk] using hwalk.symm
  | u, v, e :: rest, ⟨hsrc, hrest⟩, hmem => by
      have he : e ∈ E := hmem e (by simp)
      have hrestE : ∀ e' ∈ rest, e' ∈ E :=
        fun e' hm => hmem e' (List.mem_cons_of_mem e hm)
      have ih := isWalk_revWalk rev hrevSrc hrevDst rest hrest hrestE
      refine isWalk_append ih ?_
      exact ⟨hrevSrc e he, (hrevDst e he).trans hsrc⟩

omit [Group' G] in
theorem mem_revWalk {V : Type} (rev : Edge (G := G) V → Edge (G := G) V)
    {E : List (Edge (G := G) V)} (hrevMem : ∀ e ∈ E, rev e ∈ E) :
    ∀ (es : List (Edge (G := G) V)), (∀ e ∈ es, e ∈ E) →
      ∀ e ∈ revWalk rev es, e ∈ E
  | [], _, e, hm => by cases hm
  | e₀ :: rest, hmem, e, hm => by
      simp only [revWalk, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | rfl
      · exact mem_revWalk rev hrevMem rest
          (fun e' h => hmem e' (List.mem_cons_of_mem e₀ h)) e hm
      · exact hrevMem e₀ (hmem e₀ (by simp))

/-- Reachability in the finite edge list `E`. -/
def Reachable {V : Type} (E : List (Edge (G := G) V)) (u v : V) : Prop :=
  ∃ es, IsWalk u v es ∧ ∀ e ∈ es, e ∈ E

/-- **Converse.**  Componentwise rooted paths + reverse-edge compatibility
    + trivial holonomy on every closed walk in `E` ⇒ a gauge
    `α v = holonomy (path v)` satisfying every edge of `E`. -/
theorem gauge_of_trivial_closed_holonomy {V : Type}
    (E : List (Edge (G := G) V)) (rev : Edge (G := G) V → Edge (G := G) V)
    (hrevMem : ∀ e ∈ E, rev e ∈ E)
    (hrevSrc : ∀ e ∈ E, (rev e).src = e.dst)
    (hrevDst : ∀ e ∈ E, (rev e).dst = e.src)
    (hrevT : ∀ e ∈ E, (rev e).transport = inv e.transport)
    (root : V → V) (path : V → List (Edge (G := G) V))
    (hpath : ∀ v, IsWalk (root v) v (path v))
    (hpathE : ∀ v e, e ∈ path v → e ∈ E)
    (hroot : ∀ e ∈ E, root e.src = root e.dst)
    (htriv : ∀ (v : V) (C : List (Edge (G := G) V)),
      IsWalk v v C → (∀ e ∈ C, e ∈ E) → holonomy C = one) :
    ∃ α : V → G, SatisfiesGauge α E := by
  refine ⟨fun v => holonomy (path v), ?_⟩
  intro e he
  -- Closed walk at `root e.src`: path to src, then `e`, then reverse of
  -- path to dst (same root by `hroot`).
  have hwalk : IsWalk (root e.src) (root e.src) (path e.src ++ e :: revWalk rev (path e.dst)) := by
    refine isWalk_append (hpath e.src) ?_
    refine ⟨rfl, ?_⟩
    have hrev := isWalk_revWalk rev hrevSrc hrevDst (path e.dst)
      (hpath e.dst) (fun e' hm => hpathE e.dst e' hm)
    rw [← hroot e he] at hrev
    exact hrev
  have hCE : ∀ e' ∈ path e.src ++ e :: revWalk rev (path e.dst), e' ∈ E := by
    intro e' hm
    simp only [List.mem_append, List.mem_cons] at hm
    rcases hm with hm | rfl | hm
    · exact hpathE e.src e' hm
    · exact he
    · exact mem_revWalk rev hrevMem (path e.dst)
        (fun e'' h => hpathE e.dst e'' h) e' hm
  have hone := htriv (root e.src) _ hwalk hCE
  -- Unfold holonomy of C: inv α(dst) * (e.transport * α(src)) = one.
  have hC_hol : holonomy (path e.src ++ e :: revWalk rev (path e.dst))
      = mul (inv (holonomy (path e.dst)))
          (mul e.transport (holonomy (path e.src))) := by
    simp only [holonomy_append, holonomy,
      holonomy_revWalk rev hrevT (path e.dst) (fun e' hm => hpathE e.dst e' hm), mul_assoc]
  rw [hC_hol] at hone
  -- Left-multiply by α(dst), right-multiply by inv α(src).
  have step1 : mul (holonomy (path e.dst)) one
      = mul e.transport (holonomy (path e.src)) := by
    have := congrArg (mul (holonomy (path e.dst))) hone
    rw [← mul_assoc, mul_inv, one_mul] at this
    exact this.symm
  rw [mul_one] at step1
  have step2 := congrArg (fun x => mul x (inv (holonomy (path e.src)))) step1
  rw [mul_assoc, mul_inv, mul_one] at step2
  exact step2.symm

/-- Connected case: one root reachable to every vertex.  Paths are
    extracted from reachability by choice; no spanning-forest
    acyclicity is claimed or needed. -/
theorem gauge_of_connected {V : Type} (E : List (Edge (G := G) V))
    (rev : Edge (G := G) V → Edge (G := G) V)
    (hrevMem : ∀ e ∈ E, rev e ∈ E)
    (hrevSrc : ∀ e ∈ E, (rev e).src = e.dst)
    (hrevDst : ∀ e ∈ E, (rev e).dst = e.src)
    (hrevT : ∀ e ∈ E, (rev e).transport = inv e.transport)
    (r : V) (hconn : ∀ v, Reachable E r v)
    (htriv : ∀ (v : V) (C : List (Edge (G := G) V)),
      IsWalk v v C → (∀ e ∈ C, e ∈ E) → holonomy C = one) :
    ∃ α : V → G, SatisfiesGauge α E :=
  gauge_of_trivial_closed_holonomy E rev hrevMem hrevSrc hrevDst hrevT
    (fun _ => r) (fun v => Classical.choose (hconn v))
    (fun v => (Classical.choose_spec (hconn v)).1)
    (fun v e hm => (Classical.choose_spec (hconn v)).2 e hm)
    (fun _ _ => rfl) htriv

/-- Path independence: under a gauge, any two walks in `E` with the same
    endpoints have the same holonomy. -/
theorem holonomy_path_independent {V : Type} {E : List (Edge (G := G) V)}
    {α : V → G} (hgauge : SatisfiesGauge α E) {u v : V}
    {es fs : List (Edge (G := G) V)}
    (hes : IsWalk u v es) (hfs : IsWalk u v fs)
    (hesE : ∀ e ∈ es, e ∈ E) (hfsE : ∀ e ∈ fs, e ∈ E) :
    holonomy es = holonomy fs := by
  rw [walk_holonomy α u v es hes (fun e hm => hgauge e (hesE e hm)),
    walk_holonomy α u v fs hfs (fun e hm => hgauge e (hfsE e hm))]

/-- Obstruction certificate: a closed walk in `E` with nontrivial
    holonomy.  It excludes every gauge on `E` (not just on the walk). -/
structure HolonomyObstruction {V : Type} (E : List (Edge (G := G) V)) where
  base : V
  cycle : List (Edge (G := G) V)
  closed : IsWalk base base cycle
  inE : ∀ e ∈ cycle, e ∈ E
  nontrivial : holonomy cycle ≠ one

theorem obstruction_excludes_gauge {V : Type} {E : List (Edge (G := G) V)}
    (obs : HolonomyObstruction (G := G) E) :
    ¬ ∃ α : V → G, SatisfiesGauge α E := by
  rintro ⟨α, hgauge⟩
  exact loop_holonomy_obstruction obs.base obs.cycle obs.closed
    obs.nontrivial ⟨α, fun e hm => hgauge e (obs.inE e hm)⟩

/-- Dichotomy (classical): under rooted paths + reverse compatibility,
    either a gauge exists or an obstruction certificate does.  The
    certificate is the failure witness, not merely `¬ gauge`. -/
theorem gauge_or_obstruction {V : Type}
    (E : List (Edge (G := G) V)) (rev : Edge (G := G) V → Edge (G := G) V)
    (hrevMem : ∀ e ∈ E, rev e ∈ E)
    (hrevSrc : ∀ e ∈ E, (rev e).src = e.dst)
    (hrevDst : ∀ e ∈ E, (rev e).dst = e.src)
    (hrevT : ∀ e ∈ E, (rev e).transport = inv e.transport)
    (root : V → V) (path : V → List (Edge (G := G) V))
    (hpath : ∀ v, IsWalk (root v) v (path v))
    (hpathE : ∀ v e, e ∈ path v → e ∈ E)
    (hroot : ∀ e ∈ E, root e.src = root e.dst) :
    (∃ α : V → G, SatisfiesGauge α E) ∨
      Nonempty (HolonomyObstruction (G := G) E) := by
  by_cases htriv : ∀ (v : V) (C : List (Edge (G := G) V)),
      IsWalk v v C → (∀ e ∈ C, e ∈ E) → holonomy C = one
  · exact Or.inl (gauge_of_trivial_closed_holonomy E rev hrevMem hrevSrc
      hrevDst hrevT root path hpath hpathE hroot htriv)
  · right
    -- Extract a failing closed walk from ¬∀ without Mathlib push_neg.
    have hex : ∃ v C, IsWalk v v C ∧ (∀ e ∈ C, e ∈ E) ∧ holonomy C ≠ one :=
      Classical.byContradiction fun hcon => htriv fun v C hwalk hCE =>
        Classical.byContradiction fun hne => hcon ⟨v, C, hwalk, hCE, hne⟩
    obtain ⟨v, C, hwalk, hCE, hne⟩ := hex
    exact ⟨⟨v, C, hwalk, hCE, hne⟩⟩

end Group'

/-- Order matters concretely: the two transpositions of `Fin 3` do not
    commute, so holonomy is genuinely nonabelian data, not a parity. -/
def swap01 : Fin 3 → Fin 3 := fun x => if x = 0 then 1 else if x = 1 then 0 else x
def swap12 : Fin 3 → Fin 3 := fun x => if x = 1 then 2 else if x = 2 then 1 else x

theorem holonomy_order_matters :
    (swap12 ∘ swap01) 0 ≠ (swap01 ∘ swap12) 0 := by decide

/-! ## 4. Custody / task-bound replay -/

/-- A custody token binds task, epoch and digest.

    DEFECT REPAIRED: the earlier `verifyToken` checked only task and
    epoch and ignored `t.digest`, while its comment claimed exact
    equality on all three — a substituted digest verified.  The limited
    predicate is renamed `verifyTaskEpoch` (it does not verify custody);
    `verifyToken` now takes an *independently supplied* expected digest
    and checks all three fields.  "Independently supplied" is load
    bearing: passing `t.digest` as the expectation verifies nothing
    (`verifyToken_self_digest_vacuous` below).

    RESTRICTED SHADOW (core-only custody): `Aleph.TaskBoundReplay`
    (locally present in the merged Aleph source) is the stronger owner —
    its `check` recomputes `r = executeRecord t r.selected` against the
    caller-supplied typed task rather than comparing a digest.  It is
    not importable into this core-only standalone module (it imports
    Aleph owners), so §4 is only a restricted shadow of that custody;
    where Aleph is importable, transport from there instead of adopting
    this section as canonical custody. -/
structure CustodyToken where
  task : Nat
  epoch : Nat
  digest : Nat
  deriving DecidableEq, Repr

/-- Limited predicate: task/epoch match only.  NOT custody verification;
    it ignores the digest by construction. -/
def verifyTaskEpoch (expectedTask expectedEpoch : Nat) (t : CustodyToken) :
    Bool :=
  t.task == expectedTask && t.epoch == expectedEpoch

/-- Full verification against independently supplied expectations. -/
def verifyToken (expectedTask expectedEpoch expectedDigest : Nat)
    (t : CustodyToken) : Bool :=
  t.task == expectedTask && t.epoch == expectedEpoch &&
    t.digest == expectedDigest

theorem verifyToken_iff {task epoch digest : Nat} {t : CustodyToken} :
    verifyToken task epoch digest t = true ↔
      t.task = task ∧ t.epoch = epoch ∧ t.digest = digest := by
  simp [verifyToken, and_assoc]

/-- Exact acceptance: verification succeeds iff the token is exactly the
    expected token — no field is free. -/
theorem verifyToken_accepts_exact {task epoch digest : Nat}
    {t : CustodyToken} :
    verifyToken task epoch digest t = true ↔
      t = ⟨task, epoch, digest⟩ := by
  rw [verifyToken_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    cases t; simp_all
  · intro h; subst h; exact ⟨rfl, rfl, rfl⟩

theorem verifyToken_refuses_of_ne {task epoch digest : Nat}
    {t : CustodyToken} (h : t ≠ ⟨task, epoch, digest⟩) :
    verifyToken task epoch digest t = false := by
  cases h' : verifyToken task epoch digest t with
  | false => rfl
  | true => exact absurd (verifyToken_accepts_exact.mp h') h

theorem replay_other_task_refuses {task epoch digest : Nat}
    {t : CustodyToken} (h : t.task ≠ task) :
    verifyToken task epoch digest t = false := by
  cases h' : verifyToken task epoch digest t with
  | false => rfl
  | true => exact absurd (verifyToken_iff.mp h').1 h

theorem stale_epoch_refuses {task epoch digest : Nat} {t : CustodyToken}
    (h : t.epoch ≠ epoch) : verifyToken task epoch digest t = false := by
  cases h' : verifyToken task epoch digest t with
  | false => rfl
  | true => exact absurd (verifyToken_iff.mp h').2.1 h

/-- The repaired case: a substituted digest now refuses.  (Under the old
    two-field `verifyToken` this token verified.) -/
theorem substituted_digest_refuses {task epoch digest : Nat}
    {t : CustodyToken} (h : t.digest ≠ digest) :
    verifyToken task epoch digest t = false := by
  cases h' : verifyToken task epoch digest t with
  | false => rfl
  | true => exact absurd (verifyToken_iff.mp h').2.2 h

/-- Countermodel pinning the old defect: the limited predicate accepts a
    token whose digest differs from any expectation one might supply,
    because it never looks at the digest. -/
theorem verifyTaskEpoch_ignores_digest :
    verifyTaskEpoch 1 2 ⟨1, 2, 999⟩ = true ∧
      verifyToken 1 2 3 ⟨1, 2, 999⟩ = false := by decide

/-- Self-supplied expectation is vacuous: checking a token against its
    own digest always passes the digest conjunct, so the expected digest
    must come from an independent source (the task record), not the
    presented token. -/
theorem verifyToken_self_digest_vacuous (t : CustodyToken) :
    verifyToken t.task t.epoch t.digest t = true := by
  simp [verifyToken]

/-- Payload-level verification: token verifies *and* the presented
    payload hashes to the independently expected digest. -/
def verifyPayload {Payload : Type} (digestOf : Payload → Nat)
    (expectedTask expectedEpoch expectedDigest : Nat)
    (t : CustodyToken) (payload : Payload) : Bool :=
  verifyToken expectedTask expectedEpoch expectedDigest t &&
    (digestOf payload == expectedDigest)

theorem verifyPayload_iff {Payload : Type} {digestOf : Payload → Nat}
    {task epoch digest : Nat} {t : CustodyToken} {payload : Payload} :
    verifyPayload digestOf task epoch digest t payload = true ↔
      t = ⟨task, epoch, digest⟩ ∧ digestOf payload = digest := by
  simp [verifyPayload, verifyToken_accepts_exact]

/-- Digest collision is not payload identity: two distinct payloads with
    the same digest both verify.  Acceptance therefore establishes
    `digestOf payload = expectedDigest`, never `payload = original`.
    Custody that needs identity must bind the payload (or a collision-
    resistant digest under an explicit assumption), not this check. -/
theorem digest_collision_not_payload_identity :
    ∃ (digestOf : Nat × Nat → Nat) (a b : Nat × Nat),
      a ≠ b ∧
      verifyPayload digestOf 1 2 1 ⟨1, 2, 1⟩ a = true ∧
      verifyPayload digestOf 1 2 1 ⟨1, 2, 1⟩ b = true :=
  ⟨fun p => p.1 + p.2, (1, 0), (0, 1), by decide, by decide, by decide⟩

/-- Digest-only verification cannot separate colliding payloads: any
    verifier factoring through the digest accepts both or refuses both. -/
theorem digest_only_cannot_separate {Payload : Type} (digest : Payload → Nat)
    (verify : Nat → Bool) {a b : Payload} (h : digest a = digest b) :
    verify (digest a) = verify (digest b) := by rw [h]

/-- Verification is not authority.  The authority effect of *any*
    verification outcome in this module is `none` by construction; a
    verified token grants nothing.  (Definitional/elementary: this
    records the boundary, it does not enforce it on downstream code —
    enforcement is the caller's type discipline.) -/
inductive AuthorityEffect where
  | none | grant
  deriving DecidableEq, Repr

def verificationAuthority (_verified : Bool) : AuthorityEffect := .none

theorem verification_not_authority (task epoch digest : Nat)
    (t : CustodyToken) :
    verificationAuthority (verifyToken task epoch digest t) =
      AuthorityEffect.none := rfl

theorem verified_token_grants_nothing :
    verifyToken 1 2 3 ⟨1, 2, 3⟩ = true ∧
      verificationAuthority (verifyToken 1 2 3 ⟨1, 2, 3⟩) ≠
        AuthorityEffect.grant := by decide

/-! ## 5. Recursive re-entry / quarantine (S28 `sorry` theorems, proved) -/

structure ReentryInput where
  exactRepairCertificatePresent : Bool
  signatures : List String
  deriving DecidableEq, Repr

def dualWitness (i : ReentryInput) : Prop :=
  "Stravinsky" ∈ i.signatures ∧ "Master" ∈ i.signatures

def reentryPermitted (i : ReentryInput) : Prop :=
  i.exactRepairCertificatePresent = true ∧ dualWitness i

def reentryPermittedBool (i : ReentryInput) : Bool :=
  i.exactRepairCertificatePresent &&
    i.signatures.contains "Stravinsky" && i.signatures.contains "Master"

inductive TransitionDecision where
  | permitReentry | retainQuarantine
  deriving DecidableEq, Repr

def decideReentry (i : ReentryInput) : TransitionDecision :=
  if reentryPermittedBool i then .permitReentry else .retainQuarantine

theorem permit_reentry_iff (i : ReentryInput) :
    decideReentry i = .permitReentry ↔ reentryPermitted i := by
  unfold decideReentry reentryPermittedBool reentryPermitted dualWitness
  simp only [Bool.and_eq_true, List.contains_iff_mem]
  by_cases h : i.exactRepairCertificatePresent = true ∧
      "Stravinsky" ∈ i.signatures ∧ "Master" ∈ i.signatures
  · simp [h]
  · simp [h, and_assoc]

theorem no_exact_repair_blocks_reentry (i : ReentryInput)
    (h : i.exactRepairCertificatePresent = false) :
    decideReentry i = .retainQuarantine := by
  unfold decideReentry reentryPermittedBool
  simp [h]

-- Elementary corollary (projection; not counted as mechanism theorem).
theorem reentry_requires_exact_repair {i : ReentryInput}
    (h : reentryPermitted i) : i.exactRepairCertificatePresent = true := h.1

-- Elementary corollary (projection; not counted).
theorem reentry_requires_dual_witness {i : ReentryInput}
    (h : reentryPermitted i) : dualWitness i := h.2

/-- One witness is not enough, even with exact repair. -/
theorem single_witness_insufficient :
    decideReentry ⟨true, ["Stravinsky"]⟩ = .retainQuarantine := by decide

theorem dual_signature_strings_distinct :
    ∀ i : ReentryInput, dualWitness i →
      ∃ s ∈ i.signatures, ∃ t ∈ i.signatures, s ≠ t :=
  fun i h => ⟨"Stravinsky", h.1, "Master", h.2, by decide⟩
-- (Renamed: distinct strings, not thereby independent witnesses.)

/-- Certificate *presence* is not certificate *validity*: the gate reads
    only the presence Bool, so it permits re-entry on a present-but-
    invalid certificate.  Validity is not represented in `ReentryInput`
    at all; a checker that needs it must take the certificate and check
    it, not a presence flag. -/
theorem cert_presence_not_validity :
    ∃ (present valid : Bool),
      present = true ∧ valid = false ∧
      decideReentry ⟨present, ["Stravinsky", "Master"]⟩ =
        .permitReentry :=
  ⟨true, false, rfl, rfl, by decide⟩

/-- Signature *strings* are not independent *witnesses*: both required
    strings can be supplied by a single signer.  `dualWitness` establishes
    two distinct strings in the list, nothing about who produced them;
    independence needs signer identities bound to the signatures. -/
theorem signature_strings_not_independent_witnesses :
    ∃ (i : ReentryInput) (signer : String → Nat),
      dualWitness i ∧ ∀ s ∈ i.signatures, signer s = 0 :=
  ⟨⟨true, ["Stravinsky", "Master"]⟩, fun _ => 0,
    ⟨by simp, by simp⟩, by simp⟩

/-- The boolean gate is not authorization: `permitReentry` is a decision
    value with `AuthorityEffect.none`; acting on it needs a separate
    grant this module does not issue. -/
theorem reentry_gate_not_authorization :
    decideReentry ⟨true, ["Stravinsky", "Master"]⟩ = .permitReentry ∧
      verificationAuthority true = AuthorityEffect.none := by decide


/-- Fuel-bounded recursion: more fuel never un-decides a decided run
    (monotonicity), and zero fuel decides nothing nontrivial. -/
def runFuel (step : Nat → Option Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, s => match step s with
      | some s' => runFuel step fuel s'
      | none => some s

-- Elementary (demoted, not counted): definitional.
example (step : Nat → Option Nat) (s : Nat) :
    runFuel step 0 s = none := rfl

theorem runFuel_terminal (step : Nat → Option Nat) (fuel s : Nat)
    (h : step s = none) : runFuel step (fuel + 1) s = some s := by
  simp [runFuel, h]

/-- Fuel monotonicity (the earlier comment claimed this without proof):
    a decided run stays decided, with the same value, under more fuel. -/
theorem runFuel_mono (step : Nat → Option Nat) :
    ∀ (fuel s x : Nat), runFuel step fuel s = some x →
      runFuel step (fuel + 1) s = some x
  | 0, _, _, h => by cases h
  | fuel + 1, s, x, h => by
      simp only [runFuel] at h ⊢
      cases hstep : step s with
      | none => simpa [hstep] using h
      | some s' =>
          simp only [hstep] at h ⊢
          exact runFuel_mono step fuel s' x h

/-! ## 6. Operadic repair -/

/-- Repair tree: leaves checked locally, internal nodes need an explicit
    composition condition.  Leaves alone do not repair the whole. -/
inductive RepairTree where
  | leaf (ok : Bool)
  | node (left right : RepairTree) (compositionOk : Bool)
  deriving Repr

def RepairTree.allOk : RepairTree → Bool
  | .leaf ok => ok
  | .node l r comp => comp && l.allOk && r.allOk

theorem node_ok_iff {l r : RepairTree} {comp : Bool} :
    (RepairTree.node l r comp).allOk = true ↔
      comp = true ∧ l.allOk = true ∧ r.allOk = true := by
  simp [RepairTree.allOk, and_assoc]

/-- Countermodel to leaf-only repair: every leaf passes, composition fails. -/
theorem leaves_ok_not_sufficient :
    (RepairTree.node (.leaf true) (.leaf true) false).allOk = false := rfl

/-- Local vs compositional repair, separated: `allOk` holds iff every
    leaf passes *and* every composition node passes.  Neither half alone
    suffices (`leaves_ok_not_sufficient` above;
    `composition_ok_not_sufficient` below). -/
def RepairTree.leavesOk : RepairTree → Bool
  | .leaf ok => ok
  | .node l r _ => l.leavesOk && r.leavesOk

def RepairTree.compsOk : RepairTree → Bool
  | .leaf _ => true
  | .node l r comp => comp && l.compsOk && r.compsOk

theorem allOk_iff_leaves_and_comps (t : RepairTree) :
    t.allOk = true ↔ t.leavesOk = true ∧ t.compsOk = true := by
  induction t with
  | leaf ok => simp [RepairTree.allOk, RepairTree.leavesOk, RepairTree.compsOk]
  | node l r comp ihl ihr =>
      show (comp && l.allOk && r.allOk) = true ↔
        (l.leavesOk && r.leavesOk) = true ∧
          (comp && l.compsOk && r.compsOk) = true
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
        Bool.and_eq_true, Bool.and_eq_true, ihl, ihr]
      constructor
      · rintro ⟨⟨hcomp, hl⟩, hr⟩
        exact ⟨⟨hl.1, hr.1⟩, ⟨hcomp, hl.2⟩, hr.2⟩
      · rintro ⟨⟨hll, hrl⟩, ⟨hcomp, hlc⟩, hrc⟩
        exact ⟨⟨hcomp, hll, hlc⟩, hrl, hrc⟩

/-- Countermodel: composition passes everywhere, a leaf fails. -/
theorem composition_ok_not_sufficient :
    (RepairTree.node (.leaf false) (.leaf true) true).compsOk = true ∧
      (RepairTree.node (.leaf false) (.leaf true) true).allOk = false :=
  ⟨rfl, rfl⟩

/-- Composition of repairs: two repaired subtrees plus a passing
    composition check repair the whole — and by `node_ok_iff` each of
    the three hypotheses is necessary, so this is not leaf-only repair
    in disguise. -/
theorem repair_composes {l r : RepairTree}
    (hl : l.allOk = true) (hr : r.allOk = true) :
    (RepairTree.node l r true).allOk = true := by
  simp [RepairTree.allOk, hl, hr]

/-! ### Coloured grafting (replaces vacuous `graft_preserves_colour`)

The earlier theorem assumed `∀ a b, colour (graft a b) = colour a` and
concluded the same equation for specific `a b` — hypothesis = conclusion,
no graft discipline proved.  Replacement: coloured binary trees, a
well-colouredness discipline (children's root colours match the node),
contexts with a hole, and plug.  Preservation, composition of contexts,
and the colour-mismatch obstruction are proved from the definitions. -/

inductive CTree where
  | leaf (colour : Nat)
  | node (colour : Nat) (l r : CTree)
  deriving Repr

def CTree.rootColour : CTree → Nat
  | .leaf c => c
  | .node c _ _ => c

/-- Every node's children have root colour equal to the node's colour. -/
def CTree.WellColoured : CTree → Prop
  | .leaf _ => True
  | .node c l r =>
      l.rootColour = c ∧ r.rootColour = c ∧
        l.WellColoured ∧ r.WellColoured

/-- A context: a tree with one hole. -/
inductive Ctx where
  | hole
  | left (colour : Nat) (ctx : Ctx) (r : CTree)
  | right (colour : Nat) (l : CTree) (ctx : Ctx)

def Ctx.plug : Ctx → CTree → CTree
  | .hole, t => t
  | .left c ctx r, t => .node c (ctx.plug t) r
  | .right c l ctx, t => .node c l (ctx.plug t)

/-- Root colour of the plugged tree, given the hole is filled by a tree
    of root colour `holeColour`. -/
def Ctx.rootColour (holeColour : Nat) : Ctx → Nat
  | .hole => holeColour
  | .left c _ _ => c
  | .right c _ _ => c

/-- The context is well-coloured for a filler of root colour
    `holeColour`: every node on the hole path and every sibling subtree
    respects the discipline. -/
def Ctx.WellColoured (holeColour : Nat) : Ctx → Prop
  | .hole => True
  | .left c ctx r =>
      ctx.rootColour holeColour = c ∧ r.rootColour = c ∧
        ctx.WellColoured holeColour ∧ r.WellColoured
  | .right c l ctx =>
      l.rootColour = c ∧ ctx.rootColour holeColour = c ∧
        l.WellColoured ∧ ctx.WellColoured holeColour

theorem plug_rootColour (ctx : Ctx) (t : CTree) :
    (ctx.plug t).rootColour = ctx.rootColour t.rootColour := by
  cases ctx <;> rfl

/-- **Graft preservation.**  Plugging a well-coloured tree into a context
    well-coloured for its root colour yields a well-coloured tree.  The
    colour match at the hole is a hypothesis with content: it is exactly
    what `plug_colour_mismatch_obstruction` shows cannot be dropped. -/
theorem plug_preserves_wellColoured :
    ∀ (ctx : Ctx) (t : CTree),
      ctx.WellColoured t.rootColour → t.WellColoured →
      (ctx.plug t).WellColoured
  | .hole, _, _, ht => ht
  | .left c ctx r, t, ⟨hroot, hr, hctx, hrw⟩, ht =>
      ⟨by rw [plug_rootColour]; exact hroot, hr,
        plug_preserves_wellColoured ctx t hctx ht, hrw⟩
  | .right c l ctx, t, ⟨hl, hroot, hlw, hctx⟩, ht =>
      ⟨hl, by rw [plug_rootColour]; exact hroot, hlw,
        plug_preserves_wellColoured ctx t hctx ht⟩

/-- Context composition: plugging into a plugged context is plugging
    into the composite context (grafting is associative in this sense). -/
def Ctx.comp : Ctx → Ctx → Ctx
  | .hole, ctx => ctx
  | .left c ctx r, ctx' => .left c (ctx.comp ctx') r
  | .right c l ctx, ctx' => .right c l (ctx.comp ctx')

theorem plug_comp (ctx ctx' : Ctx) (t : CTree) :
    ctx.plug (ctx'.plug t) = (ctx.comp ctx').plug t := by
  induction ctx with
  | hole => rfl
  | left c ctx r ih => simp [Ctx.plug, Ctx.comp, ih]
  | right c l ctx ih => simp [Ctx.plug, Ctx.comp, ih]

/-- Colour-mismatch obstruction: if the filler's root colour differs
    from the colour the context node demands, the graft is not
    well-coloured — no choice of other subtrees repairs the mismatch. -/
theorem plug_colour_mismatch_obstruction {c : Nat} {t r : CTree}
    (h : t.rootColour ≠ c) :
    ¬ (CTree.node c t r).WellColoured :=
  fun hw => h hw.1

theorem graft_colour_mismatch_countermodel :
    ¬ ((Ctx.left 1 .hole (.leaf 1)).plug (.leaf 2)).WellColoured :=
  plug_colour_mismatch_obstruction (by decide)

/-! ## 7. Normal forms / protected distinctions -/

/-- A normalizer that identifies two protected-distinct items admits no
    decoder recovering the distinction (protected distinctions are exactly
    the fibers a faithful normal form must not merge). -/
theorem protected_distinction_blocks_decoder {α β : Type}
    (normalize : α → β) {a b : α} (hmerge : normalize a = normalize b)
    (hdist : a ≠ b) :
    ¬ ∃ decode : β → α, ∀ x, decode (normalize x) = x := by
  rintro ⟨decode, hdec⟩
  exact hdist ((hdec a).symm.trans (by rw [hmerge]; exact hdec b))

/-- Conversely a normalizer with a decoder is injective: faithful normal
    forms separate everything they claim to preserve. -/
theorem decoder_implies_injective {α β : Type} (normalize : α → β)
    (decode : β → α) (hdec : ∀ x, decode (normalize x) = x) :
    Function.Injective normalize :=
  fun a b h => (hdec a).symm.trans (by rw [h]; exact hdec b)

/-- Protected distinctions survive injective relabelling: distinct
    protected items stay distinct (no silent merging by renaming). -/
-- Elementary corollary of injectivity (not counted separately).
theorem protected_distinct_relabel {α β : Type} (f : α → β)
    (hf : Function.Injective f) {a b : α} (h : a ≠ b) : f a ≠ f b :=
  fun he => h (hf he)

theorem protected_nodup_relabel {α β : Type} (f : α → β)
    (hf : Function.Injective f) {xs : List α} (h : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
      rw [List.nodup_cons] at h; simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hm
      obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
      exact h.1 (by rw [← hf hfy]; exact hy)

/-! ## 8. Workflow composition / obstruction -/

/-- A stage either advances the state or obstructs with a typed reason. -/
def Stage (α : Type) := α → Outcome α

def runStages {α : Type} : List (Stage α) → α → Outcome α
  | [], s => .admitted s
  | stage :: rest, s =>
      match stage s with
      | .admitted s' => runStages rest s'
      | .refused r => .refused r

-- Elementary (demoted, not counted): definitional.
example {α : Type} (s : α) :
    runStages ([] : List (Stage α)) s = .admitted s := rfl

/-- An obstruction at the head blocks the whole workflow, whatever follows. -/
theorem obstruction_blocks_workflow {α : Type} {stage : Stage α}
    {rest : List (Stage α)} {s : α} {r : Refusal}
    (h : stage s = .refused r) :
    runStages (stage :: rest) s = .refused r := by
  simp [runStages, h]

/-- Successful stages compose: appending workflows runs both in order. -/
theorem runStages_append {α : Type} (xs ys : List (Stage α)) (s : α) :
    runStages (xs ++ ys) s =
      match runStages xs s with
      | .admitted s' => runStages ys s'
      | .refused r => .refused r := by
  induction xs generalizing s with
  | nil => rfl
  | cons stage rest ih =>
      simp only [List.cons_append, runStages]
      cases h : stage s with
      | admitted s' => exact ih s'
      | refused r => rfl

/-- Stage order matters: two individually harmless stages need not commute. -/
theorem workflow_order_matters :
    runStages [(fun n : Nat => .admitted (n + 1)),
               (fun n : Nat => .admitted (n * 2))] 3 ≠
    runStages [(fun n : Nat => .admitted (n * 2)),
               (fun n : Nat => .admitted (n + 1))] 3 := by decide

end Ana051B
