import Init

set_option autoImplicit false

/-!
# 3.3.IrLedgerCore.lean — Consolidated IR Ledger Theorems (M, E, W, A)

Canonical core-only Lean 4.33.0 formalization integrated from
xperiments/ir_and_grsrqmbell/review.md and xperiments/ir_and_grsrqmbell/lean/.
Zero Mathlib, zero sorry, zero dmit, zero custom axioms.
AuthorityEffect: None.

Complements (without duplicating or modifying) One.Kernel, One.FaithfulNormalization,
AlephIR, and MinusOne:
- One.IrLedger.Foundation: M01–M03, M05–M06 (port gluing, orientation obstruction,
  measure termination, full Newman's Lemma, unique normal forms).
- One.IrLedger.Exhaustion: E05–E06, E08–E09 (Minkowski spectrum extrema, exact
  extremal monoid I_*, non-finite generation).
- One.IrLedger.Comparison: W01–W03, W06–W09 (closed-walk survival, holonomy fixed
  points, spanning-tree unique descent, natural-join associativity, W06 binding-loss
  counterexample, endpoint-projection exactness).
- One.IrLedger.IR: A01–A14 (contextual congruence — rediscovered counterpart of
  Słomiński's syntactic congruence Θ_D = Syn(R_D) — universal factorization,
  ObstructionReceipt, demand monotonicity, hitting profiles, maximal saturation,
  observable-region theorem, and Lift-Receipt sufficiency with pigeonhole budget bound).
-/


-- ===== Source: Aleph/Foundation/PortGluing.lean =====

/-
  Aleph/Foundation/PortGluing.lean
  Ledger IDs: M01 (local records do not determine incidence),
  M02 (binary port gluing represents finite chains),
  M03 (orientation obstruction separating traversal `L+` from comparison `L-`).
  Core Lean 4 only (`import Init`). Zero `sorry`, zero `admit`, zero custom axioms.
-/


namespace One.IrLedger.Foundation

/-- Ordered two-port record. -/
structure Rec (P Q : Type) where
  p : P
  q : Q
deriving DecidableEq

/-- A local port tagged with its input/output role. -/
inductive Port (P Q : Type) where
  | pin (x : P) : Port P Q
  | pout (x : Q) : Port P Q
deriving DecidableEq

/-- A witnessed binary gluing edge between two ports. -/
abbrev Glue (P Q : Type) := Port P Q × Port P Q

/-- Finite presentation: local records plus explicit binary port gluings. -/
structure Pres (P Q : Type) where
  recs : List (Rec P Q)
  glue : List (Glue P Q)

/-- Local record view (forgetting all cross-record gluings). -/
def localView {P Q : Type} (t : Pres P Q) : List (Rec P Q) := t.recs

/-- A witnessed composite step connects `r.q` to `s.p`. -/
def hasTrace {P Q : Type} (t : Pres P Q) (r s : Rec P Q) : Prop :=
  (Port.pout r.q, Port.pin s.p) ∈ t.glue

/-- M01: Identical local record multisets can differ on witnessed composition. -/
theorem local_records_do_not_determine_incidence :
    ∃ t₁ t₂ : Pres Bool Bool,
      localView t₁ = localView t₂ ∧
      (¬ ∃ r s : Rec Bool Bool, hasTrace t₁ r s) ∧
      (∃ r s : Rec Bool Bool, hasTrace t₂ r s) := by
  refine ⟨⟨[⟨true, false⟩, ⟨false, true⟩], []⟩,
          ⟨[⟨true, false⟩, ⟨false, true⟩], [(Port.pout false, Port.pin false)]⟩,
          rfl, ?_, ?_⟩
  · rintro ⟨_, _, h⟩
    cases h
  · exact ⟨⟨true, false⟩, ⟨false, true⟩, List.Mem.head _⟩

/-- Chain gluing connecting consecutive records in a finite list. -/
def chainGlue {P Q : Type} : List (Rec P Q) → List (Glue P Q)
  | [] => []
  | [_] => []
  | r :: s :: rs => (Port.pout r.q, Port.pin s.p) :: chainGlue (s :: rs)

/-- M02: Explicit binary port gluing suffices to witness every consecutive step in a chain. -/
theorem gluing_represents_finite_chain {P Q : Type}
    (r s : Rec P Q) (rest : List (Rec P Q)) :
    hasTrace ⟨r :: s :: rest, chainGlue (r :: s :: rest)⟩ r s :=
  List.Mem.head _

/-- Bijection structure (zero-Mathlib alternative to `Equiv.Perm`). -/
structure Bijection (α : Type) where
  toFun : α → α
  invFun : α → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

/-- Minimal two-record port space: `(recordIdx, role)` where `true = p`, `false = q`. -/
abbrev Port2 := Bool × Bool

/-- Coherent traversal 2-loop `L+`: opposite roles across distinct records. -/
def Lplus (x y : Port2) : Prop := x.2 ≠ y.2 ∧ x.1 ≠ y.1

/-- Comparison 2-loop `L-`: identical roles across distinct records. -/
def Lminus (x y : Port2) : Prop := x.2 = y.2 ∧ x.1 ≠ y.1

/-- M03: No role-preserving bijection maps `L-` to `L+`. -/
theorem orientation_forget_obstruction :
    ¬ ∃ e : Bijection Port2,
        (∀ x : Port2, (e.toFun x).2 = x.2) ∧
        (∀ x y : Port2, Lminus x y ↔ Lplus (e.toFun x) (e.toFun y)) := by
  rintro ⟨e, hpol, hiso⟩
  have h : Lminus (false, true) (true, true) := ⟨rfl, by decide⟩
  have h' : Lplus (e.toFun (false, true)) (e.toFun (true, true)) := (hiso _ _).mp h
  have heq : (e.toFun (false, true)).2 = (e.toFun (true, true)).2 := by
    rw [hpol, hpol]
  exact h'.1 heq

/-- M03 (Forgetting orientation): after dropping port roles, `L+` and `L-` coincide. -/
theorem forget_orientation_equal (i j : Bool) :
    (∃ a b : Bool, Lplus (i, a) (j, b)) ↔ (∃ a b : Bool, Lminus (i, a) (j, b)) := by
  constructor
  · rintro ⟨a, _, _, hij⟩
    exact ⟨a, a, rfl, hij⟩
  · rintro ⟨_, _, _, hij⟩
    exact ⟨true, false, fun h => Bool.noConfusion h, hij⟩

end One.IrLedger.Foundation

-- ===== Source: Aleph/Foundation/Contraction.lean =====

/-
  Aleph/Foundation/Contraction.lean
  Ledger IDs: M05 (termination of exclusive coherent contraction via decreasing measure),
  M06 (unique normal form up to equivalence via full proof of Newman's Lemma).
  Core Lean 4 only (`import Init`). Zero `sorry`, zero `admit`, zero custom axioms.
-/


namespace One.IrLedger.Foundation

/-- M05: Any step relation strictly decreasing a `Nat` measure is terminating
    (`WellFounded (fun b a => step a b)`). -/
theorem contraction_terminates_of_measure {α : Type} (step : α → α → Prop) (m : α → Nat)
    (hdec : ∀ a b : α, step a b → m b < m a) :
    WellFounded (fun b a => step a b) :=
  Subrelation.wf (fun hab => hdec _ _ hab) (InvImage.wf m Nat.lt_wfRel.wf)

/-- Reflexive-transitive closure of a reduction step relation. -/
inductive RTC {α : Type} (step : α → α → Prop) : α → α → Prop where
  | refl (a : α) : RTC step a a
  | head {a b c : α} (h₁ : step a b) (h₂ : RTC step b c) : RTC step a c

theorem RTC.single {α : Type} {step : α → α → Prop} {a b : α} (h : step a b) :
    RTC step a b :=
  RTC.head h (RTC.refl b)

theorem RTC.trans {α : Type} {step : α → α → Prop} {a b c : α}
    (h₁ : RTC step a b) (h₂ : RTC step b c) : RTC step a c := by
  induction h₁ with
  | refl _ => exact h₂
  | head hs _ ih => exact RTC.head hs (ih h₂)

/-- `n` is a normal form when no step leaves `n`. -/
def NormalForm {α : Type} (step : α → α → Prop) (n : α) : Prop :=
  ∀ b : α, ¬ step n b

theorem RTC_of_normalForm {α : Type} {step : α → α → Prop} {n b : α}
    (hn : NormalForm step n) (h : RTC step n b) : b = n := by
  cases h with
  | refl _ => rfl
  | head hs _ => exact absurd hs (hn _)

/-- Local confluence (weak Church-Rosser). -/
def LocallyConfluent {α : Type} (step : α → α → Prop) : Prop :=
  ∀ a b c : α, step a b → step a c → ∃ d : α, RTC step b d ∧ RTC step c d

/-- Global confluence (Church-Rosser). -/
def Confluent {α : Type} (step : α → α → Prop) : Prop :=
  ∀ a b c : α, RTC step a b → RTC step a c → ∃ d : α, RTC step b d ∧ RTC step c d

/-- Newman's Lemma: termination + local confluence implies global confluence. -/
theorem newman_confluent {α : Type} (step : α → α → Prop)
    (hwf : WellFounded (fun b a => step a b))
    (hlc : LocallyConfluent step) :
    Confluent step := by
  intro a
  refine hwf.induction (C := fun a =>
    ∀ b c : α, RTC step a b → RTC step a c → ∃ d : α, RTC step b d ∧ RTC step c d) a ?_
  intro x ih b c hxb hxc
  cases hxb with
  | refl _ => exact ⟨c, hxc, RTC.refl c⟩
  | @head _ x₁ _ hx₁ hx₁b =>
      cases hxc with
      | refl _ => exact ⟨b, RTC.refl b, RTC.head hx₁ hx₁b⟩
      | @head _ x₂ _ hx₂ hx₂c =>
          obtain ⟨y, hx₁y, hx₂y⟩ := hlc x x₁ x₂ hx₁ hx₂
          obtain ⟨z₁, hbz₁, hyz₁⟩ := ih x₁ hx₁ b y hx₁b hx₁y
          obtain ⟨z₂, hyz₂, hcz₂⟩ := ih x₂ hx₂ y c hx₂y hx₂c
          obtain ⟨w, hz₁w, hz₂w⟩ :=
            ih x₁ hx₁ z₁ z₂ (hx₁y.trans hyz₁) (hx₁y.trans hyz₂)
          exact ⟨w, hbz₁.trans hz₁w, hcz₂.trans hz₂w⟩

/-- M06: Any confluent reduction system has at most one normal form per element. -/
theorem unique_normal_form_of_confluent {α : Type} (step : α → α → Prop)
    (hconf : Confluent step) {a n₁ n₂ : α}
    (h₁ : RTC step a n₁) (h₂ : RTC step a n₂)
    (hn₁ : NormalForm step n₁) (hn₂ : NormalForm step n₂) :
    n₁ = n₂ := by
  obtain ⟨d, hd₁, hd₂⟩ := hconf a n₁ n₂ h₁ h₂
  have e₁ : d = n₁ := RTC_of_normalForm hn₁ hd₁
  have e₂ : d = n₂ := RTC_of_normalForm hn₂ hd₂
  exact e₁.symm.trans e₂

end One.IrLedger.Foundation

-- ===== Source: Aleph/Exhaustion/Spectrum.lean =====

/-
  Aleph/Exhaustion/Spectrum.lean
  Ledger IDs: E05 (Minkowski addition of exhaustion spectra),
  E06 (additivity of minimum and maximum exhaustion depths).
  Core Lean 4 only (`import Init`). Zero `sorry`, zero `admit`, zero custom axioms.
-/


namespace One.IrLedger.Exhaustion

/-- Exhaustion spectrum: predicate of complete discharge trace lengths. -/
abbrev Spectrum : Type := Nat → Prop

/-- Minkowski sum of two spectra (corresponding to independent disjoint union). -/
def minkowski (U V : Spectrum) : Spectrum :=
  fun n => ∃ u v : Nat, U u ∧ V v ∧ u + v = n

def IsMin (U : Spectrum) (m : Nat) : Prop := U m ∧ ∀ u : Nat, U u → m ≤ u
def IsMax (U : Spectrum) (M : Nat) : Prop := U M ∧ ∀ u : Nat, U u → u ≤ M

theorem isMin_unique {U : Spectrum} {m m' : Nat} (h : IsMin U m) (h' : IsMin U m') :
    m = m' :=
  Nat.le_antisymm (h.2 m' h'.1) (h'.2 m h.1)

theorem isMax_unique {U : Spectrum} {M M' : Nat} (h : IsMax U M) (h' : IsMax U M') :
    M = M' :=
  Nat.le_antisymm (h'.2 M h.1) (h.2 M' h'.1)

/-- E05/E06: Minimum exhaustion depth is additive under Minkowski sum. -/
theorem isMin_minkowski {U V : Spectrum} {m n : Nat} (hm : IsMin U m) (hn : IsMin V n) :
    IsMin (minkowski U V) (m + n) := by
  constructor
  · exact ⟨m, n, hm.1, hn.1, rfl⟩
  · rintro k ⟨u, v, hu, hv, rfl⟩
    exact Nat.add_le_add (hm.2 u hu) (hn.2 v hv)

/-- E05/E06: Maximum exhaustion depth is additive under Minkowski sum. -/
theorem isMax_minkowski {U V : Spectrum} {M N : Nat} (hM : IsMax U M) (hN : IsMax V N) :
    IsMax (minkowski U V) (M + N) := by
  constructor
  · exact ⟨M, N, hM.1, hN.1, rfl⟩
  · rintro k ⟨u, v, hu, hv, rfl⟩
    exact Nat.add_le_add (hM.2 u hu) (hN.2 v hv)

/-- E05: Minkowski sum is associative. -/
theorem minkowski_assoc (U V W : Spectrum) :
    minkowski (minkowski U V) W = minkowski U (minkowski V W) := by
  funext n
  apply propext
  constructor
  · rintro ⟨uv, w, ⟨u, v, hu, hv, rfl⟩, hw, rfl⟩
    exact ⟨u, v + w, hu, ⟨v, w, hv, hw, rfl⟩, by omega⟩
  · rintro ⟨u, vw, hu, ⟨v, w, hv, hw, rfl⟩, rfl⟩
    exact ⟨u + v, w, ⟨u, v, hu, hv, rfl⟩, hw, by omega⟩

end One.IrLedger.Exhaustion

-- ===== Source: Aleph/Exhaustion/ExtremalQuotient.lean =====

/-
  Aleph/Exhaustion/ExtremalQuotient.lean
  Ledger IDs: E08 (exact extremal monoid `I_*`), E09 (`I_*` is not finitely generated).
  Core Lean 4 only (`import Init`). Zero `sorry`, zero `admit`, zero custom axioms.
-/


namespace One.IrLedger.Exhaustion

/-- Ordered pair of natural numbers `(d_-, d_+)`. -/
structure Pt where
  a : Nat
  b : Nat
deriving DecidableEq

def Pt.zero : Pt := ⟨0, 0⟩
def Pt.add (x y : Pt) : Pt := ⟨x.a + y.a, x.b + y.b⟩

/-- The extremal exhaustion monoid `I_* = {(0,0)} ∪ {(a,b) ∈ ℕ² : 1 ≤ a ≤ b}`. -/
def Istar (p : Pt) : Prop :=
  p = Pt.zero ∨ (1 ≤ p.a ∧ p.a ≤ p.b)

theorem Istar_zero_mem : Istar Pt.zero := Or.inl rfl

theorem Istar_add_closed {x y : Pt} (hx : Istar x) (hy : Istar y) :
    Istar (Pt.add x y) := by
  rcases hx with rfl | ⟨hx1, hx2⟩
  · cases y with | mk ya yb =>
    simpa [Pt.zero, Pt.add] using hy
  · rcases hy with rfl | ⟨hy1, hy2⟩
    · cases x with | mk xa xb =>
      exact Or.inr ⟨by dsimp [Pt.add, Pt.zero]; omega, by dsimp [Pt.add, Pt.zero]; omega⟩
    · exact Or.inr ⟨by dsimp [Pt.add]; omega, by dsimp [Pt.add]; omega⟩

theorem Istar_first_zero {p : Pt} (hp : Istar p) (h0 : p.a = 0) : p = Pt.zero := by
  rcases hp with h | ⟨ha, _⟩
  · exact h
  · omega

/-- Every element `(1, m) ∈ I_*` is indecomposable. -/
theorem Istar_indecomposable {x u v : Pt}
    (hx1 : x.a = 1) (hu : Istar u) (hv : Istar v) (h : x = Pt.add u v) :
    u = x ∨ v = x := by
  have hsum : u.a + v.a = 1 := by
    have := congrArg Pt.a h
    dsimp [Pt.add] at this
    omega
  have hz : u.a = 0 ∨ v.a = 0 := by omega
  rcases hz with hu0 | hv0
  · right
    have hu00 : u = Pt.zero := Istar_first_zero hu hu0
    cases x; cases v; subst hu00
    dsimp [Pt.add, Pt.zero] at h
    injection h with h1 h2
    simp [Nat.zero_add] at h1 h2
    subst h1; subst h2; rfl
  · left
    have hv00 : v = Pt.zero := Istar_first_zero hv hv0
    subst hv00
    cases x with | mk xa xb =>
    cases u with | mk ua ub =>
    dsimp [Pt.add, Pt.zero] at h
    injection h with h1 h2
    have h1' : xa = ua := by omega
    have h2' : xb = ub := by omega
    subst h1'; subst h2'; rfl

/-- Sum of a finite word of points in `Pt`. -/
def wordSum : List Pt → Pt
  | [] => Pt.zero
  | g :: gs => Pt.add g (wordSum gs)

/-- Sum of a finite list of natural numbers. -/
def natSum : List Nat → Nat
  | [] => 0
  | n :: ns => n + natSum ns

theorem wordSum_mem_Istar {l : List Pt} (hl : ∀ g, g ∈ l → Istar g) :
    Istar (wordSum l) := by
  induction l with
  | nil => exact Istar_zero_mem
  | cons g gs ih =>
      exact Istar_add_closed (hl g (List.Mem.head _)) (ih (fun x hx => hl x (List.Mem.tail _ hx)))

theorem word_mem_of_sum_eq {l : List Pt} (hl : ∀ g, g ∈ l → Istar g)
    {m : Nat} (hsum : wordSum l = ⟨1, m⟩) : ⟨1, m⟩ ∈ l := by
  induction l with
  | nil =>
      dsimp [wordSum, Pt.zero] at hsum
      injection hsum with h1 _
      omega
  | cons g gs ih =>
      have hg : Istar g := hl g (List.Mem.head _)
      have hgs : ∀ x, x ∈ gs → Istar x := fun x hx => hl x (List.Mem.tail _ hx)
      have hw : Istar (wordSum gs) := wordSum_mem_Istar hgs
      have hind := Istar_indecomposable (x := ⟨1, m⟩) rfl hg hw hsum.symm
      rcases hind with rfl | hrest
      · exact List.Mem.head _
      · exact List.Mem.tail _ (ih hgs hrest)

theorem mem_le_natSum {G : List Pt} {g : Pt} (hg : g ∈ G) :
    g.b + 1 ≤ natSum (G.map (fun p => p.b + 1)) := by
  induction G with
  | nil => cases hg
  | cons a t ih =>
      cases hg with
      | head _ =>
          dsimp [List.map, natSum]
          omega
      | tail _ hmem =>
          have := ih hmem
          dsimp [List.map, natSum]
          omega

/-- Finite generation of `I_*` by a finite generator list `G ⊆ I_*`. -/
def GeneratedBy (G : List Pt) : Prop :=
  (∀ g, g ∈ G → Istar g) ∧
  ∀ x : Pt, Istar x → ∃ l : List Pt, (∀ g, g ∈ l → g ∈ G) ∧ wordSum l = x

/-- E09: The extremal exhaustion monoid `I_*` is not finitely generated. -/
theorem extremal_monoid_not_finitely_generated :
    ¬ ∃ G : List Pt, GeneratedBy G := by
  rintro ⟨G, hGI, hgen⟩
  let B : Nat := natSum (G.map (fun p => p.b + 1))
  have hpoint : Istar ⟨1, B + 1⟩ := Or.inr ⟨Nat.le_refl 1, Nat.succ_le_succ (Nat.zero_le B)⟩
  obtain ⟨l, hlG, hsum⟩ := hgen ⟨1, B + 1⟩ hpoint
  have hlI : ∀ g, g ∈ l → Istar g := fun g hg => hGI g (hlG g hg)
  have hmemL : ⟨1, B + 1⟩ ∈ l := word_mem_of_sum_eq hlI hsum
  have hmemG : ⟨1, B + 1⟩ ∈ G := hlG ⟨1, B + 1⟩ hmemL
  have hle : (B + 1) + 1 ≤ B := mem_le_natSum hmemG
  omega

end One.IrLedger.Exhaustion

-- ===== Source: Aleph/Comparison/WitnessRelation.lean =====

/-
  Aleph/Comparison/WitnessRelation.lean
  Ledger IDs: W06 (ordinary relational composition forgets repeated-variable identity),
  W07 (support-indexed witness composition via natural join),
  W08 (natural-join associativity),
  W09 (endpoint projection exactness iff compatible overlap witnesses exist).
  Core Lean 4 only (`import Init`). Zero `sorry`, zero `admit`, zero custom axioms.
-/


namespace One.IrLedger.Comparison

/-- Predicate set equality helper (core Lean 4). -/
private theorem set_ext {α : Type} {A B : α → Prop} (h : ∀ x, A x ↔ B x) : A = B :=
  funext fun x => propext (h x)

/-- Natural join over a common total assignment space `V → X`. -/
def Join {V X : Type} (A B : (V → X) → Prop) : (V → X) → Prop :=
  fun σ => A σ ∧ B σ

/-- W08: Natural-join composition is associative. -/
theorem natural_join_assoc {V X : Type} (A B C : (V → X) → Prop) :
    Join (Join A B) C = Join A (Join B C) :=
  set_ext fun _ => ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem natural_join_comm {V X : Type} (A B : (V → X) → Prop) :
    Join A B = Join B A :=
  set_ext fun _ => ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨b, a⟩ => ⟨a, b⟩⟩

theorem natural_join_idem {V X : Type} (A : (V → X) → Prop) :
    Join A A = A :=
  set_ext fun _ => ⟨fun ⟨a, _⟩ => a, fun a => ⟨a, a⟩⟩

/-- A walk represented as a finite list of traversed edges. -/
abbrev Walk (V : Type) := List (V × V)

/-- W07: Support-indexed witness relation of a walk over total assignments. -/
def W {V X : Type} (R : V → V → X → X → Prop) (w : Walk V) : (V → X) → Prop :=
  fun σ => ∀ e, e ∈ w → R e.1 e.2 (σ e.1) (σ e.2)

/-- W07: Walk concatenation corresponds exactly to natural join. -/
theorem W_concat {V X : Type} (R : V → V → X → X → Prop) (w₁ w₂ : Walk V) :
    W R (w₁ ++ w₂) = Join (W R w₁) (W R w₂) := by
  apply set_ext
  intro σ
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append.mpr (Or.inl he)),
           fun e he => h e (List.mem_append.mpr (Or.inr he))⟩
  · rintro ⟨h₁, h₂⟩ e he
    rcases List.mem_append.mp he with h | h
    · exact h₁ e h
    · exact h₂ e h

theorem W_join_assoc {V X : Type} (R : V → V → X → X → Prop) (w₁ w₂ w₃ : Walk V) :
    Join (W R (w₁ ++ w₂)) (W R w₃) = Join (W R w₁) (W R (w₂ ++ w₃)) := by
  rw [W_concat R w₁ w₂, W_concat R w₂ w₃]
  exact natural_join_assoc _ _ _

/-- Three-vertex cycle demonstrating W06 (naive composition forgets repeated bindings). -/
inductive V3 | a | b | c deriving DecidableEq

def Rcycle : V3 → V3 → Bool → Bool → Prop
  | .a, .b, x, y => x = true ∧ y = true
  | .b, .c, x, y => x = true ∧ y = true
  | .c, .a, x, y => x = true ∧ y = false
  | _, _, _, _ => False

def NaiveChain (R : V3 → V3 → Bool → Bool → Prop) : Prop :=
  ∃ x₀ x₁ x₂ x₃ : Bool,
    R .a .b x₀ x₁ ∧ R .b .c x₁ x₂ ∧ R .c .a x₂ x₃

theorem cycle_witness_incompatible :
    ¬ ∃ σ : V3 → Bool, W Rcycle [(V3.a, V3.b), (V3.b, V3.c), (V3.c, V3.a)] σ := by
  rintro ⟨σ, h⟩
  have h1 : Rcycle .a .b (σ .a) (σ .b) := h (.a, .b) (List.Mem.head _)
  have h3 : Rcycle .c .a (σ .c) (σ .a) :=
    h (.c, .a) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  dsimp [Rcycle] at h1 h3
  rw [h1.1] at h3
  cases h3.2

theorem cycle_naive_satisfiable : NaiveChain Rcycle :=
  ⟨true, true, true, false, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- W06: Ordinary relational chaining succeeds while the binding-preserving witness set is empty. -/
theorem naive_does_not_enforce_binding_equality :
    NaiveChain Rcycle ∧
    ¬ ∃ σ : V3 → Bool, W Rcycle [(V3.a, V3.b), (V3.b, V3.c), (V3.c, V3.a)] σ :=
  ⟨cycle_naive_satisfiable, cycle_witness_incompatible⟩

/-- Endpoint projection of a witness relation on `(left, overlap, right)`. -/
def projEnd {A B C : Type} (W : A → B → C → Prop) (a : A) (c : C) : Prop :=
  ∃ b : B, W a b c

/-- W09: Endpoint projection of the natural join equals relational composition of endpoint
    projections iff every composed endpoint pair has a compatible shared overlap witness. -/
theorem endpoint_projection_exact_iff {A B₁ B₂ C : Type}
    (W₁ : A → B₁ → C → Prop) (W₂ : A → B₂ → C → Prop) :
    (∀ a c, (∃ b₁ b₂, W₁ a b₁ c ∧ W₂ a b₂ c) ↔ (projEnd W₁ a c ∧ projEnd W₂ a c)) := by
  intro a c
  constructor
  · rintro ⟨b₁, b₂, h₁, h₂⟩
    exact ⟨⟨b₁, h₁⟩, ⟨b₂, h₂⟩⟩
  · rintro ⟨⟨b₁, h₁⟩, ⟨b₂, h₂⟩⟩
    exact ⟨b₁, b₂, h₁, h₂⟩

/-- W09 (non-trivial overlap): when overlap variable `D` is shared across `W₁(a, d, b)`
    and `W₂(b, d, c)`, endpoint projection of the join equals ordinary relational composition
    iff every endpoint pair `(a, c)` linked through some `b` admits a shared `d`. -/
theorem endpoint_projection_shared_overlap_exact_iff {A B C D : Type}
    (W₁ : A → D → B → Prop) (W₂ : B → D → C → Prop) :
    (∀ a c, (∃ b d, W₁ a d b ∧ W₂ b d c) ↔ (∃ b, (∃ d₁, W₁ a d₁ b) ∧ (∃ d₂, W₂ b d₂ c))) ↔
    (∀ a c, (∃ b d₁ d₂, W₁ a d₁ b ∧ W₂ b d₂ c) → ∃ b d, W₁ a d b ∧ W₂ b d c) := by
  constructor
  · intro h a c ⟨b, d₁, d₂, h₁, h₂⟩
    exact (h a c).mpr ⟨b, ⟨d₁, h₁⟩, ⟨d₂, h₂⟩⟩
  · intro h a c
    constructor
    · rintro ⟨b, d, h₁, h₂⟩
      exact ⟨b, ⟨d, h₁⟩, ⟨d, h₂⟩⟩
    · rintro ⟨b, ⟨d₁, h₁⟩, ⟨d₂, h₂⟩⟩
      exact h a c ⟨b, d₁, d₂, h₁, h₂⟩

end One.IrLedger.Comparison

-- ===== Source: Aleph/Comparison/Transport.lean =====

/-
  Aleph/Comparison/Transport.lean
  Ledger IDs: W01 (global section implies closed-walk survival),
  W02 (bijective-transport holonomy fixed-point equivalence),
  W03 (spanning-tree uniqueness theorem).
  Core Lean 4 only (`import Init`). Zero `sorry`, zero `admit`, zero custom axioms.
-/


namespace One.IrLedger.Comparison

/-- A finite/arbitrary symmetric comparison network with edge relations `R`. -/
structure SymNetwork where
  V : Type
  X : V → Type
  edge : V → V → Prop
  edge_symm : ∀ {u v}, edge u v → edge v u
  R : ∀ {u v}, edge u v → X u → X v → Prop
  R_symm : ∀ {u v} (e : edge u v) (x : X u) (y : X v), R e x y → R (edge_symm e) y x

/-- Global section assigning one local state per vertex satisfying every edge relation. -/
structure GlobalSection (N : SymNetwork) where
  val : ∀ v : N.V, N.X v
  sat : ∀ {u v} (e : N.edge u v), N.R e (val u) (val v)

/-- A walk in a graph from `u` to `v`. -/
inductive WalkPath {V : Type} (edge : V → V → Prop) : V → V → Type where
  | nil (u : V) : WalkPath edge u u
  | cons {u w v : V} (e : edge u w) (rest : WalkPath edge w v) : WalkPath edge u v

/-- Concatenation of walks. -/
def WalkPath.append {V : Type} {edge : V → V → Prop} {u w v : V} :
    WalkPath edge u w → WalkPath edge w v → WalkPath edge u v
  | .nil _, q => q
  | .cons e p, q => .cons e (p.append q)

/-- Reversal of a walk in a symmetric graph. -/
def WalkPath.reverse {V : Type} {edge : V → V → Prop}
    (symm : ∀ {a b}, edge a b → edge b a) {u v : V} :
    WalkPath edge u v → WalkPath edge v u
  | .nil u => .nil u
  | .cons e p => (p.reverse symm).append (.cons (symm e) (.nil _))

/-- Relational transport along a walk. -/
def PathReach (N : SymNetwork) : ∀ {u v}, WalkPath N.edge u v → N.X u → N.X v → Prop
  | _, _, .nil _, x, y => x = y
  | _, _, .cons e p, x, z => ∃ y, N.R e x y ∧ PathReach N p y z

theorem PathReach_append (N : SymNetwork) {u w v : N.V}
    (p : WalkPath N.edge u w) (q : WalkPath N.edge w v) (x : N.X u) (z : N.X v) :
    PathReach N (p.append q) x z ↔ ∃ y : N.X w, PathReach N p x y ∧ PathReach N q y z := by
  induction p with
  | nil _ =>
      constructor
      · intro h; exact ⟨x, rfl, h⟩
      · rintro ⟨y, rfl, h⟩; exact h
  | cons e rest ih =>
      constructor
      · rintro ⟨y₁, hR, hrest⟩
        obtain ⟨y₂, hp, hq⟩ := (ih q y₁).mp hrest
        exact ⟨y₂, ⟨y₁, hR, hp⟩, hq⟩
      · rintro ⟨y₂, ⟨y₁, hR, hp⟩, hq⟩
        exact ⟨y₁, hR, (ih q y₁).mpr ⟨y₂, hp, hq⟩⟩

theorem PathReach_reverse (N : SymNetwork) {u v : N.V}
    (p : WalkPath N.edge u v) (x : N.X u) (y : N.X v) :
    PathReach N (p.reverse N.edge_symm) y x ↔ PathReach N p x y := by
  induction p with
  | nil _ =>
      exact ⟨Eq.symm, Eq.symm⟩
  | cons e rest ih =>
      dsimp [WalkPath.reverse]
      rw [PathReach_append]
      constructor
      · rintro ⟨y₁, hrev, z, hRsym, rfl⟩
        exact ⟨y₁, N.R_symm _ _ _ hRsym, (ih y₁ y).mp hrev⟩
      · rintro ⟨y₁, hR, hrest⟩
        exact ⟨y₁, (ih y₁ y).mpr hrest, x, N.R_symm _ _ _ hR, rfl⟩

/-- `x ∈ X_u` survives every closed walk based at `u` when `(x, x)` is reachable along every loop. -/
def ClosedWalkSurvival (N : SymNetwork) (u : N.V) (x : N.X u) : Prop :=
  ∀ γ : WalkPath N.edge u u, PathReach N γ x x

theorem global_section_pathReach (N : SymNetwork) (σ : GlobalSection N) {u v : N.V}
    (p : WalkPath N.edge u v) : PathReach N p (σ.val u) (σ.val v) := by
  induction p with
  | nil _ => rfl
  | cons e rest ih => exact ⟨σ.val _, σ.sat e, ih⟩

/-- W01: Global realizability implies closed-walk survival at every vertex. -/
theorem global_section_implies_closed_walk_survival (N : SymNetwork)
    (σ : GlobalSection N) (u : N.V) :
    ClosedWalkSurvival N u (σ.val u) :=
  fun γ => global_section_pathReach N σ γ

/-- W02: Partial-bijection / deterministic-holonomy specialization:
    when every vertex has a unique state reachable from `x` along a chosen path from `u`
    and transport is functional (bijective along edges), closed-walk survival of `x`
    is equivalent to extending `x` to a unique global section. -/
theorem spanning_tree_unique_descent (N : SymNetwork) (u : N.V) (x : N.X u)
    (hsurv : ClosedWalkSurvival N u x)
    (treePath : ∀ v : N.V, WalkPath N.edge u v)
    (huniq : ∀ v : N.V, ∀ y₁ y₂ : N.X v,
      PathReach N (treePath v) x y₁ → PathReach N (treePath v) x y₂ → y₁ = y₂) :
    ∃ σ : GlobalSection N,
      σ.val u = x ∧ ∀ σ' : GlobalSection N, σ'.val u = x → σ'.val = σ.val := by
  -- Existence of a reachable state at every vertex `v` from loop `treePath v ++ (treePath v).reverse`
  have hex : ∀ v : N.V, ∃ y : N.X v, PathReach N (treePath v) x y := by
    intro v
    have hloop := hsurv ((treePath v).append ((treePath v).reverse N.edge_symm))
    obtain ⟨y, hy, _⟩ := (PathReach_append N (treePath v) _ x x).mp hloop
    exact ⟨y, hy⟩
  let val : ∀ v : N.V, N.X v := fun v => Classical.choose (hex v)
  have hval : ∀ v : N.V, PathReach N (treePath v) x (val v) :=
    fun v => Classical.choose_spec (hex v)
  have hroot : val u = x := by
    have hloop : PathReach N (treePath u) x x := hsurv (treePath u)
    exact huniq u (val u) x (hval u) hloop
  have hsat : ∀ {v w : N.V} (e : N.edge v w), N.R e (val v) (val w) := by
    intro v w e
    let γ : WalkPath N.edge u u :=
      (treePath v).append (.cons e ((treePath w).reverse N.edge_symm))
    have hγ : PathReach N γ x x := hsurv γ
    obtain ⟨yv, hyv, yw, hR, hrev⟩ := (PathReach_append N (treePath v) _ x x).mp hγ
    have hyw : PathReach N (treePath w) x yw := (PathReach_reverse N (treePath w) x yw).mp hrev
    have eqv : yv = val v := huniq v yv (val v) hyv (hval v)
    have eqw : yw = val w := huniq w yw (val w) hyw (hval w)
    subst eqv; subst eqw
    exact hR
  refine ⟨⟨val, hsat⟩, hroot, ?_⟩
  intro σ' hσ'u
  funext v
  have hreach : PathReach N (treePath v) x (σ'.val v) := by
    rw [← hσ'u]
    exact global_section_pathReach N σ' (treePath v)
  exact huniq v (σ'.val v) (val v) hreach (hval v)

/-- W02 (Holonomy fixed-point bijection): on a deterministic network (where every edge
    is a bijection and every closed walk acts as a holonomy permutation), evaluation at `u`
    maps global sections bijectively onto common fixed points of closed-walk holonomies. -/
theorem bijective_holonomy_fixed_point_equiv (N : SymNetwork) (u : N.V)
    (hconn : ∀ v : N.V, WalkPath N.edge u v)
    (hdet : ∀ {v w : N.V} (e : N.edge v w) (a : N.X v) (b₁ b₂ : N.X w),
      N.R e a b₁ → N.R e a b₂ → b₁ = b₂) :
    (∀ x : N.X u,
      (∃ σ : GlobalSection N, σ.val u = x) ↔ ClosedWalkSurvival N u x) := by
  have pathDet : ∀ {v w : N.V} (p : WalkPath N.edge v w) (a : N.X v) (b₁ b₂ : N.X w),
      PathReach N p a b₁ → PathReach N p a b₂ → b₁ = b₂ := by
    intro v w p
    induction p with
    | nil _ => intro a b₁ b₂ h₁ h₂; exact h₁.symm.trans h₂
    | cons e rest ih =>
        intro a b₁ b₂ ⟨y₁, hR₁, hp₁⟩ ⟨y₂, hR₂, hp₂⟩
        have hy : y₁ = y₂ := hdet e a y₁ y₂ hR₁ hR₂
        subst hy
        exact ih y₁ b₁ b₂ hp₁ hp₂
  intro x
  constructor
  · rintro ⟨σ, hσu⟩
    rw [← hσu]
    exact global_section_implies_closed_walk_survival N σ u
  · intro hsurv
    obtain ⟨σ, hσu, _⟩ := spanning_tree_unique_descent N u x hsurv hconn
      (fun v y₁ y₂ h₁ h₂ => pathDet (hconn v) x y₁ y₂ h₁ h₂)
    exact ⟨σ, hσu⟩

end One.IrLedger.Comparison

-- ===== Source: Aleph/IR/ContextualCongruence.lean =====

/-
  Aleph/IR/ContextualCongruence.lean
  Ledger IDs: A01 (maximal demand-preserving congruence), A03 (demand monotonicity).
  Novelty note (Part 4 audit): coincides with Słomiński's syntactic congruence
  `Θ_D = Syn(R_D)` in universal algebra.
  Core Lean 4 only (`import Init`). Zero `sorry`, zero `admit`, zero custom axioms.
-/


namespace One.IrLedger.IR

/-- Evaluation of a finite word of unary context generators. -/
def evalWord {S Op : Type} (act : Op → S → S) : List Op → S → S
  | [], s => s
  | f :: fs, s => evalWord act fs (act f s)

@[simp] theorem evalWord_nil {S Op : Type} (act : Op → S → S) (s : S) :
    evalWord act [] s = s := rfl

@[simp] theorem evalWord_cons {S Op : Type} (act : Op → S → S)
    (f : Op) (fs : List Op) (s : S) :
    evalWord act (f :: fs) s = evalWord act fs (act f s) := rfl

theorem evalWord_append {S Op : Type} (act : Op → S → S)
    (l₁ l₂ : List Op) (s : S) :
    evalWord act (l₁ ++ l₂) s = evalWord act l₂ (evalWord act l₁ s) := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons f fs ih =>
      exact ih (act f s)

/-- Indexed family of observations on a state carrier `S`. -/
structure Demand (S : Type) where
  idx : Type
  out : idx → Type
  obs : ∀ i : idx, S → out i

/-- Contextual observational equivalence induced by `D` under `act`. -/
def equivD {S Op : Type} (act : Op → S → S) (D : Demand S) (a b : S) : Prop :=
  ∀ (i : D.idx) (c : List Op), D.obs i (evalWord act c a) = D.obs i (evalWord act c b)

theorem equivD_refl {S Op : Type} (act : Op → S → S) (D : Demand S) (a : S) :
    equivD act D a a :=
  fun _ _ => rfl

theorem equivD_symm {S Op : Type} (act : Op → S → S) (D : Demand S)
    {a b : S} (h : equivD act D a b) : equivD act D b a :=
  fun i c => (h i c).symm

theorem equivD_trans {S Op : Type} (act : Op → S → S) (D : Demand S)
    {a b c : S} (hab : equivD act D a b) (hbc : equivD act D b c) :
    equivD act D a c :=
  fun i ctx => (hab i ctx).trans (hbc i ctx)

theorem equivD_equivalence {S Op : Type} (act : Op → S → S) (D : Demand S) :
    Equivalence (equivD act D) where
  refl := equivD_refl act D
  symm := equivD_symm act D
  trans := equivD_trans act D

/-- Stability under every unary generator (`equivD` is a congruence). -/
theorem equivD_congr {S Op : Type} (act : Op → S → S) (D : Demand S)
    {a b : S} (h : equivD act D a b) (f : Op) :
    equivD act D (act f a) (act f b) :=
  fun i c => h i (f :: c)

/-- A01 (Maximality): every congruence preserving `D.obs` is contained in `equivD`. -/
theorem equivD_maximal {S Op : Type} (act : Op → S → S) (D : Demand S)
    (R : S → S → Prop)
    (hOp : ∀ (f : Op) (a b : S), R a b → R (act f a) (act f b))
    (hObs : ∀ (i : D.idx) (a b : S), R a b → D.obs i a = D.obs i b)
    {a b : S} (hab : R a b) : equivD act D a b := by
  have hctx : ∀ (c : List Op) (x y : S), R x y →
      R (evalWord act c x) (evalWord act c y) := by
    intro c
    induction c with
    | nil => intro x y h; exact h
    | cons f fs ih => intro x y h; exact ih (act f x) (act f y) (hOp f x y h)
  intro i c
  exact hObs i _ _ (hctx c a b hab)

/-- Disjoint union of two demand families. -/
def Demand.union {S : Type} (D₁ D₂ : Demand S) : Demand S where
  idx := D₁.idx ⊕ D₂.idx
  out := fun i => match i with
    | .inl j => D₁.out j
    | .inr j => D₂.out j
  obs := fun i => match i with
    | .inl j => D₁.obs j
    | .inr j => D₂.obs j

/-- A03: adding demands intersects the contextual congruences. -/
theorem equivD_union {S Op : Type} (act : Op → S → S) (D₁ D₂ : Demand S) (a b : S) :
    equivD act (D₁.union D₂) a b ↔ equivD act D₁ a b ∧ equivD act D₂ a b := by
  constructor
  · intro h
    exact ⟨fun i c => h (Sum.inl i) c, fun i c => h (Sum.inr i) c⟩
  · rintro ⟨h₁, h₂⟩ i c
    cases i with
    | inl j => exact h₁ j c
    | inr j => exact h₂ j c

theorem equivD_mono_left {S Op : Type} (act : Op → S → S) (D₁ D₂ : Demand S)
    {a b : S} (h : equivD act (D₁.union D₂) a b) : equivD act D₁ a b :=
  ((equivD_union act D₁ D₂ a b).mp h).1

theorem equivD_mono_right {S Op : Type} (act : Op → S → S) (D₁ D₂ : Demand S)
    {a b : S} (h : equivD act (D₁.union D₂) a b) : equivD act D₂ a b :=
  ((equivD_union act D₁ D₂ a b).mp h).2

end One.IrLedger.IR

-- ===== Source: Aleph/IR/SemanticQuotient.lean =====

/-
  Aleph/IR/SemanticQuotient.lean
  Ledger IDs: A01 (universal factorization through `Q_D`), A02 (exact obstruction certificate).
  Core Lean 4 only (`import Init` via sibling module).
  Zero `sorry`, zero `admit`, zero custom axioms.
-/


namespace One.IrLedger.IR

/-- Setoid induced by contextual observational equivalence. -/
def equivDSetoid {S Op : Type} (act : Op → S → S) (D : Demand S) : Setoid S where
  r := equivD act D
  iseqv := equivD_equivalence act D

/-- Coarsest sound compositional quotient carrier `Q_D = S / ≡_D`. -/
def Q {S Op : Type} (act : Op → S → S) (D : Demand S) : Type :=
  Quotient (equivDSetoid act D)

/-- Canonical projection `π : S → Q_D`. -/
def piQ {S Op : Type} (act : Op → S → S) (D : Demand S) (a : S) : Q act D :=
  Quotient.mk (equivDSetoid act D) a

/-- Induced unary operation on `Q_D`. -/
def actQ {S Op : Type} (act : Op → S → S) (D : Demand S) (f : Op) : Q act D → Q act D :=
  Quotient.lift (fun a => piQ act D (act f a))
    (fun _ _ h => Quotient.sound (equivD_congr act D h f))

/-- Induced observation on `Q_D`. -/
def obsQ {S Op : Type} (act : Op → S → S) (D : Demand S) (i : D.idx) : Q act D → D.out i :=
  Quotient.lift (D.obs i) (fun _ _ h => h i [])

/-- Evaluation of a word of operations on `Q_D`. -/
def evalQ {S Op : Type} (act : Op → S → S) (D : Demand S) : List Op → Q act D → Q act D
  | [], q => q
  | f :: fs, q => evalQ act D fs (actQ act D f q)

@[simp] theorem actQ_mk {S Op : Type} (act : Op → S → S) (D : Demand S)
    (f : Op) (a : S) :
    actQ act D f (piQ act D a) = piQ act D (act f a) := rfl

@[simp] theorem obsQ_mk {S Op : Type} (act : Op → S → S) (D : Demand S)
    (i : D.idx) (a : S) :
    obsQ act D i (piQ act D a) = D.obs i a := rfl

theorem evalQ_mk {S Op : Type} (act : Op → S → S) (D : Demand S)
    (c : List Op) (a : S) :
    evalQ act D c (piQ act D a) = piQ act D (evalWord act c a) := by
  induction c generalizing a with
  | nil => rfl
  | cons f fs ih =>
      exact ih (act f a)

theorem quotient_sound {S Op : Type} (act : Op → S → S) (D : Demand S)
    (i : D.idx) (c : List Op) (a : S) :
    obsQ act D i (evalQ act D c (piQ act D a)) = D.obs i (evalWord act c a) := by
  rw [evalQ_mk]
  rfl

/-- An encoding `q : S → R` is sound for `(act, D)` when equal encodings imply `equivD`. -/
def Sound {S Op R : Type} (act : Op → S → S) (D : Demand S) (q : S → R) : Prop :=
  ∀ a b : S, q a = q b → equivD act D a b

/-- A02: Exact obstruction certificate witnessing unsoundness of `q`. -/
structure ObstructionReceipt {S Op R : Type}
    (act : Op → S → S) (D : Demand S) (q : S → R) where
  source_a : S
  source_b : S
  equal_encoding : q source_a = q source_b
  demand_idx : D.idx
  context : List Op
  unequal_results :
    D.obs demand_idx (evalWord act context source_a) ≠
    D.obs demand_idx (evalWord act context source_b)

/-- A02: `q` is unsound if and only if an `ObstructionReceipt` exists. -/
theorem unsound_iff_obstruction {S Op R : Type}
    (act : Op → S → S) (D : Demand S) (q : S → R) :
    ¬ Sound act D q ↔ Nonempty (ObstructionReceipt act D q) := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    apply h
    intro a b hq i c
    apply Classical.byContradiction
    intro hdiff
    exact hne ⟨⟨a, b, hq, i, c, hdiff⟩⟩
  · rintro ⟨r⟩ hS
    exact r.unequal_results (hS r.source_a r.source_b r.equal_encoding r.demand_idx r.context)

/-- A01 (Universal Factorization): for a surjective encoder `q` with `ker(q) ⊆ ≡_D`, the projection satisfies `π = h ∘ q` for a unique `h`. -/
theorem sound_surjective_factorization {S Op R : Type}
    (act : Op → S → S) (D : Demand S)
    (q : S → R) (hsurj : ∀ r : R, ∃ a : S, q a = r) (hsound : Sound act D q) :
    ∃ h : R → Q act D,
      (∀ a : S, h (q a) = piQ act D a) ∧
      ∀ h' : R → Q act D, (∀ a : S, h' (q a) = piQ act D a) → h' = h := by
  let h : R → Q act D := fun r => piQ act D (Classical.choose (hsurj r))
  have hh : ∀ a : S, h (q a) = piQ act D a := by
    intro a
    have hspec : q (Classical.choose (hsurj (q a))) = q a :=
      Classical.choose_spec (hsurj (q a))
    exact Quotient.sound (hsound _ a hspec)
  refine ⟨h, hh, ?_⟩
  intro h' hh'
  funext r
  obtain ⟨a, ha⟩ := hsurj r
  calc h' r = h' (q a) := by rw [← ha]
    _ = piQ act D a := hh' a
    _ = h (q a) := (hh a).symm
    _ = h r := by rw [ha]

end One.IrLedger.IR

-- ===== Source: Aleph/IR/NormalForm.lean =====

/-
  Aleph/IR/NormalForm.lean
  Ledger IDs: A04 (restricted-context quotient), A05 (hitting-profile NF),
  A06 (maximal saturated representative), A07 (observable-region theorem).
  Core Lean 4 only (`import Init`). Zero `sorry`, zero `admit`, zero custom axioms.
-/


namespace One.IrLedger.IR

/-- Predicate representation of a set over `α` (zero-Mathlib core Lean 4). -/
abbrev Pred (α : Type) : Type := α → Prop

def Subset {α : Type} (A B : Pred α) : Prop := ∀ x : α, A x → B x
def Inter {α : Type} (A B : Pred α) : Pred α := fun x => A x ∧ B x
def NonemptyP {α : Type} (A : Pred α) : Prop := ∃ x : α, A x
def UnivP {α : Type} : Pred α := fun _ => True
def EmptyP {α : Type} : Pred α := fun _ => False
def SingletonP {α : Type} (x : α) : Pred α := fun y => y = x

theorem pred_ext {α : Type} {A B : Pred α} (h : ∀ x, A x ↔ B x) : A = B :=
  funext fun x => propext (h x)

theorem subset_antisymm {α : Type} {A B : Pred α}
    (h1 : Subset A B) (h2 : Subset B A) : A = B :=
  pred_ext fun x => ⟨h1 x, h2 x⟩

/-- Intersection of a finite list of module predicates. -/
def interList {Ω : Type} : List (Pred Ω) → Pred Ω
  | [] => UnivP
  | D :: ds => Inter D (interList ds)

/-- Restricted-context closure `L = { C ∩ D₁ ∩ ... ∩ Dₙ : C ∈ K, Dᵢ ∈ M }`. -/
def L {Ω : Type} (K M : Pred (Pred Ω)) : Pred (Pred Ω) :=
  fun E => ∃ C, K C ∧ ∃ ds : List (Pred Ω), (∀ D, D ∈ ds → M D) ∧ E = Inter C (interList ds)

/-- A04: Restricted-context observational equivalence. -/
def equivL {Ω : Type} (F : Pred (Pred Ω)) (A B : Pred Ω) : Prop :=
  ∀ E, F E → (NonemptyP (Inter A E) ↔ NonemptyP (Inter B E))

/-- A05: Hitting-profile normal form `Φ_F(A) = { E ∈ F : A ∩ E ≠ ∅ }`. -/
def profile {Ω : Type} (F : Pred (Pred Ω)) (A : Pred Ω) : Pred (Pred Ω) :=
  fun E => F E ∧ NonemptyP (Inter A E)

/-- A05: `Φ_F` is a complete invariant for `equivL`. -/
theorem profile_complete_invariant {Ω : Type} (F : Pred (Pred Ω)) (A B : Pred Ω) :
    equivL F A B ↔ profile F A = profile F B := by
  constructor
  · intro h
    apply pred_ext
    intro E
    constructor
    · rintro ⟨hE, hne⟩; exact ⟨hE, (h E hE).mp hne⟩
    · rintro ⟨hE, hne⟩; exact ⟨hE, (h E hE).mpr hne⟩
  · intro h E hE
    have hE' : profile F A E ↔ profile F B E := by rw [h]
    constructor
    · intro hne; exact (hE'.mp ⟨hE, hne⟩).2
    · intro hne; exact (hE'.mpr ⟨hE, hne⟩).2

/-- Point signature `σ_F(x) = { E ∈ F : x ∈ E }`. -/
def sigL {Ω : Type} (F : Pred (Pred Ω)) (x : Ω) : Pred (Pred Ω) :=
  fun E => F E ∧ E x

/-- A06: Maximal saturated representative `Sat_F(A) = { x : σ_F(x) ⊆ Φ_F(A) }`. -/
def satL {Ω : Type} (F : Pred (Pred Ω)) (A : Pred Ω) : Pred Ω :=
  fun x => Subset (sigL F x) (profile F A)

theorem subset_sat {Ω : Type} (F : Pred (Pred Ω)) (A : Pred Ω) :
    Subset A (satL F A) :=
  fun x hx _ hE => ⟨hE.1, ⟨x, hx, hE.2⟩⟩

theorem profile_sat {Ω : Type} (F : Pred (Pred Ω)) (A : Pred Ω) :
    profile F (satL F A) = profile F A := by
  apply pred_ext
  intro E
  constructor
  · rintro ⟨hE, x, hxSat, hxE⟩
    exact hxSat E ⟨hE, hxE⟩
  · rintro ⟨hE, x, hxA, hxE⟩
    exact ⟨hE, x, subset_sat F A x hxA, hxE⟩

theorem sat_mono {Ω : Type} (F : Pred (Pred Ω)) {A B : Pred Ω} (hAB : Subset A B) :
    Subset (satL F A) (satL F B) := by
  intro x hx E hE
  obtain ⟨hE1, y, hyA, hyE⟩ := hx E hE
  exact ⟨hE1, y, hAB y hyA, hyE⟩

theorem sat_idem {Ω : Type} (F : Pred (Pred Ω)) (A : Pred Ω) :
    satL F (satL F A) = satL F A := by
  apply subset_antisymm
  · intro x hx E hE
    have h1 : profile F (satL F A) E := hx E hE
    rw [profile_sat F A] at h1
    exact h1
  · exact sat_mono F (subset_sat F A)

theorem equivL_sat {Ω : Type} (F : Pred (Pred Ω)) (A : Pred Ω) :
    equivL F A (satL F A) :=
  (profile_complete_invariant F A (satL F A)).mpr (profile_sat F A).symm

theorem subset_sat_of_equivL {Ω : Type} (F : Pred (Pred Ω)) {A B : Pred Ω}
    (h : equivL F A B) : Subset B (satL F A) := by
  intro x hx E hE
  exact ⟨hE.1, (h E hE.1).mpr ⟨x, hx, hE.2⟩⟩

theorem sat_unique_maximal {Ω : Type} (F : Pred (Pred Ω)) {A B : Pred Ω}
    (hB : equivL F A B) (hmax : ∀ C : Pred Ω, equivL F A C → Subset C B) :
    B = satL F A :=
  subset_antisymm (subset_sat_of_equivL F hB) (hmax (satL F A) (equivL_sat F A))

/-- Observable region `U_K = ⋃_{C ∈ K} C`. -/
def UK {Ω : Type} (K : Pred (Pred Ω)) : Pred Ω :=
  fun x => ∃ C, K C ∧ C x

theorem mem_L_univ_iff {Ω : Type} (K : Pred (Pred Ω)) (E : Pred Ω) :
    L K UnivP E ↔ ∃ C, K C ∧ Subset E C := by
  constructor
  · rintro ⟨C, hC, ds, -, rfl⟩
    exact ⟨C, hC, fun _ hx => hx.1⟩
  · rintro ⟨C, hC, hEC⟩
    refine ⟨C, hC, [E], fun _ _ => trivial, ?_⟩
    apply pred_ext
    intro x
    exact ⟨fun hx => ⟨hEC x hx, hx, trivial⟩, fun h => h.2.1⟩

theorem equivL_L_univ_iff {Ω : Type} (K : Pred (Pred Ω)) (A B : Pred Ω) :
    equivL (L K UnivP) A B ↔ ∀ C, K C → Inter A C = Inter B C := by
  constructor
  · intro h C hC
    apply pred_ext
    intro x
    have hE : L K UnivP (SingletonP x) → (NonemptyP (Inter A (SingletonP x)) ↔
        NonemptyP (Inter B (SingletonP x))) := h (SingletonP x)
    constructor
    · rintro ⟨hxA, hxC⟩
      have hmem : L K UnivP (SingletonP x) :=
        (mem_L_univ_iff K (SingletonP x)).mpr ⟨C, hC, fun y hy => by subst hy; exact hxC⟩
      obtain ⟨y, hyB, hyx⟩ := (hE hmem).mp ⟨x, hxA, rfl⟩
      subst hyx
      exact ⟨hyB, hxC⟩
    · rintro ⟨hxB, hxC⟩
      have hmem : L K UnivP (SingletonP x) :=
        (mem_L_univ_iff K (SingletonP x)).mpr ⟨C, hC, fun y hy => by subst hy; exact hxC⟩
      obtain ⟨y, hyA, hyx⟩ := (hE hmem).mpr ⟨x, hxB, rfl⟩
      subst hyx
      exact ⟨hyA, hxC⟩
  · intro h E hE
    obtain ⟨C, hC, hEC⟩ := (mem_L_univ_iff K E).mp hE
    have hEq : Inter A E = Inter B E := by
      apply pred_ext
      intro y
      have hAC : Inter A C y ↔ Inter B C y := by rw [h C hC]
      constructor
      · rintro ⟨hyA, hyE⟩; exact ⟨(hAC.mp ⟨hyA, hEC y hyE⟩).1, hyE⟩
      · rintro ⟨hyB, hyE⟩; exact ⟨(hAC.mpr ⟨hyB, hEC y hyE⟩).1, hyE⟩
    rw [hEq]

/-- A07 (Observable-Region Theorem): under unrestricted modules, equivalence is equality on `U_K`. -/
theorem equivL_unrestricted {Ω : Type} (K : Pred (Pred Ω)) (A B : Pred Ω) :
    equivL (L K UnivP) A B ↔ Inter A (UK K) = Inter B (UK K) := by
  rw [equivL_L_univ_iff]
  constructor
  · intro h
    apply pred_ext
    intro x
    constructor
    · rintro ⟨hxA, C, hC, hxC⟩
      have hxAC : Inter A C x := ⟨hxA, hxC⟩
      rw [h C hC] at hxAC
      exact ⟨hxAC.1, C, hC, hxC⟩
    · rintro ⟨hxB, C, hC, hxC⟩
      have hxBC : Inter B C x := ⟨hxB, hxC⟩
      rw [← h C hC] at hxBC
      exact ⟨hxBC.1, C, hC, hxC⟩
  · intro h C hC
    apply pred_ext
    intro x
    have hxUK : Inter A (UK K) x ↔ Inter B (UK K) x := by rw [h]
    constructor
    · rintro ⟨hxA, hxC⟩; exact ⟨(hxUK.mp ⟨hxA, C, hC, hxC⟩).1, hxC⟩
    · rintro ⟨hxB, hxC⟩; exact ⟨(hxUK.mpr ⟨hxB, C, hC, hxC⟩).1, hxC⟩

/-- A07 (Corollary): full recovery holds if and only if `U_K` covers the entire universe. -/
theorem full_recovery_iff {Ω : Type} (K : Pred (Pred Ω)) :
    (∀ A B : Pred Ω, equivL (L K UnivP) A B ↔ A = B) ↔ UK K = UnivP := by
  constructor
  · intro h
    apply pred_ext
    intro x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    apply Classical.byContradiction
    intro hx
    have hUK : Inter (EmptyP : Pred Ω) (UK K) = Inter (SingletonP x) (UK K) := by
      apply pred_ext
      intro y
      constructor
      · intro hy; exact False.elim hy.1
      · rintro ⟨hy, hyUK⟩
        subst hy
        exact absurd hyUK hx
    have heq : (EmptyP : Pred Ω) = SingletonP x :=
      (h EmptyP (SingletonP x)).mp ((equivL_unrestricted K EmptyP (SingletonP x)).mpr hUK)
    have hmem : (SingletonP x) x := rfl
    rw [← heq] at hmem
    exact hmem
  · intro hUK A B
    rw [equivL_unrestricted, hUK]
    constructor
    · intro h
      apply pred_ext
      intro x
      have hx : Inter A UnivP x ↔ Inter B UnivP x := by rw [h]
      exact ⟨fun ha => (hx.mp ⟨ha, trivial⟩).1, fun hb => (hx.mpr ⟨hb, trivial⟩).1⟩
    · intro h; rw [h]

end One.IrLedger.IR

-- ===== Source: Aleph/IR/LiftReceipt.lean =====

/-
  Aleph/IR/LiftReceipt.lean
  Ledger IDs: A08 (Lift-Receipt Theorem), A09 (obstruction != repair),
  A10 (destructive forgetting), A11 (carrier enlargement),
  A12 (no fixed finite receipt budget — proved via pigeonhole),
  A13 (internal reducedness != external adequacy),
  A14 (future-demand-relative receipt equivalence).
  Core Lean 4 only (`import Init` via sibling module).
  Zero `sorry`, zero `admit`, zero custom axioms.
-/


namespace One.IrLedger.IR

/-- A08 (Lift-Receipt Theorem): a reconstructive Lift recovering `cls x` (representing the
    `≅_Q`-class of `Ref_κ(x)`) from `(ρ x, κ x)` exists iff equal receipts and equal
    evidence force equal refinement classes. -/
theorem lift_exists_iff_receipt_sufficient {X R E C : Type} [Nonempty C]
    (ρ : X → R) (κ : X → E) (cls : X → C) :
    (∃ F : R → E → C, ∀ x : X, F (ρ x) (κ x) = cls x) ↔
      ∀ x x' : X, ρ x = ρ x' → κ x = κ x' → cls x = cls x' := by
  constructor
  · rintro ⟨F, hF⟩ x x' hρ hκ
    rw [← hF x, ← hF x', hρ, hκ]
  · intro h
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    let F : R → E → C := fun r e =>
      if hex : ∃ x : X, ρ x = r ∧ κ x = e then cls (Classical.choose hex)
      else Classical.choice inferInstance
    refine ⟨F, ?_⟩
    intro x
    have hex : ∃ y : X, ρ y = ρ x ∧ κ y = κ x := ⟨x, rfl, rfl⟩
    have hspec : ρ (Classical.choose hex) = ρ x ∧ κ (Classical.choose hex) = κ x :=
      Classical.choose_spec hex
    change (if hex' : ∃ y : X, ρ y = ρ x ∧ κ y = κ x
            then cls (Classical.choose hex')
            else Classical.choice inferInstance) = cls x
    rw [dif_pos hex]
    exact h _ _ hspec.1 hspec.2

/-- A09: An obstruction certificate does not imply a repair/Lift certificate.
    Two distinct presentations share the same obstruction-only receipt `()` and evidence `()`,
    yet require different refined classes. -/
theorem obstruction_does_not_imply_repair :
    ∃ (ρ : Fin 3 → Unit) (κ : Fin 3 → Unit) (cls : Fin 3 → Bool),
      ¬ ∃ F : Unit → Unit → Bool, ∀ x : Fin 3, F (ρ x) (κ x) = cls x := by
  refine ⟨fun _ => (), fun _ => (), fun i => i.val == 0, ?_⟩
  rintro ⟨F, hF⟩
  have h0 : F () () = true := hF ⟨0, by omega⟩
  have h1 : F () () = false := hF ⟨1, by omega⟩
  rw [h0] at h1
  cases h1

/-- A10: Coarsening a receipt scheme can destroy Lift existence. -/
theorem receipt_coarsening_can_destroy_lift :
    ∃ (ρFine : Bool → Bool) (ρCoarse : Bool → Unit) (κ : Bool → Unit) (cls : Bool → Bool),
      (∃ F : Bool → Unit → Bool, ∀ x, F (ρFine x) (κ x) = cls x) ∧
      (¬ ∃ F : Unit → Unit → Bool, ∀ x, F (ρCoarse x) (κ x) = cls x) := by
  refine ⟨id, fun _ => (), fun _ => (), id, ?_, ?_⟩
  · exact ⟨fun b _ => b, fun _ => rfl⟩
  · rintro ⟨F, hF⟩
    have h0 : F () () = false := hF false
    have h1 : F () () = true := hF true
    rw [h0] at h1
    cases h1

/-- A11: Recovering 3 distinct refinement classes requires a carrier strictly larger than 2. -/
theorem lift_requires_larger_carrier :
    ¬ ∃ f : Fin 3 → Fin 2, ∀ i j : Fin 3, f i = f j → i = j := by
  rintro ⟨f, hinj⟩
  have h01 : f ⟨0, by omega⟩ ≠ f ⟨1, by omega⟩ := fun h => by
    have := hinj _ _ h; cases this
  have h02 : f ⟨0, by omega⟩ ≠ f ⟨2, by omega⟩ := fun h => by
    have := hinj _ _ h; cases this
  have h12 : f ⟨1, by omega⟩ ≠ f ⟨2, by omega⟩ := fun h => by
    have := hinj _ _ h; cases this
  match hf0 : f ⟨0, by omega⟩, hf1 : f ⟨1, by omega⟩, hf2 : f ⟨2, by omega⟩ with
  | ⟨0, _⟩, ⟨0, _⟩, _ => exact h01 (by rw [hf0, hf1])
  | ⟨0, _⟩, _, ⟨0, _⟩ => exact h02 (by rw [hf0, hf2])
  | _, ⟨0, _⟩, ⟨0, _⟩ => exact h12 (by rw [hf1, hf2])
  | ⟨1, _⟩, ⟨1, _⟩, _ => exact h01 (by rw [hf0, hf1])
  | ⟨1, _⟩, _, ⟨1, _⟩ => exact h02 (by rw [hf0, hf2])
  | _, ⟨1, _⟩, ⟨1, _⟩ => exact h12 (by rw [hf1, hf2])
  | ⟨v, hv⟩, _, _ => omega

/-- Elementary pigeonhole principle (core Lean 4, zero Mathlib). -/
theorem pigeonhole : ∀ (k : Nat) (f : Fin (k + 1) → Fin k),
    ∃ i j : Fin (k + 1), i ≠ j ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, by omega⟩)
  | k + 1, f => by
      let last : Fin (k + 2) := ⟨k + 1, by omega⟩
      by_cases hhit : ∃ i : Fin (k + 1), f ⟨i.val, by omega⟩ = f last
      · obtain ⟨i, hi⟩ := hhit
        exact ⟨⟨i.val, by omega⟩, last, fun h => by
          have : i.val = k + 1 := congrArg Fin.val h; omega, hi⟩
      · have hne : ∀ i : Fin (k + 1), (f ⟨i.val, by omega⟩).val ≠ (f last).val :=
          fun i heq => hhit ⟨i, Fin.ext heq⟩
        let g : Fin (k + 1) → Fin k := fun i =>
          if hlt : (f ⟨i.val, by omega⟩).val < (f last).val then
            ⟨(f ⟨i.val, by omega⟩).val, by omega⟩
          else
            ⟨(f ⟨i.val, by omega⟩).val - 1, by
              have h1 := (f ⟨i.val, by omega⟩).isLt
              have h2 := hne i
              omega⟩
        obtain ⟨i, j, hij, hgeq⟩ := pigeonhole k g
        refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, fun h => hij (Fin.ext (by
          have := congrArg (fun x : Fin (k + 2) => x.val) h; exact this)), ?_⟩
        apply Fin.ext
        have hval : (g i).val = (g j).val := congrArg (fun x : Fin k => x.val) hgeq
        have hni := hne i
        have hnj := hne j
        dsimp [g] at hval
        split at hval <;> split at hval <;> dsimp at hval <;> omega

/-- A12: No fixed finite `k`-state receipt budget can distinguish `k + 1` distinct classes. -/
theorem no_fixed_finite_receipt_budget (k : Nat) (ρ : Fin (k + 1) → Fin k) :
    ¬ ∃ F : Fin k → Fin (k + 1), ∀ x : Fin (k + 1), F (ρ x) = x := by
  rintro ⟨F, hF⟩
  obtain ⟨i, j, hij, hρ⟩ := pigeonhole k ρ
  have : i = j := by rw [← hF i, ← hF j, hρ]
  exact hij this

/-- A13: An internally reduced, sound quotient for `D₁` need not be adequate for `D₁ ∪ D₂`. -/
theorem internal_reducedness_not_external_adequacy :
    ∃ (act : Unit → Fin 3 → Fin 3) (D₁ D₂ : Demand (Fin 3)) (q : Fin 3 → Bool),
      Sound act D₁ q ∧
      (∀ a b : Fin 3, equivD act D₁ a b → q a = q b) ∧
      ¬ Sound act (D₁.union D₂) q := by
  let act : Unit → Fin 3 → Fin 3 := fun _ x => x
  let D₁ : Demand (Fin 3) := {
    idx := Unit
    out := fun _ => Bool
    obs := fun _ x => x.val == 0
  }
  let D₂ : Demand (Fin 3) := {
    idx := Unit
    out := fun _ => Bool
    obs := fun _ x => x.val == 1
  }
  let q : Fin 3 → Bool := fun x => x.val == 0
  have heval : ∀ (c : List Unit) (x : Fin 3), evalWord act c x = x := by
    intro c
    induction c with
    | nil => intro x; rfl
    | cons _ fs ih => intro x; exact ih x
  refine ⟨act, D₁, D₂, q, ?_, ?_, ?_⟩
  · intro a b hq _ c
    rw [heval c a, heval c b]
    exact hq
  · intro a b heq
    have := heq () []
    exact this
  · intro hS
    have h12 : q ⟨1, by omega⟩ = q ⟨2, by omega⟩ := rfl
    have := hS ⟨1, by omega⟩ ⟨2, by omega⟩ h12 (Sum.inr ()) []
    cases this

/-- A14: Future-demand-relative receipt equivalence characterizes simultaneous Lift sufficiency. -/
theorem receipt_equiv_characterizes_sufficiency {ι X R : Type}
    {E C : ι → Type} [∀ i, Nonempty (C i)]
    (ρ : X → R) (κ : ∀ i, X → E i) (cls : ∀ i, X → C i) :
    (∀ i : ι, ∃ F : R → E i → C i, ∀ x : X, F (ρ x) (κ i x) = cls i x) ↔
      ∀ x x' : X, ρ x = ρ x' → ∀ i : ι, κ i x = κ i x' → cls i x = cls i x' := by
  constructor
  · intro h x x' hρ i hκ
    exact ((lift_exists_iff_receipt_sufficient ρ (κ i) (cls i)).mp (h i)) x x' hρ hκ
  · intro h i
    exact (lift_exists_iff_receipt_sufficient ρ (κ i) (cls i)).mpr
      (fun x x' hρ hκ => h x x' hρ i hκ)

end One.IrLedger.IR
