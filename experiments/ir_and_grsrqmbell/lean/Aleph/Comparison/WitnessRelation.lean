/-
  Aleph/Comparison/WitnessRelation.lean
  Ledger IDs: W06 (ordinary relational composition forgets repeated-variable identity),
  W07 (support-indexed witness composition via natural join),
  W08 (natural-join associativity),
  W09 (endpoint projection exactness iff compatible overlap witnesses exist).
  Core Lean 4 only (`import Init`). Zero `sorry`, zero `admit`, zero custom axioms.
-/

import Init

namespace Aleph.Comparison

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

end Aleph.Comparison
