set_option autoImplicit false

namespace CatalogProjection

structure Span (α : Type) where
  left : α
  middle : α
  right : α

def restrict {α : Type} (s : Span α) : (α × α) × (α × α) :=
  ((s.left, s.middle), (s.middle, s.right))

theorem glue_iff {α : Type} (u v w z : α) :
    (∃ s : Span α, restrict s = ((u, v), (w, z))) ↔ v = w := by
  constructor
  · intro ⟨s, h⟩
    have left := congrArg (fun p : (α × α) × (α × α) => p.1.2) h
    have right := congrArg (fun p : (α × α) × (α × α) => p.2.1) h
    exact left.symm.trans right
  · rintro rfl
    exact ⟨⟨u, v, z⟩, rfl⟩

theorem unique_gluing {α : Type} (s t : Span α) (h : restrict s = restrict t) : s = t :=
  congrArg (fun p : (α × α) × (α × α) => Span.mk p.1.1 p.1.2 p.2.2) h

inductive Vertex where
  | a | b | c
  deriving DecidableEq

def rename {α : Type} (s : Span α) : Vertex → α
  | .a => s.left
  | .b => s.middle
  | .c => s.right

theorem preserves_all_names_iff {α : Type} (s : Span α)
    (ab : s.left ≠ s.middle) (bc : s.middle ≠ s.right) :
    (∀ x y, rename s x = rename s y → x = y) ↔ s.left ≠ s.right := by
  constructor
  · intro hinj h
    exact Vertex.noConfusion (hinj .a .c h)
  · intro ac x y h
    cases x <;> cases y <;> first
      | rfl
      | exact False.elim (ab h)
      | exact False.elim (ab h.symm)
      | exact False.elim (bc h)
      | exact False.elim (bc h.symm)
      | exact False.elim (ac h)
      | exact False.elim (ac h.symm)

def throughPath := [Vertex.a, .b, .c]
def returnPath := [Vertex.a, .b, .a]

theorem history_collision :
    throughPath ≠ returnPath ∧
    throughPath.map (rename ⟨false, true, false⟩) =
      returnPath.map (rename ⟨false, true, false⟩) := by decide

-- At gain 1 + excess the nonnegative-integer queue never reaches the negative clamp.
def queue (start arrivals excess repairs : Nat) : Nat → Nat
  | 0 => start
  | t + 1 => queue start arrivals excess repairs t + (arrivals + excess * repairs)

theorem queue_formula (start arrivals excess repairs t : Nat) :
    queue start arrivals excess repairs t = start + t * (arrivals + excess * repairs) := by
  induction t with
  | zero => simp [queue]
  | succ t ih => simp [queue, ih, Nat.succ_mul, Nat.add_assoc]

theorem bounded_iff (start arrivals excess repairs : Nat) :
    (∃ cap, ∀ t, queue start arrivals excess repairs t ≤ cap) ↔
      arrivals + excess * repairs = 0 := by
  constructor
  · intro ⟨cap, h⟩
    cases hd : arrivals + excess * repairs with
    | zero => rfl
    | succ d =>
      have lim := h (cap + 1)
      rw [queue_formula, hd, Nat.mul_succ] at lim
      omega
  · intro hd
    exact ⟨start, fun t => by simp [queue_formula, hd]⟩

-- Decidable tasks on the target give decidable tasks on the source by precomposition,
-- provided 'can' is closed under this particular encoding and respects the pointwise equivalence.
theorem reduction_direction {A B : Type} (encode : A → B) (H : A → Prop) (P : B → Prop)
    (canA : (A → Prop) → Prop) (canB : (B → Prop) → Prop)
    (faithful : ∀ x, H x ↔ P (encode x))
    (pullback : ∀ Q, canB Q → canA (fun x => Q (encode x)))
    (transport : ∀ S T, (∀ x, S x ↔ T x) → canA S → canA T)
    (hard : ¬ canA H) : ¬ canB P :=
  fun dec => hard (transport _ H (fun x => (faithful x).symm) (pullback P dec))

end CatalogProjection
