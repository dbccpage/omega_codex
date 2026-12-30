import Init

/-!
A specification lemma for the Anomalon foundation review.
The host supplies cases, observations, acceptable answers, and the relation
between them. A case can carry a local element and its possible alignment.
Output is required only on realized observations. AuthorityEffect: None.
-/
namespace AnomalonReview

variable {X R Y : Type}

def Real (view : X → R) := {r : R // ∃ x, view x = r}

def Uniform (view : X → R) (ok : X → Y → Prop) : Prop :=
  ∃ d : Real view → Y, ∀ x, ok x (d ⟨view x, x, rfl⟩)

def Common (view : X → R) (ok : X → Y → Prop) : Prop :=
  ∀ r : Real view, ∃ a, ∀ x, view x = r.val → ok x a

theorem common_of_uniform {v : X → R} {ok : X → Y → Prop}
    (h : Uniform v ok) : Common v ok := by
  obtain ⟨d, hd⟩ := h
  intro r
  refine ⟨d r, ?_⟩
  intro x he
  have same : (⟨v x, x, rfl⟩ : Real v) = r := Subtype.ext he
  exact same ▸ hd x

-- The reverse implication uses a choice of common answers, not an implementation.
theorem uniform_iff_common (v : X → R) (ok : X → Y → Prop) :
    Uniform v ok ↔ Common v ok := by
  refine ⟨common_of_uniform, fun h => ?_⟩
  exact ⟨fun r => Classical.choose (h r), fun x =>
    Classical.choose_spec (h ⟨v x, x, rfl⟩) x rfl⟩

-- A tag that is available at decoding time may distinguish otherwise equal reports.
variable {B T : Type}
def Conflict (p : B → X → R) (q : B → X → Y) (b c : B) : Prop :=
  ∃ x y, p b x = p c y ∧ q b x ≠ q c y

def Tagged (p : B → X → R) (tag : B → T) (z : B × X) :=
  (tag z.1, p z.1 z.2)

-- Includes self-conflicts b = c, which no alignment tag can fix.
theorem tagged_iff (p : B → X → R) (q : B → X → Y) (tag : B → T) :
    Uniform (Tagged p tag) (fun z a => q z.1 z.2 = a) ↔
    ∀ b c, Conflict p q b c → tag b ≠ tag c := by
  rw [uniform_iff_common]
  constructor
  · intro h b c bad e
    obtain ⟨x,y,ep,ne⟩ := bad
    obtain ⟨a,ha⟩ := h ⟨Tagged p tag (b,x), (b,x), rfl⟩
    have he : Tagged p tag (c,y) = Tagged p tag (b,x) :=
      Prod.ext e.symm ep.symm
    exact ne ((ha (b,x) rfl).trans (ha (c,y) he).symm)
  · intro sep r
    obtain ⟨⟨b,x⟩,hx⟩ := r.property
    refine ⟨q b x, ?_⟩
    rintro ⟨c,y⟩ hy
    have he := hy.trans hx.symm
    exact Classical.byContradiction fun ne =>
      sep c b ⟨y,x,congrArg Prod.snd he,ne⟩ (congrArg Prod.fst he)

-- Every pair of cases has a common answer. All three together have none.
abbrev different (i a : Fin 3) := i ≠ a
theorem pairwise : ∀ i j : Fin 3, ∃ a, different i a ∧ different j a := by
  decide
theorem no_uniform : ¬ Uniform (fun _ : Fin 3 => ()) different := by
  intro h
  obtain ⟨a, ha⟩ := common_of_uniform h ⟨(),0,rfl⟩
  exact ha a rfl rfl

-- Before any outcome is visible, an action must be chosen from the report.
-- Both hidden modes can finish, but a blind deterministic policy cannot.
theorem each_mode : ∀ b : Bool, ∃ a : Bool, a = b := fun b => ⟨b,rfl⟩
theorem no_blind_move : ¬ ∃ act : Unit → Bool, ∀ b : Bool, act () = b := by
  rintro ⟨act,h⟩
  exact Bool.noConfusion ((h false).symm.trans (h true))

#print axioms common_of_uniform
#print axioms uniform_iff_common
#print axioms tagged_iff
#print axioms pairwise
#print axioms no_uniform
#print axioms each_mode
#print axioms no_blind_move
end AnomalonReview

namespace AnomalonReview

-- A common syntactic pattern can suggest a proof obligation. The argument
-- using it is reusable wherever a local witness can be supplied. The witness
-- is enough, not needed: `ReusablePreconditions.zeroLeft_strict` gives an
-- involution that breaks `ZeroLeft` and still meets the conclusion of `twice`.
def ZeroLeft (op : Nat → Nat → Nat) := ∀ n, op 0 n = n

theorem add_ok : ZeroLeft Nat.add := Nat.zero_add
theorem max_ok : ZeroLeft Nat.max := Nat.zero_max
theorem mul_fails : ¬ ZeroLeft Nat.mul := fun h => Nat.noConfusion (h 1)

theorem twice (op : Nat → Nat → Nat) (h : ZeroLeft op) (n : Nat) :
    op 0 (op 0 n) = n := (h (op 0 n)).trans (h n)

example (n : Nat) : Nat.add 0 (Nat.add 0 n) = n := twice Nat.add add_ok n
example (n : Nat) : Nat.max 0 (Nat.max 0 n) = n := twice Nat.max max_ok n
#print axioms add_ok
#print axioms max_ok
#print axioms mul_fails
#print axioms twice
end AnomalonReview
