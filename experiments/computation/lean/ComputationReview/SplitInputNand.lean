import Init

/- Finite reconstruction of the protocol definition on page 1 of the Cogentic
   log-rank paper. The two players have one bit each. A successful leaf reached
   on a Boolean task must carry its Boolean output. AuthorityEffect None. -/
namespace SplitInputNand

abbrev Table := Bool → Bool → Bool

def nand (x y : Bool) : Bool := !(x && y)

-- At depth at most one, each successful leaf answer is a function of the
-- sender's input alone. Conversely the sender can send that very answer.
def PublicAtMostOne (f : Table) : Prop :=
  (∃ g : Bool → Bool, ∀ x y, f x y = g x) ∨
  (∃ g : Bool → Bool, ∀ x y, f x y = g y)

theorem nand_requires_two_public : ¬ PublicAtMostOne nand := by
  intro h
  rcases h with ⟨g, hg⟩ | ⟨g, hg⟩
  · have bad : true = false := (hg true false).trans (hg true true).symm
    cases bad
  · have bad : true = false := (hg false true).trans (hg true true).symm
    cases bad

-- Alice sends a first bit. At the corresponding node Bob sends a bit.
-- The common leaf label can inspect exactly the two transmitted bits.
def publicRun (send : Bool → Bool) (reply label : Table) : Table :=
  fun x y => let a := send x; label a (reply a y)

theorem two_public_suffice (f : Table) :
    ∃ send reply label, ∀ x y, publicRun send reply label x y = f x y :=
  ⟨id, f, fun _ b => b, fun _ _ => rfl⟩

theorem nand_requires_message_at_bob :
    ¬ ∃ g : Bool → Bool, ∀ x y, nand x y = g y :=
  fun h => nand_requires_two_public (Or.inr h)

-- Bob keeps his own input when computing his private answer.
theorem one_to_bob_suffices (f : Table) :
    ∃ (send : Bool → Bool) (answer : Table), ∀ x y, answer (send x) y = f x y :=
  ⟨id, f, fun _ _ => rfl⟩

-- The index bounds the worst-case number of messages, and a leaf may stop early.
inductive Tree : Nat → Type where
  | leaf {d : Nat} (label : Bool) : Tree d
  | alice {d : Nat} (ask : Bool → Bool) (lo hi : Tree d) : Tree (d + 1)
  | bob {d : Nat} (ask : Bool → Bool) (lo hi : Tree d) : Tree (d + 1)

def Tree.eval {d : Nat} (t : Tree d) (x y : Bool) : Bool :=
  match t with
  | .leaf b => b
  | .alice q lo hi => if q x then hi.eval x y else lo.eval x y
  | .bob q lo hi => if q y then hi.eval x y else lo.eval x y

private theorem zero_constant (t : Tree 0) : ∃ b, ∀ x y, t.eval x y = b := by
  cases t with
  | leaf b => exact ⟨b, fun _ _ => rfl⟩

theorem shallow_shape (t : Tree 1) : PublicAtMostOne t.eval := by
  cases t with
  | leaf b => exact Or.inl ⟨fun _ => b, fun _ _ => rfl⟩
  | alice q lo hi =>
    obtain ⟨l, hl⟩ := zero_constant lo
    obtain ⟨r, hr⟩ := zero_constant hi
    exact Or.inl ⟨fun x => if q x then r else l, fun x y => by simp [Tree.eval, hl, hr]⟩
  | bob q lo hi =>
    obtain ⟨l, hl⟩ := zero_constant lo
    obtain ⟨r, hr⟩ := zero_constant hi
    exact Or.inr ⟨fun y => if q y then r else l, fun x y => by simp [Tree.eval, hl, hr]⟩

theorem no_depth_one_tree : ¬ ∃ t : Tree 1, ∀ x y, t.eval x y = nand x y := by
  rintro ⟨t, ht⟩
  obtain ⟨g, hg⟩ | ⟨g, hg⟩ := shallow_shape t
  · exact nand_requires_two_public (Or.inl ⟨g, fun x y => (ht x y).symm.trans (hg x y)⟩)
  · exact nand_requires_two_public (Or.inr ⟨g, fun x y => (ht x y).symm.trans (hg x y)⟩)

theorem depth_two_tree (f : Table) : ∃ t : Tree 2, ∀ x y, t.eval x y = f x y := by
  refine ⟨.alice id (.bob (f false) (.leaf false) (.leaf true))
      (.bob (f true) (.leaf false) (.leaf true)), ?_⟩
  intro x y
  cases x <;> simp [Tree.eval]

#print axioms shallow_shape
#print axioms no_depth_one_tree
#print axioms depth_two_tree

#print axioms nand_requires_two_public
#print axioms two_public_suffice
#print axioms nand_requires_message_at_bob
#print axioms one_to_bob_suffices

end SplitInputNand
