namespace ComputationReview.SymmetricGates

abbrev Gate := Bool → Bool → Bool
def Commutes (g : Gate) : Prop := ∀ a b, g (!a) (!b) = !(g a b)

def signed (flip x : Bool) := if flip then !x else x
def pick (left flip a b : Bool) := signed flip (if left then a else b)

/-- Two entries determine the table because the other two are their complements. -/
theorem binary_classification (g : Gate) :
    Commutes g ↔ ∃ left flip, ∀ a b, g a b = pick left flip a b := by
  constructor
  · intro h
    have h10 := h false true
    have h11 := h false false
    refine ⟨g false false == g false true, g false false, ?_⟩
    intro a b
    cases f : g false false <;> cases t : g false true <;>
      cases a <;> cases b <;> simp_all [pick, signed, Commutes]
  · rintro ⟨left, flip, h⟩ a b
    rw [h, h]
    cases left <;> cases flip <;> cases a <;> cases b <;> rfl

inductive Term (ι : Type) where
  | input (i : ι)
  | node (g : Gate) (law : Commutes g) (left right : Term ι)

def eval {ι : Type} (env : ι → Bool) : Term ι → Bool
  | .input i => env i
  | .node g _ l r => g (eval env l) (eval env r)

theorem signed_signed (a b x : Bool) : signed a (signed b x) = signed (xor a b) x := by
  cases a <;> cases b <;> cases x <;> rfl

theorem term_reads_one {ι : Type} (t : Term ι) :
    ∃ i flip, ∀ env, eval env t = signed flip (env i) := by
  induction t with
  | input i => exact ⟨i, false, fun _ => rfl⟩
  | node g law l r left right =>
    obtain ⟨which, flip, table⟩ := (binary_classification g).mp law
    cases which with
    | false =>
      obtain ⟨i, k, h⟩ := right
      exact ⟨i, xor flip k, fun env => by simp only [eval, table, pick, Bool.false_eq_true,
        if_false, h, signed_signed]⟩
    | true =>
      obtain ⟨i, k, h⟩ := left
      exact ⟨i, xor flip k, fun env => by simp only [eval, table, pick, if_true, h, signed_signed]⟩

/-- The reference names which endpoint is read as false. -/
def readAt (ref bit : Bool) := xor ref bit

def liftGate (g : Gate) (ref a b : Bool) :=
  readAt ref (g (readAt ref a) (readAt ref b))

theorem lift_spec (g : Gate) (ref a b : Bool) :
    readAt ref (liftGate g ref a b) = g (readAt ref a) (readAt ref b) := by
  cases ref <;> cases a <;> cases b <;> simp [readAt, liftGate]

theorem lift_commutes (g : Gate) (r a b : Bool) :
    liftGate g (!r) (!a) (!b) = !(liftGate g r a b) := by
  cases r <;> cases a <;> cases b <;> simp [readAt, liftGate]

theorem lift_unique (g : Gate) (op : Bool → Gate)
    (around : ∀ r a b, op (!r) (!a) (!b) = !(op r a b))
    (root : ∀ a b, op false a b = g a b) (r a b : Bool) :
    op r a b = liftGate g r a b := by
  cases r with
  | false => simpa [readAt, liftGate] using root a b
  | true => simpa [readAt, liftGate, root] using around false (!a) (!b)

def nand (a b : Bool) := !(a && b)

theorem nand_fails_exchange : ¬ Commutes nand := by
  intro h
  exact Bool.noConfusion (h false true)

theorem relative_nand_reads_three :
    liftGate nand false false true ≠ liftGate nand true false true ∧
    liftGate nand false false true ≠ liftGate nand false true true ∧
    liftGate nand false true false ≠ liftGate nand false true true := by decide

/-- Eliminate one internal bit shared by two not-all-equal constraints. -/
def fitsPair (a b x : Bool) := (a != b) || (b != x)
def hasInterior (a b c d : Bool) :=
  (fitsPair a b false && fitsPair c d false) || (fitsPair a b true && fitsPair c d true)

/-- All four triples of 0011 occur in allowed words, although 0011 is excluded. -/
theorem no_three_port_checks (p q s t : Bool → Bool → Bool → Prop) :
    ¬ (∀ a b c d, hasInterior a b c d = true ↔
      p b c d ∧ q a c d ∧ s a b d ∧ t a b c) := by
  intro h
  have hp := ((h true false true true).mp (by decide)).1
  have hq := ((h false true true true).mp (by decide)).2.1
  have hs := ((h false false false true).mp (by decide)).2.2.1
  have ht := ((h false false true false).mp (by decide)).2.2.2
  exact Bool.noConfusion ((h false false true true).mpr ⟨hp, hq, hs, ht⟩)

end ComputationReview.SymmetricGates
