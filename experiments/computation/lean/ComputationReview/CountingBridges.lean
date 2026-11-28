import Init

/- Local counting examples for CMP-018, CMP-028 and CMP-029. The circuit
   comparison uses the Boolean evaluation obstruction described in section 2.5
   of Claude (Anthropic), VP ≠ VNP over every field. The clause example tests
   the width-four output described by Omega Codex DER-193 against the input
   convention of MainResults.IsKCNF in Claude (Anthropic)'s 3-SAT package. -/
namespace CountingBridges

def countBit (p : Bool → Bool) : Nat := (p false).toNat + (p true).toNat

def fourClause (a b c d : Bool) : Bool := a || b || c || d

def ordinarySplit (a b c d z : Bool) : Bool :=
  (a || b || z) && (!z || c || d)

def forcedSplit (a b c d z : Bool) : Bool :=
  (!a || z) && (!b || z) && (a || b || !z) && (z || c || d)

theorem ordinary_can_double :
    fourClause true false true false = true ∧
    countBit (ordinarySplit true false true false) = 2 := by decide

theorem forced_characterization (a b c d z : Bool) :
    forcedSplit a b c d z = true ↔ z = (a || b) ∧ fourClause a b c d = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases z <;> decide

theorem forced_count (a b c d : Bool) :
    countBit (forcedSplit a b c d) = (fourClause a b c d).toNat := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

-- The four truth values of each original clause on one old assignment.
abbrev Row := Bool × Bool × Bool × Bool

def rowValue (r : Row) := fourClause r.1 r.2.1 r.2.2.1 r.2.2.2
def auxValue (r : Row) := r.1 || r.2.1

-- Each list position names its own fresh variable. Mismatched lengths fail.
def acceptsAux : List Row → List Bool → Prop
  | [], [] => True
  | r :: rs, z :: zs => forcedSplit r.1 r.2.1 r.2.2.1 r.2.2.2 z = true ∧ acceptsAux rs zs
  | _, _ => False

theorem forced_list (rows : List Row) (aux : List Bool) :
    acceptsAux rows aux ↔ aux = rows.map auxValue ∧ rows.all rowValue = true := by
  induction rows generalizing aux with
  | nil => cases aux <;> simp [acceptsAux]
  | cons r rs ih =>
    cases aux with
    | nil => simp [acceptsAux]
    | cons z zs =>
      simp only [acceptsAux, forced_characterization, ih, List.map_cons, List.cons.injEq,
                 List.all_cons, Bool.and_eq_true]
      exact ⟨fun ⟨⟨hz, hr⟩, hzs, hrs⟩ => ⟨⟨hz, hzs⟩, hr, hrs⟩,
             fun ⟨⟨hz, hzs⟩, hr, hrs⟩ => ⟨⟨hz, hr⟩, hzs, hrs⟩⟩

#print axioms forced_list

-- Coefficient triples (constant, linear, quadratic) over the two-element field.
structure Quadratic where
  constant : Bool
  linear : Bool
  quadratic : Bool
  deriving DecidableEq

def Quadratic.eval (p : Quadratic) (x : Bool) : Bool :=
  p.constant ^^ (p.linear && x) ^^ (p.quadratic && x && x)

theorem zero_table_iff (p : Quadratic) :
    (∀ x : Bool, p.eval x = false) ↔
        p = ⟨false, false, false⟩ ∨ p = ⟨false, true, true⟩ := by
  obtain ⟨a,b,c⟩ := p
  cases a <;> cases b <;> cases c <;> decide

theorem two_witnesses_cancel :
    countBit (fun _ => true) = 2 ∧ (true ^^ true) = false := by decide

#print axioms ordinary_can_double
#print axioms forced_characterization
#print axioms forced_count
#print axioms zero_table_iff
#print axioms two_witnesses_cancel

end CountingBridges
