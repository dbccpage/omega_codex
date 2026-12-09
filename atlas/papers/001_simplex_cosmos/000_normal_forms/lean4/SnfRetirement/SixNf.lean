import Std

/-!
Semantic foundation for OWE-7005 (6nf.trivial_jd_characterization).
Finite headings, typed column domains, set-valued relations, and an explicit
predicate of legal bodies. No FD chase or Rust correspondence is asserted.
-/
namespace SnfRetirement.SixNf

universe u

abbrev Row (n : Nat) (Value : Fin n → Type u) := (a : Fin n) → Value a
abbrev Relation (n : Nat) (Value : Fin n → Type u) := Row n Value → Prop
abbrev Component (n : Nat) := Fin n → Prop

/-- A candidate row has an actual relation row agreeing on this component. -/
def Projects {n : Nat} {Value : Fin n → Type u}
    (r : Relation n Value) (c : Component n) (t : Row n Value) : Prop :=
  ∃ s, r s ∧ ∀ a, c a → s a = t a

/-- Membership in the join of all supplied projections. -/
def Reconstruct {n k : Nat} {Value : Fin n → Type u}
    (r : Relation n Value) (components : Fin k → Component n) (t : Row n Value) : Prop :=
  ∀ i, Projects r (components i) t

def Covers {n k : Nat} (components : Fin k → Component n) : Prop :=
  ∀ a, ∃ i, components i a

def Trivial {n k : Nat} (components : Fin k → Component n) : Prop :=
  ∃ i, ∀ a, components i a

def Proper {n k : Nat} (components : Fin k → Component n) : Prop :=
  ∀ i, ∃ a, ¬ components i a

/-- A JD is lossless on every body allowed by the supplied relvar terms. -/
def Holds {n k : Nat} {Value : Fin n → Type u}
    (legal : Relation n Value → Prop) (components : Fin k → Component n) : Prop :=
  ∀ r, legal r → ∀ t, Reconstruct r components t → r t

/-- Semantic irreducibility: no proper covering decomposition of at least two parts
is lossless on the legal bodies. This definition contains no syntactic FD test. -/
def SixNF {n : Nat} {Value : Fin n → Type u} (legal : Relation n Value → Prop) : Prop :=
  ∀ k, 2 ≤ k → ∀ components : Fin k → Component n,
    Covers components → Proper components → ¬ Holds legal components

/-- Projection and join never lose a row of the original relation. -/
theorem row_reconstructs {n k : Nat} {Value : Fin n → Type u}
    {r : Relation n Value} (components : Fin k → Component n) {t : Row n Value}
    (ht : r t) : Reconstruct r components t := by
  intro i
  exact ⟨t, ht, fun _ _ => rfl⟩

/-- The always-valid forward inclusion makes Holds exactly project/join equality. -/
theorem holds_iff_lossless {n k : Nat} {Value : Fin n → Type u}
    (legal : Relation n Value → Prop) (components : Fin k → Component n) :
    Holds legal components ↔
      ∀ r, legal r → ∀ t, r t ↔ Reconstruct r components t := by
  constructor
  · intro h r hr t
    exact ⟨row_reconstructs components, h r hr t⟩
  · intro h r hr t ht
    exact (h r hr t).mpr ht

/-- A trivial covering component cannot introduce a spurious row. -/
theorem trivial_holds {n k : Nat} {Value : Fin n → Type u}
    (legal : Relation n Value → Prop) {components : Fin k → Component n}
    (h : Trivial components) : Holds legal components := by
  obtain ⟨i, hi⟩ := h
  intro r _ t ht
  obtain ⟨s, hs, heq⟩ := ht i
  have : s = t := funext (fun a => heq a (hi a))
  exact this ▸ hs

/-- The contract characterization, with JD satisfaction quantified over legal bodies. -/
theorem trivial_jd_characterization {n : Nat} {Value : Fin n → Type u}
    (legal : Relation n Value → Prop) :
    SixNF legal ↔
      ∀ k, 2 ≤ k → ∀ components : Fin k → Component n,
        Covers components → Holds legal components → Trivial components := by
  classical
  constructor
  · intro h k hk components hc hj
    apply Classical.byContradiction
    intro hn
    have hp : Proper components := by
      intro i
      apply Classical.byContradiction
      intro hi
      apply hn
      refine ⟨i, ?_⟩
      intro a
      apply Classical.byContradiction
      intro ha
      exact hi ⟨a, ha⟩
    exact h k hk components hc hp hj
  · intro h k hk components hc hp hj
    obtain ⟨i, hi⟩ := h k hk components hc hj
    obtain ⟨a, ha⟩ := hp i
    exact ha (hi a)

/-- One component per attribute, omitting just that attribute. -/
def maximalProper (n : Nat) (i : Fin n) : Component n := fun a => a ≠ i

theorem maximalProper_proper (n : Nat) : Proper (maximalProper n) := by
  intro i
  exact ⟨i, fun h => h rfl⟩

theorem maximalProper_covers {n : Nat} (hn : 2 ≤ n) :
    Covers (maximalProper n) := by
  let zero : Fin n := ⟨0, by omega⟩
  let one : Fin n := ⟨1, by omega⟩
  intro a
  by_cases ha : a = zero
  · refine ⟨one, ?_⟩
    intro heq
    have hval := congrArg Fin.val (ha.symm.trans heq)
    change 0 = 1 at hval
    omega
  · exact ⟨zero, ha⟩

/-- Every proper component is contained in a maximal proper component. Therefore
the maximal-projection join is contained in any proper-component join. -/
theorem maximal_reconstruction_refines {n k : Nat} {Value : Fin n → Type u}
    {r : Relation n Value} {components : Fin k → Component n}
    (hp : Proper components) {t : Row n Value}
    (ht : Reconstruct r (maximalProper n) t) : Reconstruct r components t := by
  intro i
  obtain ⟨a, ha⟩ := hp i
  obtain ⟨s, hs, hagree⟩ := ht a
  refine ⟨s, hs, ?_⟩
  intro b hb
  apply hagree b
  intro heq
  subst b
  exact ha hb

theorem maximal_holds_of_proper_holds {n k : Nat} {Value : Fin n → Type u}
    {legal : Relation n Value → Prop} {components : Fin k → Component n}
    (hp : Proper components) (hj : Holds legal components) :
    Holds legal (maximalProper n) := by
  intro r hr t ht
  exact hj r hr t (maximal_reconstruction_refines hp ht)

/-- For at least two attributes, the absence of any non-trivial lossless covering JD
is equivalent to failure of the single maximal-proper projection family.
This is a semantic reduction, not a proof of a chase implementation. -/
theorem sixNF_iff_not_maximal_holds {n : Nat} {Value : Fin n → Type u}
    (legal : Relation n Value → Prop) (hn : 2 ≤ n) :
    SixNF legal ↔ ¬ Holds legal (maximalProper n) := by
  constructor
  · intro h hj
    exact h n hn (maximalProper n) (maximalProper_covers hn) (maximalProper_proper n) hj
  · intro h k _ components _ hp hj
    exact h (maximal_holds_of_proper_holds hp hj)

/-- The lower bound on heading size is necessary: omitting the sole attribute
does not produce a covering family. -/
theorem singleton_maximal_not_cover : ¬ Covers (maximalProper 1) := by
  intro hc
  obtain ⟨i, hi⟩ := hc ⟨0, by decide⟩
  apply hi
  apply Fin.ext
  have := i.isLt
  omega

#print axioms row_reconstructs
#print axioms holds_iff_lossless
#print axioms singleton_maximal_not_cover
#print axioms trivial_holds
#print axioms trivial_jd_characterization
#print axioms maximalProper_proper
#print axioms maximalProper_covers
#print axioms maximal_reconstruction_refines
#print axioms maximal_holds_of_proper_holds
#print axioms sixNF_iff_not_maximal_holds

end SnfRetirement.SixNf
