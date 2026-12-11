import Aleph.«1.1.0.0.175.TwoRelationChangeCost»
import Aleph.«1.1.0.0.124.ObstructionReadings»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/NamedRelationProjection.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-! OWE-42. Keep the occurrence-list atoms and four changes of DER-99, and transport
the two names through the same identification as the atom endpoints. The cost reads
the destroyed givens from the r projection using DER-95. -/
namespace WitnessedDifference.NamedRelationProjection
open WitnessedDifference.PairExcessCost
open WitnessedDifference.TwoRelationChangeCost (part total size_split)
open WitnessedDifference.ObstructionReadings (lostA costA)

structure Named where
  st : St
  a : Nat
  b : Nat

def WF (s : Named) : Prop := s.st.WF ∧ s.a < s.st.n ∧ s.b < s.st.n
def rPart (s : Named) : Named := {s with st := part .r s.st}
def bare (s : Named) : Named := {s with st := ⟨s.st.n,[]⟩}

def namedListing (s : Named) : ObstructionReadings.St :=
  ⟨List.range s.st.n, (part .r s.st).A.map (fun atom => (atom.x,atom.y)),s.a,s.b⟩

def fullCost (s : Named) : Nat := s.st.size + 2 * lostA (namedListing s)

theorem cost_splits (s : Named) :
    fullCost s = costA (namedListing s) + total .s s.st := by
  have eq := size_split .r s.st
  change s.st.size = s.st.n + (part .r s.st).A.length + total .s s.st at eq
  simp only [fullCost,costA,ObstructionReadings.St.size,namedListing,List.length_range,List.length_map]
  omega

inductive Move (allowed : Atom → Prop) (s : Named) : Named → Prop where
  | term : Move allowed s {s with st := s.st.addTerm}
  | add (p : Atom) : allowed p → p.x < s.st.n → p.y < s.st.n →
      Move allowed s {s with st := s.st.add p}
  | remove (p : Atom) : allowed p → p ∈ s.st.A → Move allowed s {s with st := s.st.remove p}
  | identify (u v : Nat) : u < s.st.n → v < s.st.n → u ≠ v →
      Move allowed s ⟨s.st.identify u v, glue s.st.n u v s.a, glue s.st.n u v s.b⟩

inductive Runs (allowed : Atom → Prop) (s : Named) : Named → Prop where
  | refl : Runs allowed s s
  | step {t v} : Runs allowed s t → Move allowed t v → Runs allowed s v

theorem runs_append {p} {s t u : Named} (h : Runs p s t) (r : Runs p t u) : Runs p s u := by
  induction r with
  | refl => exact h
  | step _ st ih => exact .step ih st

theorem erase_run {p q : Atom → Prop} {s t : Named} (h : Runs p s t) :
    Runs q (bare s) (bare t) := by
  induction h with
  | refl => exact .refl
  | step _ st ih =>
    cases st with
    | term => exact .step ih .term
    | add | remove => exact ih
    | identify u v hu hv hne => exact .step ih (.identify u v hu hv hne)

theorem drop_atoms (p : Atom → Prop) (n a b : Nat) (atoms : List Atom)
    (hp : ∀ z ∈ atoms, p z) : Runs p ⟨⟨n,atoms⟩,a,b⟩ ⟨⟨n,[]⟩,a,b⟩ := by
  induction atoms with
  | nil => exact .refl
  | cons z zs ih =>
    have st : Move p (⟨⟨n,z::zs⟩,a,b⟩ : Named) ⟨⟨n,zs⟩,a,b⟩ := by
      have move := @Move.remove p (⟨⟨n,z::zs⟩,a,b⟩ : Named) z (hp _ (by simp)) (by simp)
      simpa [St.remove,del_cons_self] using move
    exact runs_append (.step .refl st) (ih (fun t ht => hp t (List.mem_cons_of_mem _ ht)))

theorem load_atoms (p : Atom → Prop) (n a b : Nat) (atoms : List Atom)
    (hp : ∀ z ∈ atoms, p z) (hw : ∀ z ∈ atoms, z.x < n ∧ z.y < n) :
    Runs p ⟨⟨n,[]⟩,a,b⟩ ⟨⟨n,atoms⟩,a,b⟩ := by
  induction atoms with
  | nil => exact .refl
  | cons z zs ih =>
    have hz := hw z List.mem_cons_self
    exact .step (ih (fun t ht => hp t (List.mem_cons_of_mem _ ht))
      (fun t ht => hw t (List.mem_cons_of_mem _ ht))) (.add z (hp z List.mem_cons_self) hz.1 hz.2)

theorem runs_iff_bare {p q : Atom → Prop} {s t : Named}
    (hs : ∀ z ∈ s.st.A, p z) (ht : ∀ z ∈ t.st.A, p z) (hw : t.st.WF) :
    Runs p s t ↔ Runs q (bare s) (bare t) := by
  constructor
  · exact erase_run
  · intro h
    have middle : Runs p (bare s) (bare t) := @erase_run q p (bare s) (bare t) h
    exact runs_append (runs_append (drop_atoms _ _ _ _ _ hs) middle) (load_atoms _ _ _ _ _ ht hw)

theorem reach_iff_r_part (s t : Named) (hw : WF t) :
    Runs (fun _ => True) s t ↔ Runs (fun atom => atom.q = .r) (rPart s) (rPart t) := by
  have full := @runs_iff_bare (fun _ => True) (fun _ => True) s t
    (fun _ _ => trivial) (fun _ _ => trivial) hw.1
  have proj := @runs_iff_bare (fun z => z.q = .r) (fun _ => True) (rPart s) (rPart t)
    (fun _ h => TwoRelationChangeCost.part_isOn h)
    (fun _ h => TwoRelationChangeCost.part_isOn h) (TwoRelationChangeCost.part_wf hw.1)
  exact full.trans proj.symm

end WitnessedDifference.NamedRelationProjection
