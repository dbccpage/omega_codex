import Aleph.«0.0.2.5.0.UnnamedStructure»
import Aleph.«1.2.0.0.12.ContextParityCertificates»

namespace Aleph.Unpointed.LocalDifference

/-- The incidence category of a cover. The nonidentity arrows are
the inclusions of an overlap into its two contexts. -/
structure Cover where
  Context : Type
  Overlap : Type
  left : Overlap → Context
  right : Overlap → Context

/-- A presheaf on this incidence category, with local differences and
restriction maps. There is no field for a global carrier or section. -/
structure Presheaf (C : Cover) where
  localPair : C.Context → U0
  overlapPair : C.Overlap → U0
  restrictLeft : (o : C.Overlap) → Map (localPair (C.left o)) (overlapPair o)
  restrictRight : (o : C.Overlap) → Map (localPair (C.right o)) (overlapPair o)

def Compatible {C : Cover} (P : Presheaf C) (s : (c : C.Context) → (P.localPair c).H) : Prop :=
  ∀ o, (P.restrictLeft o).f (s (C.left o)) = (P.restrictRight o).f (s (C.right o))

def Section {C : Cover} (P : Presheaf C) := { s // Compatible P s }

def IsClassical {C : Cover} (P : Presheaf C) : Prop :=
  ∃ (s : (c : C.Context) → (P.localPair c).H)
    (t : (o : C.Overlap) → (P.overlapPair o).H), ∀ o,
      (P.restrictLeft o).f (s (C.left o)) = t o ∧
        (P.restrictRight o).f (s (C.right o)) = t o

/-- Classical means that a single supported assignment covers the diagram.
This is a support-level reading, without probabilities. -/
theorem classical_iff_glues {C : Cover} (P : Presheaf C) :
    IsClassical P ↔ Nonempty (Section P) := by
  constructor
  · rintro ⟨s, _, agree⟩
    exact ⟨⟨s, fun o => ((agree o).1).trans ((agree o).2).symm⟩⟩
  · rintro ⟨⟨s, agree⟩⟩
    exact ⟨s, fun o => (P.restrictLeft o).f (s (C.left o)), fun o => ⟨rfl, (agree o).symm⟩⟩

def single : Cover := ⟨Unit, Empty, Empty.elim, (fun o => nomatch o)⟩

def onOne (p : Unpointed) : Presheaf single :=
  ⟨fun _ => p, Empty.elim, (fun o => nomatch o), (fun o => nomatch o)⟩

def oneSections (p : Unpointed) : U0 where
  H := Section (onOne p)
  ends :=
    ⟨fun s => ⟨fun c => p.ends.swap (s.val c), (fun o => nomatch o)⟩,
      by intro x; apply Subtype.ext; funext c; exact p.ends.invol (x.val c),
      fun x e => p.ends.free (x.val ()) (congrArg (fun u : Section (onOne p) => u.val ()) e),
      by
        obtain ⟨a, cover⟩ := p.ends.oneOrbit
        refine ⟨⟨fun _ => a, (fun o => nomatch o)⟩, fun s => ?_⟩
        rcases cover (s.val ()) with e | e
        · exact Or.inl (Subtype.ext (funext (fun _ => e)))
        · exact Or.inr (Subtype.ext (funext (fun _ => e)))⟩

theorem one_context_recovers (p : Unpointed) : IsIso p (oneSections p) :=
  ⟨fun x => ⟨fun _ => x, (fun o => nomatch o)⟩, fun s => s.val (),
    fun _ => rfl, fun _ => Subtype.ext (funext (fun _ => rfl)), fun _ => rfl⟩

/-- For one intersection, equality of the supported marginals suffices.
Only one common supported value is needed to find a matching tuple. -/
theorem two_contexts_glue {A B I : Type} (l : A → I) (r : B → I)
    (leftNonempty : Nonempty A) (matchLeft : ∀ a, ∃ b, r b = l a) :
    ∃ a b, l a = r b := by
  obtain ⟨a⟩ := leftNonempty
  obtain ⟨b, h⟩ := matchLeft a
  exact ⟨a, b, h.symm⟩

/-- A 2×2 nonnegative integer coupling for specified row and column masses.
The upper-left cell takes the common part of the first masses. -/
private def couple (row0 row1 col0 : Int) : Bool → Bool → Int
  | false, false => min row0 col0
  | false, true => row0 - min row0 col0
  | true, false => col0 - min row0 col0
  | true, true => row1 - (col0 - min row0 col0)

/-- Two binary contexts with one shared index. Glue at each shared outcome
separately without changing the integer scale. -/
theorem two_binary_tables_glue (L R : Bool → Bool → Int)
    (nonnegL : ∀ a b, 0 ≤ L a b) (nonnegR : ∀ b c, 0 ≤ R b c)
    (marginal : ∀ b, L false b + L true b = R b false + R b true) :
    ∃ W : Bool → Bool → Bool → Int,
      (∀ a b c, 0 ≤ W a b c) ∧
      (∀ a b, W a b false + W a b true = L a b) ∧
      (∀ b c, W false b c + W true b c = R b c) := by
  refine ⟨fun a b c => couple (L false b) (L true b) (R b false) a c, ?_, ?_, ?_⟩
  · intro a b c
    have l0 := nonnegL false b
    have l1 := nonnegL true b
    have r0 := nonnegR b false
    have r1 := nonnegR b true
    have balance := marginal b
    cases a <;> cases c <;> dsimp [couple] <;> omega
  · intro a b
    cases a <;> dsimp [couple] <;> omega
  · intro b c
    have balance := marginal b
    cases c <;> dsimp [couple] <;> omega

def onTwoCover : Cover := ⟨Bool, Unit, fun _ => false, fun _ => true⟩

def identityMap (p : Unpointed) : Map p p := ⟨id, fun _ => rfl⟩

def onTwo {p q t : U0} (l : Map p t) (r : Map q t) : Presheaf onTwoCover where
  localPair b := match b with | false => p | true => q
  overlapPair _ := t
  restrictLeft _ := l
  restrictRight _ := r

theorem two_pair_presheaf_glues {p q t : U0} (l : Map p t) (r : Map q t) :
    Nonempty (Section (onTwo l r)) := by
  obtain ⟨a, _⟩ := p.ends.oneOrbit
  obtain ⟨b, _⟩ := q.ends.oneOrbit
  obtain ⟨c, cover⟩ := t.ends.oneOrbit
  have matchLeft : ∀ x : p.H, ∃ y : q.H, r.f y = l.f x := by
    intro x
    rcases cover (r.f b) with hr | hr <;> rcases cover (l.f x) with hl | hl
    · exact ⟨b, hr.trans hl.symm⟩
    · exact ⟨q.ends.swap b, (r.commutes b).trans ((congrArg t.ends.swap hr).trans hl.symm)⟩
    · exact ⟨q.ends.swap b, (r.commutes b).trans
        ((congrArg t.ends.swap hr).trans ((t.ends.invol c).trans hl.symm))⟩
    · exact ⟨b, hr.trans hl.symm⟩
  obtain ⟨x, y, agrees⟩ := two_contexts_glue l.f r.f ⟨a⟩ matchLeft
  exact ⟨⟨(fun | false => x | true => y), fun _ => agrees⟩⟩

/-- Each context is an anticorrelated pair. The left restriction reads the
second outcome of its pair and the right restriction reads the first. -/
inductive Triangle where
  | ab | bc | ca

def next : Triangle → Triangle
  | .ab => .bc
  | .bc => .ca
  | .ca => .ab

def triangle : Cover := ⟨Triangle, Triangle, id, next⟩

def specker : Presheaf triangle :=
  ⟨fun _ => boolModel, fun _ => boolModel,
    fun _ => ⟨Bool.not, fun _ => rfl⟩, fun _ => identityMap boolModel⟩

/-- The uniform local support {01, 10} has a uniform bit marginal on
each overlap. The constraints on supported assignments cannot all hold. -/
theorem specker_no_section : ¬ Nonempty (Section specker) := by
  rintro ⟨⟨s, hs⟩⟩
  have hAB : (Bool.not (s .ab)) = s .bc := hs .ab
  have hBC : (Bool.not (s .bc)) = s .ca := hs .bc
  have hCA : (Bool.not (s .ca)) = s .ab := hs .ca
  exact (by decide : ∀ a b c : Bool, (Bool.not a = b) → (Bool.not b = c) → (Bool.not c = a) → False)
    (s .ab) (s .bc) (s .ca) hAB hBC hCA

open WitnessedDifference.ContextParityCertificates (MargAB MargBC MargCA specker_no_global_table)

/-- The concrete weighted table on main fails the positive extension
test as well. This is a separate check from the support calculation. -/
theorem specker_no_nonnegative_extension :
    ¬ ∃ a b c d e f g h : Int,
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f ∧ 0 ≤ g ∧ 0 ≤ h ∧
      MargAB a b c d e f g h ∧ MargBC a b c d e f g h ∧ MargCA a b c d e f g h := by
  rintro ⟨a, b, c, d, e, f, g, h, ha, _, _, _, _, _, _, hh, ab, bc, ca⟩
  exact specker_no_global_table a b c d e f g h ha hh ab bc ca

end Aleph.Unpointed.LocalDifference

#print axioms Aleph.Unpointed.LocalDifference.classical_iff_glues
#print axioms Aleph.Unpointed.LocalDifference.one_context_recovers
#print axioms Aleph.Unpointed.LocalDifference.two_contexts_glue
#print axioms Aleph.Unpointed.LocalDifference.two_pair_presheaf_glues
#print axioms Aleph.Unpointed.LocalDifference.specker_no_section
#print axioms Aleph.Unpointed.LocalDifference.specker_no_nonnegative_extension
#print axioms Aleph.Unpointed.LocalDifference.two_binary_tables_glue
