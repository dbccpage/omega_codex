import Aleph.«1.2.0.0.29.IncidenceIdentity»
import WitnessedDifference.ObserverResolution

/-! Graph colourability as an instance of the incidence occupant budget. -/
set_option autoImplicit false

namespace OmegaCodex.IncidenceGraphBudgets

open IncidenceIdentity
open WitnessedDifference.ObserverResolution (not_injective_fin_of_lt)

universe u v

variable {V : Type u} {E : Type v}

/-- Each vertex gets a private neighbour so the model includes isolated
vertices. An original graph edge is represented by one further incidence. -/
def vertexAt (ends : E → Bool → V) : Pole (V ⊕ E) → V ⊕ V
  | (.inl v, false) => .inl v
  | (.inl v, true) => .inr v
  | (.inr e, b) => .inl (ends e b)

def graphLinks (ends : E → Bool → V) (p q : Pole (V ⊕ E)) : Prop :=
  vertexAt ends p = vertexAt ends q

private def spareColor {k : Nat} (enough : 2 ≤ k) (c : Fin k) : Fin k :=
  if c.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

private theorem color_ne_spare {k : Nat} (enough : 2 ≤ k) (c : Fin k) :
    c ≠ spareColor enough c := by
  intro h
  have e := congrArg Fin.val h
  unfold spareColor at e
  by_cases hz : c.val = 0
  · rw [if_pos hz] at e
    exact Nat.noConfusion (hz.symm.trans e)
  · rw [if_neg hz] at e
    exact hz e

private theorem coloring_of_filling {ends : E → Bool → V} {k : Nat}
    {fill : Pole (V ⊕ E) → Fin k} (distinct : LocallyDistinct fill)
    (respects : RespectsLinks (graphLinks ends) fill) :
    ∀ e, fill (.inl (ends e false), false) ≠ fill (.inl (ends e true), false) := by
  intro e equal
  have h₀ : fill (.inr e, false) = fill (.inl (ends e false), false) := respects rfl
  have h₁ : fill (.inr e, true) = fill (.inl (ends e true), false) := respects rfl
  exact distinct (.inr e) (h₀.trans (equal.trans h₁.symm))

/-- Graph colouring with k colours reduces exactly to an occupant budget of
k for k ≥ 2. The private neighbours handle isolated vertices constructively. -/
theorem graph_coloring_iff_incidence_budget (ends : E → Bool → V) (k : Nat) (enough : 2 ≤ k) :
    (∃ color : V → Fin k, ∀ e, color (ends e false) ≠ color (ends e true)) ↔
      ∃ fill : Pole (V ⊕ E) → Fin k, LocallyDistinct fill ∧ RespectsLinks (graphLinks ends) fill := by
  constructor
  · rintro ⟨color, proper⟩
    let assign : V ⊕ V → Fin k := Sum.elim color (fun v => spareColor enough (color v))
    refine ⟨fun p => assign (vertexAt ends p), ?_, ?_⟩
    · intro i
      cases i with
      | inl v => exact color_ne_spare enough (color v)
      | inr e => exact proper e
    · intro p q h
      exact congrArg assign h
  · rintro ⟨fill, distinct, respects⟩
    exact ⟨fun v => fill (.inl v, false), coloring_of_filling distinct respects⟩

abbrev CliqueEdge (n : Nat) := {p : Fin n × Fin n // p.1 ≠ p.2}

def cliqueEnds {n : Nat} (e : CliqueEdge n) (b : Bool) : Fin n :=
  if b then e.val.2 else e.val.1

/-- In the clique encoding, the least occupant budget is exactly n. The
task is a locally distinct filling of the given incidences respecting
their links. The comparison class uses palettes Fin k and the cost is k. -/
theorem clique_budget_iff (n k : Nat) (large : 2 ≤ n) :
    (∃ fill : Pole (Fin n ⊕ CliqueEdge n) → Fin k,
      LocallyDistinct fill ∧ RespectsLinks (graphLinks cliqueEnds) fill) ↔ n ≤ k := by
  constructor
  · rintro ⟨fill, distinct, respects⟩
    let color : Fin n → Fin k := fun v => fill (.inl v, false)
    have inj : Function.Injective color := by
      intro x y equal
      by_cases h : x = y
      · exact h
      · have forbidden := coloring_of_filling (ends := cliqueEnds) distinct respects ⟨(x, y), h⟩
        exact (forbidden equal).elim
    by_cases enough : n ≤ k
    · exact enough
    · exact (not_injective_fin_of_lt k n (by omega) color inj).elim
  · intro enough
    apply (graph_coloring_iff_incidence_budget cliqueEnds k (Nat.le_trans large enough)).mp
    refine ⟨Fin.castLE enough, ?_⟩
    intro e equal
    have h := congrArg Fin.val equal
    change e.val.1.val = e.val.2.val at h
    exact e.property (Fin.ext h)

end OmegaCodex.IncidenceGraphBudgets
