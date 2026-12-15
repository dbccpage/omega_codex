set_option autoImplicit false

namespace ComputationReview.OpenTwins

def SameRow {V : Type} (edge : V → V → Prop) (u v : V) : Prop :=
  ∀ w, edge u w ↔ edge v w

theorem no_edge_within {V : Type} {edge : V → V → Prop}
    (loopless : ∀ v, ¬ edge v v) {u v : V} (same : SameRow edge u v) :
    ¬ edge u v :=
  fun h => loopless v ((same v).mp h)

theorem adjacency_on_classes {V : Type} {edge : V → V → Prop}
    (symm : ∀ u v, edge u v ↔ edge v u) {a b a' b' : V}
    (left : SameRow edge a a') (right : SameRow edge b b') :
    edge a b ↔ edge a' b' :=
  (left b).trans ((symm a' b).trans ((right a').trans (symm b' a')))

theorem deleting_one_twin {V : Type} [DecidableEq V] {edge : V → V → Prop}
    (symm : ∀ u v, edge u v ↔ edge v u) {x spare : V}
    (survives : spare ≠ x) (twins : SameRow edge x spare) (a b : V) :
    (∀ z, z ≠ x → (edge a z ↔ edge b z)) ↔ SameRow edge a b := by
  constructor
  · intro seen z
    by_cases hz : z = x
    · subst z
      have replace (u : V) : edge u x ↔ edge u spare :=
        (symm u x).trans ((twins u).trans (symm spare u))
      exact (replace a).trans ((seen spare survives).trans (replace b).symm)
    · exact seen z hz
  · intro same z _
    exact same z

end ComputationReview.OpenTwins
