import Gln.AnabelianGeometry.Foundations.Combinatorics.IncidenceCohomology.Statements

namespace PadicSections
namespace G

theorem incidenceDifferenceMap_eq_zero_iff (l : ℕ) [Fact l.Prime] {V Cl E : Type} [Nonempty V] (pi : E → V × Cl)
    (hne : ∀ c : Cl, ∃ e, (pi e).2 = c) (hc : incidenceConnected pi) (x : (V → ZMod l) × (Cl → ZMod l)) :
    incidenceDifferenceMap l pi x = 0 ↔ ∃ c : ZMod l, x = (fun _ => c, fun _ => c) := by
  constructor
  · intro h
    have hx : ∀ e, x.1 (pi e).1 = x.2 (pi e).2 := fun e => sub_eq_zero.mp (congrFun h e)
    obtain ⟨v0⟩ := ‹Nonempty V›
    rcases hc {v | x.1 v = x.1 v0} (by
      intro e e' h
      simp only [Set.mem_setOf_eq]
      rw [hx e, hx e', h]) with h0 | h1
    · exact absurd (show v0 ∈ ({v | x.1 v = x.1 v0} : Set V) from rfl) (by rw [h0]; simp)
    · have hall : ∀ v, x.1 v = x.1 v0 := fun v => by
        have : v ∈ ({v | x.1 v = x.1 v0} : Set V) := by rw [h1]; trivial
        exact this
      refine ⟨x.1 v0, Prod.ext (funext hall) (funext fun c => ?_)⟩
      obtain ⟨e, he⟩ := hne c
      rw [← he, ← hx e]
      exact hall _
  · rintro ⟨c, rfl⟩
    funext e
    simp [incidenceDifferenceMap]

end G
end PadicSections
