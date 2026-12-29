import WitnessedDifference.ConstructiveRationalHost

namespace WitnessedDifference.ForestCutPotential

abbrev Edge (R : Type) := Nat × Nat × R

/-- Every distinguished edge admits a cut crossed by that occurrence alone.
This is independent of the edge values and the ordering of the list. -/
def Forest (es : List (Edge R)) :=
  ∀ pre e post, es = pre ++ e :: post →
    ∃ side : Nat → Bool, side e.1 = false ∧ side e.2.1 = true ∧
      ∀ f ∈ pre ++ post, side f.1 = side f.2.1

theorem potential {R : Type} (zero : R) (add sub : R → R → R)
    (adjust : ∀ a b w, sub (add b (sub w (sub b a))) a = w)
    (translate : ∀ a b t, sub (add a t) (add b t) = sub a b)
    (es : List (Edge R)) (h : Forest es) :
    ∃ p : Nat → R, ∀ f ∈ es, sub (p f.2.1) (p f.1) = f.2.2 := by
  induction es with
  | nil => exact ⟨fun _ => zero, by simp⟩
  | cons e es ih =>
    have tail : Forest es := by
      intro pre f post he
      obtain ⟨side,ha,hb,hr⟩ := h (e::pre) f post (by simp [he])
      exact ⟨side,ha,hb,fun g hg => hr g (List.mem_cons_of_mem _ hg)⟩
    obtain ⟨p,hp⟩ := ih tail
    obtain ⟨side,ha,hb,hr⟩ := h [] e es rfl
    let t := sub e.2.2 (sub (p e.2.1) (p e.1))
    refine ⟨fun i => if side i then add (p i) t else p i, ?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hm
    · simp only [ha,hb,if_true,Bool.false_eq_true,if_false,t,adjust]
    · have eqs := hr f hm
      dsimp only
      rw [eqs]
      cases side f.2.1 <;> simp only [Bool.false_eq_true,if_false,if_true,translate,hp f hm]

theorem integer_exact (es : List (Edge Int)) (h : Forest es) :
    ∃ p : Nat → Int, ∀ e ∈ es, p e.2.1 - p e.1 = e.2.2 :=
  potential 0 (·+·) (·-·) (by intros; omega) (by intros; omega) es h

open FiniteHermitianization
theorem rational_exact (es : List (Edge Q)) (h : Forest es) :
    ∃ p : Nat → Q, ∀ e ∈ es, p e.2.1 - p e.1 = e.2.2 :=
  potential 0 (·+·) (·-·) (by intros; rat_ring) (by intros; rat_ring) es h

end WitnessedDifference.ForestCutPotential
