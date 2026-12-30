/-! Inclusion-minimal witnesses on a finite carrier. -/
namespace Recovered

variable {I : Type}

def Sub (s t : I → Prop) := ∀ i, s i → t i

def Minimal (P : (I → Prop) → Prop) (s : I → Prop) :=
  P s ∧ ∀ t, Sub t s → P t → Sub s t

theorem shrink (xs : List I) (P : (I → Prop) → Prop) (s : I → Prop)
    (finite : ∀ i, s i → i ∈ xs) (h : P s) :
    ∃ t, Sub t s ∧ Minimal P t := by
  classical
  by_cases m : Minimal P s
  · exact ⟨s, fun _ => id, m⟩
  unfold Minimal Sub at m
  simp only [h, true_and, Classical.not_forall] at m
  obtain ⟨u, us, hu, i, si, ui⟩ := m
  have smaller : (xs.erase i).length < xs.length := by
    have hi := finite i si
    rw [List.length_erase_of_mem hi]
    have := List.length_pos_of_mem hi
    omega
  obtain ⟨t, tu, mt⟩ := shrink (xs.erase i) P u (fun j hj =>
    (List.mem_erase_of_ne (fun e : j = i => ui (e ▸ hj))).mpr (finite j (us j hj))) hu
  exact ⟨t, fun j hj => us j (tu j hj), mt⟩
termination_by xs.length

end Recovered
