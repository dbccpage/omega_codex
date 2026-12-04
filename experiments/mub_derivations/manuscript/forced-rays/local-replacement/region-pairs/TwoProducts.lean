import ForcedRay

namespace ForcedRay

private def Hits {Ray : Type} (p : Ray → Prop) (b : Fin 6 → Ray) := ∃ i, p (b i)

/-- The three deposited bit strings all imply this weaker condition. -/
def TwoProductType {Ray : Type} (left right : Fin 2 → Ray → Prop) (b : Fin 6 → Ray) : Prop :=
  (Hits (left 0) b ∨ Hits (right 0) b) ∧
  ((Hits (left 0) b ∧ Hits (right 0) b) ∨ (Hits (left 1) b ∧ Hits (right 1) b))

theorem twoProductWitness {Ray : Type} (left right : Fin 2 → Ray → Prop)
    (b d : Fin 6 → Ray) (hb : TwoProductType left right b) (hd : TwoProductType left right d) :
    ∃ p i j, (left p (b i) ∧ right p (d j)) ∨ (right p (b i) ∧ left p (d j)) := by
  rcases hb.2 with ⟨⟨i, hi⟩, ⟨k, hk⟩⟩ | ⟨⟨i, hi⟩, _⟩
  · rcases hd.1 with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact ⟨0, k, j, Or.inr ⟨hk, hj⟩⟩
    · exact ⟨0, i, j, Or.inl ⟨hi, hj⟩⟩
  · rcases hd.2 with ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ | ⟨_, ⟨j, hj⟩⟩
    · rcases hb.1 with ⟨l, hl⟩ | ⟨l, hl⟩
      · exact ⟨0, l, k, Or.inl ⟨hl, hk⟩⟩
      · exact ⟨0, l, j, Or.inr ⟨hl, hj⟩⟩
    · exact ⟨1, i, j, Or.inl ⟨hi, hj⟩⟩

theorem excludeWithTwoTypes {Ray : Type} (left right : Fin 2 → Ray → Prop)
    (ub : Ray → Ray → Prop) (sym : ∀ x y, ub x y → ub y x)
    (safe : ∀ p x y, left p x → right p y → ¬ ub x y)
    (b d : Fin 6 → Ray) (hb : TwoProductType left right b) (hd : TwoProductType left right d) :
    ¬ (∀ i j, ub (b i) (d j)) :=
  excludeWithRegionPairs left right ub sym safe b d (twoProductWitness left right b d hb hd)

#print axioms twoProductWitness
#print axioms excludeWithTwoTypes

end ForcedRay
