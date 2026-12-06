import MUB.ForcedRay

open MUB.ForcedRay

namespace MUB.TwoProducts

/-- Bits 0,1,2,3 record L₁,R₁,L₂,R₂. Thus 1100,0111,1011 encode 3,14,13. -/
def crossesAt (a b bit : Nat) : Bool :=
  (a.testBit bit && b.testBit (bit+1)) || (b.testBit bit && a.testBit (bit+1))

theorem sixUnorderedCases (a b : Nat) (ha : a = 3 ∨ a = 14 ∨ a = 13)
    (hb : b = 3 ∨ b = 14 ∨ b = 13) :
    (crossesAt a b 0 || crossesAt a b 2) = true := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

#print axioms sixUnorderedCases

private def Hits {Ray : Type} (p : Ray → Prop) (b : Fin 6 → Ray) := ∃ i, p (b i)

/-- The three deposited bit strings all imply this weaker condition. -/
def TwoProductType {Ray : Type} (left right : Fin 2 → Ray → Prop) (b : Fin 6 → Ray) : Prop :=
  (Hits (left 0) b ∨ Hits (right 0) b) ∧
  ((Hits (left 0) b ∧ Hits (right 0) b) ∨ (Hits (left 1) b ∧ Hits (right 1) b))

def selectProduct (b d : Bool) : Fin 2 := if b || d then 0 else 1

/-- The bits report the first product's two hits. The side records supply indices. -/
theorem oneBitProductWitness {Ray : Type} (left right : Fin 2 → Ray → Prop)
    (b d : Fin 6 → Ray) (hb : TwoProductType left right b) (hd : TwoProductType left right d)
    (bitB bitD : Bool)
    (reportB : bitB = true ↔ Hits (left 0) b ∧ Hits (right 0) b)
    (reportD : bitD = true ↔ Hits (left 0) d ∧ Hits (right 0) d) :
    let p := selectProduct bitB bitD
    ∃ i j, (left p (b i) ∧ right p (d j)) ∨ (right p (b i) ∧ left p (d j)) := by
  dsimp
  by_cases bothB : bitB = true
  · rcases reportB.mp bothB with ⟨⟨i, hi⟩, ⟨k, hk⟩⟩
    simp only [selectProduct, bothB, Bool.true_or, if_true]
    rcases hd.1 with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact ⟨k, j, Or.inr ⟨hk, hj⟩⟩
    · exact ⟨i, j, Or.inl ⟨hi, hj⟩⟩
  · have falseB : bitB = false := Bool.eq_false_iff.mpr bothB
    by_cases bothD : bitD = true
    · rcases reportD.mp bothD with ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
      simp only [selectProduct, falseB, bothD, Bool.false_or, if_true]
      rcases hb.1 with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact ⟨i, k, Or.inl ⟨hi, hk⟩⟩
      · exact ⟨i, j, Or.inr ⟨hi, hj⟩⟩
    · have falseD : bitD = false := Bool.eq_false_iff.mpr bothD
      simp only [selectProduct, falseB, falseD, Bool.false_or, Bool.false_eq_true, if_false]
      rcases hb.2.resolve_left (bothB ∘ reportB.mpr) with ⟨⟨i, hi⟩, _⟩
      rcases hd.2.resolve_left (bothD ∘ reportD.mpr) with ⟨_, ⟨j, hj⟩⟩
      exact ⟨i, j, Or.inl ⟨hi, hj⟩⟩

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
#print axioms oneBitProductWitness
#print axioms excludeWithTwoTypes

end MUB.TwoProducts
