import Std

namespace MUB.ForcedRay

theorem sixIntoFiveImpossible (f : Fin 6 → Fin 5)
    (inj : ∀ {i j}, f i = f j → i = j) : False := by
  have h : ((List.finRange 6).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange 6).imp
      (fun ne eq => ne (inj eq)))
  have size := h.length_le_of_subset (l₂ := List.finRange 5)
    (fun {x} _ => List.mem_finRange x)
  simp at size

/-- A label covers a ray in one fixed representative of a reference pair. -/
structure Certificate (Ray Label : Type) where
  eligible : Ray → Prop
  region : Ray → Prop
  orthogonal : Ray → Ray → Prop
  covers : Label → Ray → Prop
  color : Label → Fin 5
  outside : ∀ x, eligible x → ¬ region x → ∃ a, covers a x
  separate : ∀ a b x y, covers a x → covers b y →
    color a = color b → ¬ orthogonal x y

theorem hits {Ray Label : Type} (c : Certificate Ray Label) (B : Fin 6 → Ray)
    (eligible : ∀ i, c.eligible (B i))
    (ortho : ∀ i j, i ≠ j → c.orthogonal (B i) (B j)) :
    ∃ i, c.region (B i) := by
  classical
  apply Classical.byContradiction
  intro noHit
  have assigned (i : Fin 6) := c.outside (B i) (eligible i) (fun h => noHit ⟨i,h⟩)
  let label (i : Fin 6) := Classical.choose (assigned i)
  have covered (i : Fin 6) : c.covers (label i) (B i) := Classical.choose_spec (assigned i)
  apply sixIntoFiveImpossible (fun i => c.color (label i))
  intro i j same
  apply Classical.byContradiction
  intro ne
  exact c.separate _ _ _ _ (covered i) (covered j) same (ortho i j ne)

theorem excludeQuartet {Ray Label : Type} (c : Certificate Ray Label)
    (unbiased : Ray → Ray → Prop)
    (safe : ∀ x y, c.region x → c.region y → ¬ unbiased x y)
    (B D : Fin 6 → Ray)
    (hB : ∀ i, c.eligible (B i)) (hD : ∀ i, c.eligible (D i))
    (oB : ∀ i j, i ≠ j → c.orthogonal (B i) (B j))
    (oD : ∀ i j, i ≠ j → c.orthogonal (D i) (D j)) :
    ¬ (∀ i j, unbiased (B i) (D j)) := by
  obtain ⟨i, hi⟩ := hits c B hB oB
  obtain ⟨j, hj⟩ := hits c D hD oD
  exact fun cross => safe _ _ hi hj (cross i j)

/-- If either orientation of a certified region pair hits both candidate bases,
    one cross overlap excludes unbiasedness. Use P = Fin 2 for two pairs. -/
theorem excludeWithRegionPairs {Ray P : Type} {d : Nat} (left right : P → Ray → Prop)
    (ub : Ray → Ray → Prop) (sym : ∀ x y, ub x y → ub y x)
    (safe : ∀ p x y, left p x → right p y → ¬ ub x y)
    (B D : Fin d → Ray)
    (paired : ∃ p i j, (left p (B i) ∧ right p (D j)) ∨
                       (right p (B i) ∧ left p (D j))) :
    ¬ (∀ i j, ub (B i) (D j)) := by
  obtain ⟨p, i, j, h | h⟩ := paired
  · exact fun cross => safe p _ _ h.1 h.2 (cross i j)
  · exact fun cross => safe p _ _ h.2 h.1 (sym _ _ (cross i j))

/-- An absent compatibility edge gives column indices in the original ordered
    bases. The application supplies the label assignments and the meaning of `gap`. -/
theorem crossGapOfCliques {Ray Label : Type} {d : Nat}
    (ortho compatible : Label → Label → Prop)
    (covers : Label → Ray → Prop) (gap : Ray → Ray → Prop)
    (safe : ∀ a b x y, covers a x → covers b y → ¬ compatible a b → gap x y)
    (excluded : ∀ a b : Fin d → Label,
      (∀ i j, i ≠ j → ortho (a i) (a j)) →
      (∀ i j, i ≠ j → ortho (b i) (b j)) → ¬ (∀ i j, compatible (a i) (b j)))
    (B D : Fin d → Ray) (a b : Fin d → Label)
    (hB : ∀ i, covers (a i) (B i)) (hD : ∀ i, covers (b i) (D i))
    (oB : ∀ i j, i ≠ j → ortho (a i) (a j))
    (oD : ∀ i j, i ≠ j → ortho (b i) (b j)) : ∃ i j, gap (B i) (D j) := by
  apply Classical.byContradiction
  intro noGap
  apply excluded a b oB oD
  intro i j
  apply Classical.byContradiction
  intro missing
  exact noGap ⟨i, j, safe _ _ _ _ (hB i) (hD j) missing⟩

/-- An existing cover can use a different local proof at selected indices. -/
theorem replaceLocal {Point Index : Type} (region : Index → Point → Prop)
    (excluded : Point → Prop) (selected : Index → Prop)
    (cover : ∀ p, ∃ k, region k p)
    (replacement : ∀ k, selected k → ∀ p, region k p → excluded p)
    (remaining : ∀ k, ¬ selected k → ∀ p, region k p → excluded p) :
    ∀ p, excluded p := by
  intro p
  obtain ⟨k, hp⟩ := cover p
  by_cases h : selected k
  · exact replacement k h p hp
  · exact remaining k h p hp

theorem capGap : 144 < 6 * 25 := by decide

#print axioms hits
#print axioms excludeQuartet
#print axioms excludeWithRegionPairs
#print axioms crossGapOfCliques
#print axioms replaceLocal
end MUB.ForcedRay
