import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.FiniteFibres
open NumberField IsDedekindDomain MvPolynomial
noncomputable section

def fibreEquations₂ {L : Type} [CommRing L] {e m : ℕ} (c : Fin (m + 2) → Fin (m + 2) → L) :
    (Fin e ⊕ Fin e) ⊕ (Fin (m + 2) × Fin (m + 2)) → MvPolynomial (Fin e × Fin (m + 2)) L
  | .inl (.inl s) => X (s, 0)
  | .inl (.inr s) => X (s, 1) - 1
  | .inr (i, j) => if i < j then (∏ s, (X (s, j) - X (s, i))) - C (c i j) else 0

theorem map_fibreEquations {L L' : Type} [CommRing L] [CommRing L'] {e m : ℕ} (f : L →+* L')
    (c : Fin (m + 2) → Fin (m + 2) → L) (a : (Fin e ⊕ Fin e) ⊕ (Fin (m + 2) × Fin (m + 2))) :
    map f (fibreEquations₂ c a) = fibreEquations₂ (fun i j => f (c i j)) a := by
  rcases a with (s | s) | ⟨i, j⟩
  · simp [fibreEquations₂]
  · simp [fibreEquations₂]
  · simp only [fibreEquations₂]
    split_ifs <;> simp [map_prod]

theorem mem_fibre_of_fibreEquations_eq_zero {L : Type} [Field L] {e m : ℕ} (c : Fin (m + 2) → Fin (m + 2) → L)
    (hc : ∀ i j, c i j ≠ 0) (x : Fin e × Fin (m + 2) → L) (hx : ∀ a, eval x (fibreEquations₂ c a) = 0) :
    (∀ s, x (s, 0) = 0 ∧ x (s, 1) = 1 ∧ Function.Injective (fun i => x (s, i))) ∧
      ∀ i j, i < j → ∏ s, (x (s, j) - x (s, i)) = c i j := by
  have hp : ∀ i j, i < j → ∏ s, (x (s, j) - x (s, i)) = c i j := by
    intro i j hij
    have := hx (.inr (i, j))
    simp only [fibreEquations₂, if_pos hij, map_sub, map_prod, eval_X, eval_C] at this
    exact sub_eq_zero.mp this
  have hne : ∀ s i j, i < j → x (s, j) ≠ x (s, i) := by
    intro s i j hij heq
    have h1 := hp i j hij
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (sub_eq_zero.mpr heq)] at h1
    exact hc i j h1.symm
  refine ⟨fun s => ⟨?_, ?_, ?_⟩, hp⟩
  · have := hx (.inl (.inl s)); simpa [fibreEquations₂] using this
  · have := hx (.inl (.inr s)); simpa [fibreEquations₂, sub_eq_zero] using this
  · intro i j hij
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with h | h
    · exact hne s i j h hij.symm
    · exact hne s j i h hij
end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.FiniteFibres
