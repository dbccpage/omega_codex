namespace DER14701

structure Bij (X : Type) where
  f : X → X
  inv : X → X
  leftInv : ∀ x, inv (f x) = x
  rightInv : ∀ x, f (inv x) = x

def Bij.symm {X : Type} (K : Bij X) : Bij X :=
  ⟨K.inv, K.f, K.rightInv, K.leftInv⟩

def Bij.trans {X : Type} (K L : Bij X) : Bij X where
  f := fun x => L.f (K.f x)
  inv := fun x => K.inv (L.inv x)
  leftInv := by
    intro x
    change K.inv (L.inv (L.f (K.f x))) = x
    rw [L.leftInv, K.leftInv]
  rightInv := by
    intro x
    change L.f (K.f (K.inv (L.inv x))) = x
    rw [K.rightInv, L.rightInv]

def commutatorBij {X : Type} (K L : Bij X) : Bij X :=
  K.trans (L.trans (K.symm.trans L.symm))

def swap01 (x : Fin 5) : Fin 5 :=
  if x = 0 then 1 else if x = 1 then 0 else x

def z5Witness (x : Fin 5) : Fin 5 :=
  if x = 1 then 2 else if x = 2 then 1 else x

private theorem fiveCases (x : Fin 5) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  rcases x with ⟨v, hv⟩
  cases v with
  | zero => exact Or.inl rfl
  | succ v =>
    cases v with
    | zero => exact Or.inr (Or.inl rfl)
    | succ v =>
      cases v with
      | zero => exact Or.inr (Or.inr (Or.inl rfl))
      | succ v =>
        cases v with
        | zero => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | succ v =>
          cases v with
          | zero => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          | succ v => omega

private theorem swap01Inv (x : Fin 5) : swap01 (swap01 x) = x := by
  rcases fiveCases x with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem witnessInv (x : Fin 5) : z5Witness (z5Witness x) = x := by
  rcases fiveCases x with rfl | rfl | rfl | rfl | rfl <;> decide

def swap01Bij : Bij (Fin 5) := ⟨swap01, swap01, swap01Inv, swap01Inv⟩

def z5WitnessBij : Bij (Fin 5) :=
  ⟨z5Witness, z5Witness, witnessInv, witnessInv⟩

def Affine5 (p : Fin 5 → Fin 5) : Prop :=
  ∃ a b : Fin 5, ∀ x : Fin 5, p x = a * x + b

theorem swap01_not_affine : ¬ Affine5 swap01Bij.f := by
  rintro ⟨a, b, h⟩
  rcases fiveCases a with rfl | rfl | rfl | rfl | rfl
  all_goals rcases fiveCases b with rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | (have bad := h 0; revert bad; decide)
    | (have bad := h 1; revert bad; decide)
    | (have bad := h 2; revert bad; decide)

theorem z5Witness_not_affine : ¬ Affine5 z5WitnessBij.f := by
  rintro ⟨a, b, h⟩
  rcases fiveCases a with rfl | rfl | rfl | rfl | rfl
  all_goals rcases fiveCases b with rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | (have bad := h 0; revert bad; decide)
    | (have bad := h 1; revert bad; decide)
    | (have bad := h 2; revert bad; decide)

theorem commutator_cycle :
    let C := commutatorBij swap01Bij z5WitnessBij
    C.f 0 = 1 ∧ C.f 1 = 2 ∧ C.f 2 = 0 ∧ C.f 3 = 3 ∧ C.f 4 = 4 := by
  decide

theorem independent_end_relabel_trivializes_z5Witness (k x u : Fin 5) :
    k * x * z5WitnessBij.f (z5WitnessBij.inv u) = k * x * u := by
  rw [z5WitnessBij.rightInv]

end DER14701

#check DER14701.swap01_not_affine
#print axioms DER14701.swap01_not_affine
#check DER14701.z5Witness_not_affine
#print axioms DER14701.z5Witness_not_affine
#check DER14701.commutator_cycle
#print axioms DER14701.commutator_cycle
#check DER14701.independent_end_relabel_trivializes_z5Witness
#print axioms DER14701.independent_end_relabel_trivializes_z5Witness
