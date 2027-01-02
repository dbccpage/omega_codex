namespace DER14701

def swap01 (x : Fin 5) : Fin 5 :=
  if x = 0 then 1 else if x = 1 then 0 else x

def witness (x : Fin 5) : Fin 5 :=
  if x = 1 then 2 else if x = 2 then 1 else x

def Affine5 (f : Fin 5 → Fin 5) : Prop :=
  ∃ a b : Fin 5, ∀ x : Fin 5, f x = a * x + b

theorem swap01_involution : ∀ x : Fin 5, swap01 (swap01 x) = x := by
  decide

theorem three_point_obstruction :
    ∀ a b : Fin 5, ¬ (swap01 0 = a * 0 + b ∧
                       swap01 1 = a * 1 + b ∧
                       swap01 2 = a * 2 + b) := by
  decide

theorem swap01_not_affine : ¬ Affine5 swap01 := by
  intro h
  obtain ⟨a, b, hf⟩ := h
  exact three_point_obstruction a b ⟨hf 0, hf 1, hf 2⟩

theorem witness_involution : ∀ x : Fin 5, witness (witness x) = x := by
  decide

def commValue (x : Fin 5) : Fin 5 :=
  witness (swap01 (witness (swap01 x)))

theorem comm_table :
    commValue 0 = 1 ∧ commValue 1 = 2 ∧ commValue 2 = 0 ∧
    commValue 3 = 3 ∧ commValue 4 = 4 := by
  decide

theorem independent_pullback {Y : Type} (cost : Fin 5 → Fin 5 → Y)
    (x u : Fin 5) : cost x (witness (witness u)) = cost x u :=
  congrArg (cost x) (witness_involution u)

end DER14701

#check DER14701.swap01_involution
#print axioms DER14701.swap01_involution
#check DER14701.three_point_obstruction
#print axioms DER14701.three_point_obstruction
#check DER14701.swap01_not_affine
#print axioms DER14701.swap01_not_affine
#check DER14701.witness_involution
#print axioms DER14701.witness_involution
#check DER14701.comm_table
#print axioms DER14701.comm_table
#check DER14701.independent_pullback
#print axioms DER14701.independent_pullback
