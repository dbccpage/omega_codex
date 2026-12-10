import Majorana.Core

/-!
Residual classification and recovery on a specified set of errors (TFQ-1142, TFQ-1147).
A correction may depend only on the syndrome. Success means that adding it to the
error leaves an element of the image of the declared first boundary map.
-/

namespace MajoranaRecovery

variable {n₀ n₁ n₂ : Nat}

theorem residual_trichotomy_exhaustive (C : F2CochainComplex n₀ n₁ n₂) (w : F2Vec n₁) :
    is_exact C w ∨ is_closed_residual C w ∨ is_open_obstruction C w := by
  by_cases exactness : is_exact C w
  · exact Or.inl exactness
  · by_cases closed : is_cocycle C w
    · exact Or.inr (Or.inl ⟨closed, exactness⟩)
    · exact Or.inr (Or.inr closed)

private theorem add_eq_zero_iff {n : Nat} (u v : F2Vec n) :
    F2Vec.add u v = F2Vec.zero n ↔ u = v := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    change xor (u i) (v i) = false at hi
    cases hu : u i <;> cases hv : v i <;> simp_all
  · rintro rfl
    funext i
    change xor (u i) (u i) = false
    cases u i <;> rfl

private theorem cancel_shared_correction {n : Nat} (e f r : F2Vec n) :
    F2Vec.add (F2Vec.add e r) (F2Vec.add f r) = F2Vec.add e f := by
  funext i
  change xor (xor (e i) (r i)) (xor (f i) (r i)) = xor (e i) (f i)
  cases e i <;> cases f i <;> cases r i <;> rfl

theorem closed_difference_iff_equal_syndrome (C : F2CochainComplex n₀ n₁ n₂)
    (e f : F2Vec n₁) :
    is_cocycle C (F2Vec.add e f) ↔ C.d1.apply e = C.d1.apply f := by
  unfold is_cocycle
  rw [C.d1.linear_add, add_eq_zero_iff]

def Recoverable (C : F2CochainComplex n₀ n₁ n₂) (errors : F2Vec n₁ → Prop) : Prop :=
  ∃ recover : F2Vec n₂ → F2Vec n₁,
    ∀ e, errors e → is_exact C (F2Vec.add e (recover (C.d1.apply e)))

/-- A syndrome correction exists on E iff (E + E) ∩ ker D₁ ⊆ im D₀. -/
theorem syndrome_recovery_iff (C : F2CochainComplex n₀ n₁ n₂) (errors : F2Vec n₁ → Prop) :
    Recoverable C errors ↔
      ∀ e f, errors e → errors f → is_cocycle C (F2Vec.add e f) → is_exact C (F2Vec.add e f) := by
  constructor
  · rintro ⟨recover, success⟩ e f he hf closed
    have hs := (closed_difference_iff_equal_syndrome C e f).mp closed
    obtain ⟨a, ha⟩ := success e he
    obtain ⟨b, hb⟩ := success f hf
    exact ⟨F2Vec.add a b, by
      rw [C.d0.linear_add, ha, hb, hs]
      exact cancel_shared_correction _ _ _⟩
  · intro sameClass
    classical
    let inhabitedFiber (s : F2Vec n₂) := ∃ e, errors e ∧ C.d1.apply e = s
    let recover := fun s => if h : inhabitedFiber s then Classical.choose h else F2Vec.zero n₁
    refine ⟨recover, ?_⟩
    intro e he
    have h : inhabitedFiber (C.d1.apply e) := ⟨e, he, rfl⟩
    have representative : errors (recover (C.d1.apply e)) ∧
        C.d1.apply (recover (C.d1.apply e)) = C.d1.apply e := by
      dsimp only [recover]
      rw [dif_pos h]
      exact Classical.choose_spec h
    exact sameClass e _ he representative.1
      ((closed_difference_iff_equal_syndrome C _ _).mpr representative.2.symm)

theorem collision_prevents_recovery (C : F2CochainComplex n₀ n₁ n₂) (errors : F2Vec n₁ → Prop)
    {e f : F2Vec n₁} (he : errors e) (hf : errors f) (same : C.d1.apply e = C.d1.apply f)
    (different : ¬ is_exact C (F2Vec.add e f)) : ¬ Recoverable C errors := by
  intro h
  exact different ((syndrome_recovery_iff C errors).mp h e f he hf
    ((closed_difference_iff_equal_syndrome C e f).mpr same))

end MajoranaRecovery
