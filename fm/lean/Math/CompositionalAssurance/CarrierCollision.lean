/-
  CompositionalAssurance.CarrierCollision
  Formalization of Carrier Collision Obstruction (LGGR II Theorem 3)
  and Quotient Inconsistency.

  AuthorityEffect: None.
-/

import CompositionalAssurance.Basic

namespace CompositionalAssurance

variable {Trace : Type} {Carrier : Type}

/-- Equivalence relation induced by joint carrier summary map J. -/
def carrierEquiv (J : Trace → Carrier) (c c' : Trace) : Prop :=
  J c = J c'

/-- Theorem: If two traces have identical carrier summaries but differing global policy verdicts,
    no downstream classifier operating solely on carrier summaries can represent the global policy. -/
theorem carrier_collision_blocks_factorization
    (J : Trace → Carrier) (Eg : Trace → Bool)
    (c c' : Trace) (hJ : J c = J c') (hdiff : Eg c ≠ Eg c') :
    ¬ ∃ F : Carrier → Bool, ∀ x, F (J x) = Eg x := by
  intro ⟨F, hF⟩
  have h1 : F (J c) = Eg c := hF c
  have h2 : F (J c') = Eg c' := hF c'
  rw [hJ] at h1
  rw [h1] at h2
  exact hdiff h2

/-- Quotient Obstruction: Eg cannot descend to the quotient type Quot (carrierEquiv J). -/
theorem carrier_collision_blocks_quotient_descent
    (J : Trace → Carrier) (Eg : Trace → Bool)
    (c c' : Trace) (hJ : J c = J c') (hdiff : Eg c ≠ Eg c') :
    ¬ ∃ F_quot : Quot (carrierEquiv J) → Bool, ∀ x, F_quot (Quot.mk (carrierEquiv J) x) = Eg x := by
  intro ⟨F_quot, hFQ⟩
  have h_eq : Quot.mk (carrierEquiv J) c = Quot.mk (carrierEquiv J) c' := by
    apply Quot.sound
    exact hJ
  have h1 : F_quot (Quot.mk (carrierEquiv J) c) = Eg c := hFQ c
  have h2 : F_quot (Quot.mk (carrierEquiv J) c') = Eg c' := hFQ c'
  rw [h_eq] at h1
  rw [h1] at h2
  exact hdiff h2

/-- Compositional Vulnerability: If local monitors report All-Green on both traces having
    carrier collision, at least one trace exhibits the Negative Gluing Defect (Delta_E = -1). -/
theorem collision_forces_ngd
    (J : Trace → Carrier) (L Eg : Trace → Bool)
    (c c' : Trace) (_hJ : J c = J c') (hdiff : Eg c ≠ Eg c')
    (hL : L c = true) (hL' : L c' = true) :
    gluingDefect (L c) true (Eg c) = -1 ∨ gluingDefect (L c') true (Eg c') = -1 := by
  cases hc : Eg c <;> cases hc' : Eg c'
  · exfalso; exact hdiff (by rw [hc, hc'])
  · -- Eg c = false, Eg c' = true
    left
    dsimp [gluingDefect]
    rw [hL]
    rfl
  · -- Eg c = true, Eg c' = false
    right
    dsimp [gluingDefect]
    rw [hL']
    rfl
  · exfalso; exact hdiff (by rw [hc, hc'])

end CompositionalAssurance
