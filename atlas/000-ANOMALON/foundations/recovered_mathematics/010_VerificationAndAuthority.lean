/-!
# Verification: composing local certificates

`sat m φ` is a shared interpretation.  Local certificates `Γ i ⊨ φ i` give `⋃ Γ i ⊨ ψ`
exactly through the global entailment `{φ i} ⊨ ψ`; shared interpretation, local soundness
and consistency do not supply it.  Nothing here constructs an executable global proof.

No `Classical.choice`.
-/

namespace Recovered.VerificationAndAuthority

universe u v w

section Composition

variable {M : Type u} {F : Type v} {I : Type w} (sat : M → F → Prop)

def Entails (Γ : F → Prop) (ψ : F) : Prop := ∀ m, (∀ γ, Γ γ → sat m γ) → sat m ψ

theorem compose_certificates (Γ : I → F → Prop) (φ : I → F) (ψ : F)
    (loc : ∀ i, Entails sat (Γ i) (φ i)) (glob : Entails sat (fun χ => ∃ i, φ i = χ) ψ) :
    Entails sat (fun γ => ∃ i, Γ i γ) ψ := by
  intro m hm
  refine glob m fun χ ⟨i, e⟩ => ?_
  exact e ▸ loc i m fun γ hγ => hm γ ⟨i, hγ⟩

/-- A composer who sees only the local conclusions is sound for every choice of premises
iff the global entailment holds. -/
theorem global_entailment_necessary (φ : I → F) (ψ : F) :
    (∀ Γ : I → F → Prop, (∀ i, Entails sat (Γ i) (φ i)) →
        Entails sat (fun γ => ∃ i, Γ i γ) ψ) ↔
      Entails sat (fun χ => ∃ i, φ i = χ) ψ := by
  constructor
  · intro h m hm
    refine h (fun i γ => γ = φ i) (fun i m' h' => h' _ rfl) m fun γ ⟨i, e⟩ => ?_
    exact hm γ ⟨i, e.symm⟩
  · exact fun glob Γ loc => compose_certificates sat Γ φ ψ loc glob

end Composition

/-- Atoms `p, q, r`: locally sound, shared interpretation, premises and conclusions jointly
satisfiable, and `r` does not follow. -/
theorem consistent_local_certificates_insufficient :
    let sat : (Fin 3 → Bool) → Fin 3 → Prop := fun m a => m a = true
    let Γ : Bool → Fin 3 → Prop := fun i a => a = if i then 0 else 1
    let φ : Bool → Fin 3 := fun i => if i then 0 else 1
    (∀ i, Entails sat (Γ i) (φ i)) ∧ (∃ m, ∀ a, (∃ i, Γ i a) → sat m a) ∧
      (∃ m, ∀ i, sat m (φ i)) ∧ ¬ Entails sat (fun a => ∃ i, Γ i a) 2 := by
  intro sat Γ φ
  have prem : ∀ a, (∃ i, Γ i a) → sat (fun a => decide (a ≠ 2)) a := by
    intro a ⟨i, h⟩
    show decide (a ≠ 2) = true
    cases i <;> (change a = _ at h; subst h; rfl)
  refine ⟨fun i m h => h _ rfl, ⟨_, prem⟩,
    ⟨fun a => decide (a ≠ 2), fun i => by cases i <;> rfl⟩, fun h => ?_⟩
  exact Bool.false_ne_true (h _ prem)

/-- `{a, a → b, c}` and `{b, b → ¬c}` are each satisfiable; their union is not. -/
theorem local_satisfiability_not_joint :
    (∃ a b c : Bool, a ∧ (a → b) ∧ c) ∧ (∃ b c : Bool, b ∧ (b → !c)) ∧
      ¬ ∃ a b c : Bool, (a ∧ (a → b) ∧ c) ∧ (b ∧ (b → !c)) := by
  decide

end Recovered.VerificationAndAuthority

#print axioms Recovered.VerificationAndAuthority.compose_certificates
#print axioms Recovered.VerificationAndAuthority.global_entailment_necessary
#print axioms Recovered.VerificationAndAuthority.consistent_local_certificates_insufficient
#print axioms Recovered.VerificationAndAuthority.local_satisfiability_not_joint
