import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.Statement

namespace AbsoluteGrothendieck.KummerClassesFrobenius
noncomputable section
variable (q : ℕ) [Fact q.Prime]
def IsometricFixingSubgroup (s : Set ℂ_[q]) : Subgroup (RingAut ℂ_[q]) where
  carrier := {g | (∀ x : ℂ_[q], ‖g x‖ = ‖x‖) ∧ ∀ x ∈ s, g x = x}
  one_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
  mul_mem' := fun {a b} ha hb => ⟨fun x => (ha.1 (b x)).trans (hb.1 x), fun x hx => by
    rw [RingAut.mul_apply, hb.2 x hx, ha.2 x hx]⟩
  inv_mem' := fun {a} ha => ⟨fun x => by
    have := ha.1 (a⁻¹ x)
    rw [← this]; exact congrArg norm (a.apply_symm_apply x), fun x hx => by
    have := ha.2 x hx
    exact (a.symm_apply_eq).2 this.symm⟩
def EigenbasisWeightCount : Prop := ∀ s : Finset ℂ_[q], (∀ x ∈ s, IsAlgebraic ℚ_[q] x) →
  ∃ (I : Subgroup (IsometricFixingSubgroup q s)) (K : Subfield ℂ_[q]) (f : ℕ) (Φ : IsometricFixingSubgroup q s), Base I K ∧
    (∀ g : IsometricFixingSubgroup q s, g ∈ I ↔ ∀ x : ℂ_[q], ‖x‖ ≤ 1 → ‖g • x - x‖ < 1) ∧
    (K : Set ℂ_[q]) = closure {x : ℂ_[q] | IsAlgebraic ℚ_[q] x ∧ ∀ g ∈ I, g • x = x} ∧
    0 < f ∧ ∀ x : ℂ_[q], ‖x‖ ≤ 1 → ‖Φ • x - x ^ q ^ f‖ < 1
def ExtensionStatement : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (j : k →+* ℂ_[q]), DenseRange j ∧
  (∀ τ : k ≃+* k, (∀ c : k, ‖j (τ c)‖ = ‖j c‖) →
    ∃ g : RingAut ℂ_[q], (∀ x : ℂ_[q], ‖g x‖ = ‖x‖) ∧ ∀ c : k, g (j c) = j (τ c)) ∧
  (Algebra.IsAlgebraic ℚ k → ∀ g : RingAut ℂ_[q], ∃ τ : k ≃+* k, ∀ c : k, g (j c) = j (τ c))
def DecompositionGroupNumberField : Prop := ∀ (k₁ : Type) [Field k₁] [NumberField k₁] (k : Type) [Field k] [Algebra k₁ k]
    [IsAlgClosure k₁ k] (j : k →+* ℂ_[q]) (s : Set ℂ_[q]), s = Set.range (j.comp (algebraMap k₁ k)) →
  ∃ (I : Subgroup (IsometricFixingSubgroup q s)) (K : Subfield ℂ_[q]) (f : ℕ) (Φ : IsometricFixingSubgroup q s) (r : IsometricFixingSubgroup q s →* (k ≃ₐ[k₁] k)), Base I K ∧
    (∀ g : IsometricFixingSubgroup q s, g ∈ I ↔ ∀ x : ℂ_[q], ‖x‖ ≤ 1 → ‖g • x - x‖ < 1) ∧
    (K : Set ℂ_[q]) = closure {x : ℂ_[q] | IsAlgebraic ℚ_[q] x ∧ ∀ g ∈ I, g • x = x} ∧
    0 < f ∧ (∀ x : ℂ_[q], ‖x‖ ≤ 1 → ‖Φ • x - x ^ q ^ f‖ < 1) ∧
    (∀ (g : IsometricFixingSubgroup q s) (c : k), g • j c = j (r g c)) ∧ Function.Injective r ∧
    (∀ τ : k ≃ₐ[k₁] k, τ ∈ r.range ↔ ∀ c : k, ‖j (τ c)‖ = ‖j c‖) ∧
    (∀ c : k, IsAlgebraic K (j c)) ∧
    ∀ Γ : Subgroup (k ≃ₐ[k₁] k), IsOpen (Γ : Set (k ≃ₐ[k₁] k)) → HoldsOnOpenSubgroup I K fun g : IsometricFixingSubgroup q s => r g ∈ Γ
def DecompositionGroupOpenSubgroup : Prop := ∀ (k₁ : Type) [Field k₁] [NumberField k₁] (k : Type) [Field k] [Algebra k₁ k]
    [IsAlgClosure k₁ k] (j : k →+* ℂ_[q]) (Γ : Subgroup (k ≃ₐ[k₁] k)) (s : Set ℂ_[q]),
  IsOpen (Γ : Set (k ≃ₐ[k₁] k)) → s = j '' {c : k | ∀ γ ∈ Γ, γ c = c} →
  ∃ (I : Subgroup (IsometricFixingSubgroup q s)) (K : Subfield ℂ_[q]) (f : ℕ) (Φ : IsometricFixingSubgroup q s) (r : IsometricFixingSubgroup q s →* Γ), Base I K ∧
    (∀ g : IsometricFixingSubgroup q s, g ∈ I ↔ ∀ x : ℂ_[q], ‖x‖ ≤ 1 → ‖g • x - x‖ < 1) ∧
    0 < f ∧ (∀ x : ℂ_[q], ‖x‖ ≤ 1 → ‖Φ • x - x ^ q ^ f‖ < 1) ∧
    (∀ (g : IsometricFixingSubgroup q s) (c : k), g • j c = j ((r g : k ≃ₐ[k₁] k) c)) ∧ (∀ c : k, IsAlgebraic K (j c)) ∧
    ∀ U : Set Γ, IsOpen U → 1 ∈ U → HoldsOnOpenSubgroup I K fun g : IsometricFixingSubgroup q s => r g ∈ U

end
end AbsoluteGrothendieck.KummerClassesFrobenius
