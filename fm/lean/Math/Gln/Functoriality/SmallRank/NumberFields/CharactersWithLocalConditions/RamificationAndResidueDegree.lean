import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.Statement

open scoped NumberField Matrix

namespace CharactersWithLocalConditions

def AutomorphicFormDictionary : Prop :=
  ∀ (P : Ideal Zb), P.IsMaximal → ∀ (k N : Fld), FiniteDimensional ℚ k → FiniteDimensional ℚ N →
    (UnramAt P k ↔ (P.under (𝓞 k)).ramificationIdx (𝓞 ℚ) = 1) ∧
    (SplitAt P k N ↔
      (P.under (𝓞 (IntermediateField.extendScalars (le_sup_left : k ≤ k ⊔ N)))).ramificationIdx
        (𝓞 k) = 1 ∧
      (P.under (𝓞 (IntermediateField.extendScalars (le_sup_left : k ≤ k ⊔ N)))).inertiaDeg
        (𝓞 k) = 1)

def SplittingAndUnramifiedInCompositum : Prop :=
  ∀ (F₁ F' L E₀ M₀ : Fld) (S₁ : Finset ℕ) (l₂ : ℕ), FiniteDimensional ℚ F' → l₂.Prime →
    (∀ p ∈ S₁, p.Prime) → F₁ ≤ M₀ → E₀ ≤ M₀ → M₀ ≤ L → (∀ z : Qb, z ^ l₂ = 1 → z ∈ L) →
    (∀ p : ℕ, p.Prime → p ≠ l₂ → ¬ UnramIn p L → p ∈ S₁) → l₂ ∉ S₁ → UnramIn l₂ M₀ →
    (∀ P : Ideal Zb, P.IsMaximal → (l₂ : Zb) ∈ P → SplitAt P F₁ F') →
    (∀ P : Ideal Zb, P.IsMaximal → ((∃ p ∈ S₁, (p : Zb) ∈ P) ∨ ¬ UnramAt P F') → SplitAt P F' L) →
    UnramIn l₂ (M₀ ⊔ F') ∧ ∀ P : Ideal Zb, P.IsMaximal →
      Ine P ⊓ Gal F' ≤ Gal E₀ ∧
      (((∃ p ∈ S₁, (p : Zb) ∈ P) ∨ ¬ UnramAt P F') → SplitAt P F' E₀ ∧ (l₂ : Zb) ∉ P ∧
        Nat.card (𝓞 F' ⧸ P.under (𝓞 F')) ≡ 1 [MOD l₂]) ∧
      (¬ ((∃ p ∈ S₁, (p : Zb) ∈ P) ∨ ¬ UnramAt P F') → UnramAt P (F' ⊔ E₀))

def StepMem : Prop :=
  ∀ (A : Type) [Group A] (N : Subgroup A) [N.Normal] (x : A) (t : ℕ), t.Prime → orderOf x = t →
    ¬ t ∣ N.index → x ∈ N ∧ t ∣ Nat.card N

def FrobeniusFixedGroupSandwichGL : Prop :=
  ∀ (l h m : ℕ) [Fact l.Prime] (F' : GL (Fin m) (AlgebraicClosure (ZMod l)) →*
      GL (Fin m) (AlgebraicClosure (ZMod l)))
    (N₀ Γ Γ₀ : Subgroup (GL (Fin m) (AlgebraicClosure (ZMod l)))), 0 < h → 0 < m →
    ((∀ g, (F' g).val = g.val.map (· ^ l ^ h)) ∨ ∀ g, (F' g).val = (g⁻¹.val.map (· ^ l ^ h))ᵀ) →
    N₀ = F'.eqLocus (MonoidHom.id _) ⊓ Matrix.GeneralLinearGroup.det.ker → ⁅N₀, N₀⁆ = N₀ →
    ⁅F'.eqLocus (MonoidHom.id _), F'.eqLocus (MonoidHom.id _)⁆ = N₀ →
    (∀ W : Submodule (AlgebraicClosure (ZMod l)) (Fin m → AlgebraicClosure (ZMod l)),
      (∀ g ∈ N₀, ∀ w ∈ W, g.val *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤) →
    Finite Γ → Γ₀ ≤ Γ → (∀ g ∈ Γ, ∀ h ∈ Γ₀, g * h * g⁻¹ ∈ Γ₀) →
    N₀ ≤ Γ₀ ⊔ Subgroup.center _ → Γ₀ ≤ F'.eqLocus (MonoidHom.id _) ⊔ Subgroup.center _ →
    ⁅Γ, Γ⁆ = N₀ ∧ (N₀.relIndex Γ).Coprime l

end CharactersWithLocalConditions
