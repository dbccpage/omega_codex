import Mathlib

noncomputable section

namespace PadicSections.G.FieldMapExtensionStatement

def Ext : Prop :=
  ∀ (k Ω E E' A A' : Type) [Field k] [Field Ω] [Field E] [Field E'] [Field A] [Field A']
    [Algebra k Ω] [Algebra Ω E] [Algebra Ω E'] [Algebra k A] [Algebra k A']
    (ι : A →+* E) (ι' : A' →+* E'),
    (∀ c : k, ι (algebraMap k A c) = algebraMap Ω E (algebraMap k Ω c)) →
    (∀ c : k, ι' (algebraMap k A' c) = algebraMap Ω E' (algebraMap k Ω c)) →
    Subfield.closure (Set.range (algebraMap Ω E) ∪ Set.range ι) = ⊤ →
    (∀ (n : ℕ) (x : Fin n → A), LinearIndependent k x → LinearIndependent Ω (ι ∘ x)) →
    (∀ (n : ℕ) (x : Fin n → A'), LinearIndependent k x → LinearIndependent Ω (ι' ∘ x)) →
    ∀ a : A →ₐ[k] A', ∃ J : E →ₐ[Ω] E',
      (∀ J' : E →ₐ[Ω] E', (J' : E →+* E').comp ι = ι'.comp (a : A →+* A') ↔ J' = J) ∧
      (Function.Bijective a → Subfield.closure (Set.range (algebraMap Ω E') ∪ Set.range ι') = ⊤ →
        Function.Bijective J)

end PadicSections.G.FieldMapExtensionStatement
