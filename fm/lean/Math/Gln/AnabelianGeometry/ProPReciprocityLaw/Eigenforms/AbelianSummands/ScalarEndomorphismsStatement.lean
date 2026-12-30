import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AbelianSummands.StableLines

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
open Filter Matrix Family ProP.Count

variable {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p])

def transport (σ : ℂ ≃+* ℂ) : ℂ_[p] ≃+* ℂ_[p] := (ι.symm.trans σ).trans ι

variable (p) in
def cyclotomic (σ : ℂ ≃+* ℂ) : ℂ_[p] := algebraMap ℚ_[p] ℂ_[p] ((cyclotomicCharacter ℂ p σ : ℤ_[p]ˣ) : ℤ_[p])

def HasHodgeTateWeight {r : ℕ} (ρ : (ℂ ≃+* ℂ) → Mat r ℂ_[p]) (w : ℕ) : Prop :=
  ∃ v : Fin r → ℂ_[p], v ≠ 0 ∧ ∀ᶠ σ in decomposition ι, ρ σ *ᵥ (transport ι σ ∘ v) = cyclotomic p σ ^ w • v

def LocalEndomorphismsAreScalar : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ e : ℕ, ∀ (g : ℕ) (Ω : Mat g ℂ) (W : Summand Ω r) (τ : ℂ ≃+* ℂ) (π : Mat r ℂ_[p]),
    IsVarietyOver ∅ Ω → HasGoodReduction (ι : ℂ →+* ℂ_[p]) Ω → IsInertial ι τ → IsFull numberGalois (W.rep ι) →
    (∀ i, 0 < i → i ≤ e → ¬IsLinked numberGalois (W.rep ι) (shift τ i (W.rep ι))) →
    ¬HasLineOrHyperplane (decomposition ι) (W.rep ι) → (∀ i, ∀ w ≤ 1, HasHodgeTateWeight ι (shift τ i (W.rep ι)) w) →
    (∀ᶠ σ in decomposition ι, Commute π (W.rep ι σ)) → ∃ c : ℂ_[p], π = c • 1

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
