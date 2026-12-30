import Gln.AnabelianGeometry.TeichmullerForms.Siegel.ConjugateTorus.E8TensorConjugate
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.ConjugateTorus.Torsion

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Prym

variable (p : ℕ) [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

theorem exists_conjugateTorus (σ : ℂ ≃+* ℂ) {τ : Matrix n n ℂ} (hτ : τ ∈ upperHalfSpace n) :
    ∃ τ' ∈ upperHalfSpace n, ∃ (Φ : Torus τ ≃+ Torus τ') (u' : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) (ν : ℤ_[p]ˣ) (κ : ℂ),
      IsConjugation σ Φ ∧ HasTateMatrix Φ u' ∧ (∀ y z, pairing (u' *ᵥ y) (u' *ᵥ z) = ν * pairing y z) ∧
        (∀ t, σ (stdChar p t) = stdChar p ((ν : ℤ_[p]) * t)) ∧ κ ≠ 0 ∧
          ∀ u, σ ∘ e8Theta τ u = κ • e8Theta τ' (u' * u) := by
  obtain ⟨τ', u, h⟩ := Galois.exists_isConjugate σ hτ
  obtain ⟨Φ, hΦ, hu⟩ := ConjugateTorus.exists_isConjugation h
  obtain ⟨κ, hκ⟩ := ConjugateTorus.exists_conj_e8Theta p h
  exact ⟨τ', h.target, Φ, _, _, κ, hΦ, hu p, (h.isSimilitude p).pairing_eq, Galois.map_stdChar σ, hκ⟩

end MainClauses.AnabelianReciprocity.Forms.Siegel
