import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open IntermediateField
section
variable (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] (t : Ω) (S : Subgroup (Ω ≃ₐ[ℚ⟮t⟯] Ω))
def ThricePuncturedProPKernel : Subgroup (Ω ≃ₐ[ℚ⟮t⟯] Ω) := (MaxProPUnramifiedKernel ℚ⟮t⟯ {V | V.valuation (AdjoinSimple.gen ℚ t * (1 - AdjoinSimple.gen ℚ t)) ≠ 1} p).map (Ge ℚ⟮t⟯).subtype
def IsAlmostUnramifiedSectionPreimage : Prop := IsClosed (S : Set (Ω ≃ₐ[ℚ⟮t⟯] Ω)) ∧ S ⊓ Ge ℚ⟮t⟯ = ThricePuncturedProPKernel p t ∧ S ⊔ Ge ℚ⟮t⟯ = ⊤ ∧ ∃ N : ℕ, N ≠ 0 ∧ ∀ O : ValuationSubring Ω, (N : Ω)⁻¹ ∈ O → ∀ γ ∈ S,
  (∀ c ∈ O, IsAlgebraic ℚ c → O.valuation (γ c - c) < 1) → ∀ u ∈ Ge ℚ⟮t⟯, γ * u * γ⁻¹ * u⁻¹ ∈ ThricePuncturedProPKernel p t
variable {p} (V : ValuationSubring Ω) (e : V →+* PadicAlgCl p)
def IsPadicPlaceAtPoint (x : ℚ_[p]) : Prop := x ≠ 0 ∧ x ≠ 1 ∧ (∀ y, e y = 0 ↔ V.valuation y < 1) ∧ ∃ h : t ∈ V, e ⟨t, h⟩ = algebraMap _ _ x
def LocalGaloisElements : Set (Ω ≃ₐ[ℚ⟮t⟯] Ω) := {γ | ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∀ y : V, ∃ h : γ y ∈ V, e ⟨γ y, h⟩ = σ (e y)}
end
def ForallSectionsWithPadicPoint (p : ℕ) [Fact p.Prime] (T : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (t : Ω), Subgroup (Ω ≃ₐ[ℚ⟮t⟯] Ω) → ∀ V : ValuationSubring Ω, (V →+* PadicAlgCl p) → ℚ_[p] → Prop) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (t : Ω) [IsAlgClosed Ω] S V e x, p ≠ 2 → Transcendental ℚ t → Algebra.IsAlgebraic ℚ⟮t⟯ Ω → IsAlmostUnramifiedSectionPreimage p t S → IsPadicPlaceAtPoint t V e x → LocalGaloisElements t V e ⊆ S → x ^ 2 - x + 1 ≠ 0 → T Ω t S V e x
variable (p : ℕ) [Fact p.Prime]
def R1 : Prop := ForallSectionsWithPadicPoint p fun _ _ _ t S V e _ => ∀ S', IsAlmostUnramifiedSectionPreimage p t S' → LocalGaloisElements t V e ⊆ S' → S' = S
def R2 : Prop := ForallSectionsWithPadicPoint p fun Ω _ _ t S V _ x => IsAlgebraic ℚ x → (∃ q : ℚ, x = q) ∧ ∀ γ : Ω ≃ₐ[ℚ⟮t⟯] Ω, (∀ y ∈ V, γ y ∈ V) → γ ∈ S
def RationalPointsAreMembers : Prop := p ≠ 2 → ∀ q : ℚ, q ≠ 0 → q ≠ 1 → ¬ ForallSectionsWithPadicPoint p fun _ _ _ _ _ _ _ x => x ≠ q
end ProPGrothendieck.FourPuncturedLine
