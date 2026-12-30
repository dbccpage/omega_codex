import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.Defs

noncomputable section
namespace ProPGrothendieck.GrothendieckReductions.R
open IntermediateField ProPGrothendieck.FourPuncturedLine
def IsSectionPreimage (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] (t : Ω) (S : Subgroup (Ω ≃ₐ[ℚ⟮t⟯] Ω)) : Prop := IsClosed (S : Set (Ω ≃ₐ[ℚ⟮t⟯] Ω)) ∧ S ⊓ Ge ℚ⟮t⟯ = ThricePuncturedProPKernel p t ∧ S ⊔ Ge ℚ⟮t⟯ = ⊤
variable (p : ℕ) [Fact p.Prime]
def ForAllFunctionFieldPlaces (T : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (t : Ω), Subgroup (Ω ≃ₐ[ℚ⟮t⟯] Ω) → ∀ V : ValuationSubring Ω, (V →+* PadicAlgCl p) → ℚ_[p] → Prop) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (t : Ω) [IsAlgClosed Ω] S V e x, Transcendental ℚ t → Algebra.IsAlgebraic ℚ⟮t⟯ Ω → IsSectionPreimage p t S → IsPadicPlaceAtPoint t V e x → LocalGaloisElements t V e ⊆ S → T Ω t S V e x
def U1 : Prop := ForAllFunctionFieldPlaces p fun _ _ _ t S V e _ => ∀ S', IsSectionPreimage p t S' → LocalGaloisElements t V e ⊆ S' → S' = S
def SectionUniqueAtRationalPoint : Prop := ForAllFunctionFieldPlaces p fun Ω _ _ t S V _ x => (∃ q : ℚ, x = q) → ∀ γ : Ω ≃ₐ[ℚ⟮t⟯] Ω, (∀ y ∈ V, γ y ∈ V) → γ ∈ S
def U2 : Prop := ForAllFunctionFieldPlaces p fun _ _ _ _ _ _ _ x => IsAlgebraic ℚ x → ∃ q : ℚ, x = q
end ProPGrothendieck.GrothendieckReductions.R
