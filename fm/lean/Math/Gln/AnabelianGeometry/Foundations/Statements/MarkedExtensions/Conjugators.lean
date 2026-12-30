import Gln.AnabelianGeometry.Foundations.Statements.MarkedExtensions.Part01
import Gln.AnabelianGeometry.Foundations.Statements.MarkedExtensions.LowDegreeCoordinates

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

noncomputable section

def LetterClassAutConjugators : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]
    (m : ℕ) (x : Fin m → H), CgProL l H → CgFreeOn l x → (∀ (i : Fin m) (f z : H), z ∈ (Subgroup.zpowers (x i)).topologicalClosure → z ≠ 1 → f * z * f⁻¹ = z → f ∈ (Subgroup.zpowers (x i)).topologicalClosure) →
  ∀ (φ : MulAut H) (Q : ℕ), Continuous φ → 2 ≤ Q → (∀ i, ∃ a : H, φ (x i) = a * x i ^ Q * a⁻¹) →
    (∀ w : MulAut H, Continuous w → w * φ = φ * w → (∀ i, ∃ f : H, w (x i) = f * x i * f⁻¹) → w = 1) ∧
    ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] (τ : Γ → Γ) (β β' : Γ →* MulAut H), (Continuous fun z : Γ × H => β z.1 z.2) →
      (Continuous fun z : Γ × H => β' z.1 z.2) → (∀ γ : Γ, β (τ γ) * φ = φ * β γ ∧ β' (τ γ) * φ = φ * β' γ ∧ ∀ i, ∃ f f' : H,
        β γ (x i) = f * x i * f⁻¹ ∧ β' γ (x i) = f' * x i * f'⁻¹ ∧ f * f'⁻¹ ∈ (commutator H).topologicalClosure) →
      (∀ (r : ℕ) (e : Γ → ℤ_[l]), 2 ≤ r → Continuous e → (∀ γ δ, e (γ * δ) = e γ + e δ) → (∀ γ, e (τ γ) = (Q : ℤ_[l]) ^ r * e γ) → e = 0) → β = β'
def FixesAndConjugatesCuspGroups {H ι : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (x : ι → H) (i j : ι) (T : Set ι) (β : MulAut H) : Prop :=
  β (x i) ∈ (Subgroup.zpowers (x i)).topologicalClosure ∧ ∃ f ∈ Ncl (x '' T ∪ (commutator H : Set H)), f⁻¹ * β (x j) * f ∈ (Subgroup.zpowers (x j)).topologicalClosure
def HBl : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => ∀ (n : ℕ) (X : MarkedExtension K n) (x : Fin n → X.π.ker) (i j k : Fin n), H1 p l X F Q → D3 i j k →
  MultiplicityOne₂.PreservesCuspGroups X.π X.π X.c x (ContinuousMulEquiv.refl _) → ∃ b : HE.GK K →* X.E, Continuous b ∧
    ∀ (g : HE.GK K) (e : X.E), b g = e ↔ X.π e = g ∧ FixesAndConjugatesCuspGroups x i j {i, k}ᶜ (MulAut.conjNormal e)
def LetterClassAutConjugatorsReduction : Prop := TripodProfiniteGroupLemma → AuxiliaryStatementFifteen → LetterClassAutConjugators
def ConjugatorsOfDegreeTwoCoordinates : Prop := AuxiliaryStatementFifteen → HGn → HBl
def ConjugatorsFirstReduction : Prop := AuxiliaryStatementFifteen → HGn → WeightedCharacterStatement → LetterClassAutConjugators → HBl → MarkedExtensionRigidity
def ConjugatorsSecondReduction : Prop := AuxiliaryStatementFifteen → HGn → WeightedCharacterStatement → LetterClassAutConjugators → HBl → InnerOfInnerOnSecondGradedPiece


end

end PuncturedLineSections
end G
end PadicSections
