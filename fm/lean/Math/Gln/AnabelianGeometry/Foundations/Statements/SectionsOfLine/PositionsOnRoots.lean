import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.AlgebraicOverFunctionField

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B Polynomial

section
variable {l : ℕ} [Fact l.Prime] {k Ω M V : Type} [Field k] [Field Ω] [Algebra k Ω] [Field M] [Algebra Ω M] [AddCommGroup V] [Module ℚ_[l] V] (D : Pos l k Ω M V)
def Pos.ClassTypesOnRoots : Prop := ∀ y ∈ D.U, 1 - y ∈ D.U → Transcendental Ω y → ∀ (e : ℕ) (y' : M), y' ^ l ^ e = y →
  (D.cl (1 - y) = 0 → ∀ η : Ω, η ^ l ^ e = 1 → D.be y' η = 0) ∧ (D.cl y = 0 → ∃ η₀ : Ω, ∀ η : Ω, η ^ l ^ e = 1 → η ≠ η₀ → D.be y' η = 0)
end
def DeckMapsOnRoots : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (k Ω : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω],
  p ≠ l → IsAlgebraicOverFunctionField k Ω → ∀ g h : Ω, ¬ IsBaseFieldConstant k g → ∃ e₀ : ℕ, ∀ (e : ℕ) (w : Ω), w ^ l ^ (e₀ + e) = g →
    ∃ (σ : Ω ≃ₐ[k] Ω) (ξ : Ω), IsPrimitiveRoot ξ (l ^ e) ∧ σ h = h ∧ σ w = ξ * w
def TwoConstantCuspsClassZero : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (k Ω : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω],
  p ≠ l → IsAlgebraicOverFunctionField k Ω → ∀ (M V : Type) [Field M] [Algebra Ω M] [AddCommGroup V] [Module ℚ_[l] V] (D : Pos l k Ω M V), D.TripodMapsRankDichotomy → D.ClassTypesOnRoots →
  ∀ (z : M) (W η₁ η₂ : Ω), Transcendental Ω z → ¬ IsBaseFieldConstant k W → IsBaseFieldConstant k η₁ → IsBaseFieldConstant k η₂ → η₁ ≠ η₂ → (∀ t ∈ ({W, η₁, η₂} : Set Ω), z - algebraMap Ω M t ∈ D.U) →
    D.be z η₁ = 0 → D.be z η₂ = 0 → D.be z W = 0 ∨ ∃ c : Ω, IsBaseFieldConstant k c ∧ D.be z W = D.br (W - c)
def SectionPositionsOnRoots : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (k Ω : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω],
  p ≠ l → IsAlgebraicOverFunctionField k Ω → ∀ (M V : Type) [Field M] [Algebra Ω M] [AddCommGroup V] [Module ℚ_[l] V] (D : Pos l k Ω M V), D.TripodMapsRankDichotomy → D.ClassTypesOnRoots →
  ∀ (z : M) (g : Ω), Transcendental Ω z → ¬ IsBaseFieldConstant k g → (∀ t ∈ ({0, 1, g} : Set Ω), z - algebraMap Ω M t ∈ D.U) →
    D.be z 0 ≠ 0 → D.be z 1 = 0 → D.be z g = D.br g
def AuxiliaryStatementTen : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (k Ω : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω],
  p ≠ l → IsAlgebraicOverFunctionField k Ω → ∀ (M V : Type) [Field M] [Algebra Ω M] [AddCommGroup V] [Module ℚ_[l] V] (D : Pos l k Ω M V), D.TripodMapsRankDichotomy → D.ClassTypesOnRoots →
  ∀ (z : M) (T : Set Ω), Transcendental Ω z → 0 ∈ T → 1 ∈ T → (∃ g ∈ T, ¬ IsBaseFieldConstant k g) → (∀ t ∈ T, z - algebraMap Ω M t ∈ D.U) →
    D.HasNoCuspidalTripod z T ∨ (∃ t₀ ∈ T, ∀ t ∈ T, t ≠ t₀ → D.be z t = D.br (t - t₀)) ∨ ∀ t ∈ T, ∀ t' ∈ T, D.be z t = D.be z t'
def CgOf : Prop := DeckMapsOnRoots → SingleSingularTerm → TwoConstantCuspsClassZero → SectionPositionsOnRoots
def ClassesAtCuspDichotomyReduction : Prop := SectionPositionsOnRoots → AuxiliaryStatementTen

end PuncturedLineSections
end G
end PadicSections
