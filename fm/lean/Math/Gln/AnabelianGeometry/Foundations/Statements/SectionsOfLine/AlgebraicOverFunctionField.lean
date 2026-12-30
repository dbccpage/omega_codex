import Gln.AnabelianGeometry.Foundations.Statements.Tripod.Main

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B Polynomial

def IsAlgebraicOverFunctionField (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] : Prop := ∃ F : IntermediateField k Ω, IsFunField k F ∧ Algebra.IsAlgebraic F Ω
def IsBaseFieldConstant (k : Type) {Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (x : Ω) : Prop := x ∈ (algebraMap k Ω).range
def Ind (k : Type) {Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (g h : Ω) : Prop := g ≠ 0 ∧ h ≠ 0 ∧ ∀ a b : ℤ, IsBaseFieldConstant k (g ^ a * h ^ b) → a = 0 ∧ b = 0
structure Pos (l : ℕ) [Fact l.Prime] (k Ω M V : Type) [Field k] [Field Ω] [Algebra k Ω] [Field M] [Algebra Ω M] [AddCommGroup V] [Module ℚ_[l] V] where
  U : Set M
  cl : M → V
  grp : (0 : M) ∉ U ∧ (∀ c : Ω, c ≠ 0 → algebraMap Ω M c ∈ U) ∧ ∀ x ∈ U, x⁻¹ ∈ U ∧ ∀ y ∈ U, x * y ∈ U ∧ cl (x * y) = cl x + cl y
  con : ∀ c : Ω, c ≠ 0 → IsBaseFieldConstant k c → cl (algebraMap Ω M c) = 0
  ind : ∀ (n : ℕ) (f : Fin n → Ω) (a : Fin n → ℚ_[l]) (lam : ℚ_[l] →ₗ[ℚ] ℚ) (m : Fin n → ℤ), (∀ i, f i ≠ 0 ∧ lam (a i) = (m i : ℚ)) →
    ∑ i, a i • cl (algebraMap Ω M (f i)) = 0 → IsBaseFieldConstant k (∏ i, f i ^ m i)
  rt : ∀ y ∈ U, ∀ e : ℕ, (∃ y' ∈ U, y' ^ l ^ e = y) ∧ ∀ c : Ω, y ^ l ^ e - algebraMap Ω M c ^ l ^ e ∈ U → y - algebraMap Ω M c ∈ U
section
variable {l : ℕ} [Fact l.Prime] {k Ω M V : Type} [Field k] [Field Ω] [Algebra k Ω] [Field M] [Algebra Ω M] [AddCommGroup V] [Module ℚ_[l] V] (D : Pos l k Ω M V)
def Pos.br (c : Ω) : V := D.cl (algebraMap Ω M c)
def Pos.G (y : M) (ρ : ℤ_[l]ˣ) (h : Ω) : Prop := ¬ IsBaseFieldConstant k h ∧ ∀ (e : ℕ) (y' : M), y' ^ l ^ e = y → ∃ H : Ω, H ^ l ^ e = h ∧ D.cl y' = ((ρ : ℤ_[l]) : ℚ_[l]) • D.br H ∧
  ∀ η : Ω, η ^ l ^ e = 1 → D.cl (y' - algebraMap Ω M (η ^ (ρ : ℤ_[l]).appr e)) = ((ρ : ℤ_[l]) : ℚ_[l]) • D.br (H - η)
def Pos.TripodMapsRankDichotomy : Prop := ∀ y ∈ D.U, 1 - y ∈ D.U → Transcendental Ω y →
  D.cl y = 0 ∨ D.cl (1 - y) = 0 ∨ D.cl y = D.cl (1 - y) ∨ ∃ (ρ : ℤ_[l]ˣ) (h : Ω), D.G y ρ h
def Pos.be (z : M) (t : Ω) : V := D.cl (z - algebraMap Ω M t)
def Pos.HasNoCuspidalTripod (z : M) (T : Set Ω) : Prop := ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → (D.be z t₁ = D.br (t₁ - t₂) ↔ D.be z t₁ = D.be z t₂) ∧ ∀ t₃ ∈ T, t₁ ≠ t₃ → t₂ ≠ t₃ →
  D.be z t₁ + D.br (t₂ - t₃) = D.be z t₂ + D.br (t₁ - t₃) → D.be z t₁ + D.br (t₂ - t₃) = D.be z t₃ + D.br (t₁ - t₂)
def Pos.HasClassesAtPoints (z : M) (T : Set Ω) (μ : Ω) : Prop := μ ∉ T ∧ ∀ t ∈ T, D.cl (z - algebraMap Ω M t) = D.br (μ - t)
end
def AuxiliaryStatementTwo : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (k Ω : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω], p ≠ l → IsAlgebraicOverFunctionField k Ω → ∀ g h : Ω, Ind k g h → ∃ e₀ : ℕ, ∀ (e : ℕ) (w H : Ω), w ^ l ^ (e₀ + e) = g → H ^ l ^ (e₀ + e) = h →
  ∃ (σ : Ω ≃ₐ[k] Ω) (ξ : Ω), IsPrimitiveRoot ξ (l ^ e) ∧ σ H = H ∧ σ w = ξ * w
def SingleSingularTerm : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (k Ω : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω], p ≠ l → IsAlgebraicOverFunctionField k Ω → ∀ (w x : Ω) (α : k) (a : ℤ) (b n : ℕ) (y : Fin n → Ω) (P Q : Fin n → k[X]), ¬ IsBaseFieldConstant k w → ¬ p ∣ b → x ^ b = (w - algebraMap k Ω α) ^ a →
  (∀ i, (P i).eval α ≠ 0 ∧ (Q i).eval α ≠ 0 ∧ y i ^ b * aeval w (Q i) = aeval w (P i)) → x = ∑ i, y i → 0 ≤ a ∧ (b : ℤ) ∣ a
def CharPPolynomialIdentity : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (N m : ℕ) (c₁ c₂ η ξ ξ' : k), 3 ≤ N → ¬ p ∣ m → c₁ ≠ 0 → η ≠ 0 →
  IsPrimitiveRoot ξ N → IsPrimitiveRoot ξ' N → ∀ A : k[X], A = C c₁ * (X - C η) ^ m - C c₂ * (X - C (ξ' * η)) ^ m → A.comp (C ξ * X) = A → m = 1 ∧ c₁ = c₂
def AlgebraicSectionUniqueness : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (k Ω : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω], p ≠ l → IsAlgebraicOverFunctionField k Ω → ∀ g h : Ω, ¬ IsBaseFieldConstant k g → ¬ IsBaseFieldConstant k h → ¬ Ind k g h → ¬ Ind k (1 - g) (1 - h) → ∃ j : ℕ, h = g ^ p ^ j ∨ g = h ^ p ^ j
def IndependentCase : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (k Ω : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω], p ≠ l → IsAlgebraicOverFunctionField k Ω →
  ∀ (M V : Type) [Field M] [Algebra Ω M] [AddCommGroup V] [Module ℚ_[l] V] (D : Pos l k Ω M V), D.TripodMapsRankDichotomy → ∀ (z : M) (g h g₂ : Ω) (ρ ρ₂ : ℤ_[l]ˣ), Transcendental Ω z → z ∈ D.U → z - 1 ∈ D.U → z - algebraMap Ω M g ∈ D.U →
  D.G z ρ h → D.G (z / algebraMap Ω M g) ρ₂ g₂ → Ind k g h → ∃ μ : Ω, D.HasClassesAtPoints z {0, 1, g} μ
def ExponentOneHalf : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (k Ω : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω], p ≠ l → IsAlgebraicOverFunctionField k Ω →
  ∀ (M V : Type) [Field M] [Algebra Ω M] [AddCommGroup V] [Module ℚ_[l] V] (D : Pos l k Ω M V), D.TripodMapsRankDichotomy → ∀ (z : M) (g : Ω) (ρ : ℤ_[l]ˣ), Transcendental Ω z → z ∈ D.U → z - 1 ∈ D.U → z - algebraMap Ω M g ∈ D.U →
  2 * (ρ : ℤ_[l]) = 1 → D.G z ρ g → D.G (z / algebraMap Ω M g) ρ g⁻¹ → p = 2
def AuxiliaryStatementFour : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (k Ω : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω], p ≠ l → IsAlgebraicOverFunctionField k Ω →
  ∀ (M V : Type) [Field M] [Algebra Ω M] [AddCommGroup V] [Module ℚ_[l] V] (D : Pos l k Ω M V), D.TripodMapsRankDichotomy → ∀ (z : M) (g : Ω), Transcendental Ω z → ¬ IsBaseFieldConstant k g → z ∈ D.U → z - 1 ∈ D.U → z - algebraMap Ω M g ∈ D.U →
  D.HasNoCuspidalTripod z {0, 1, g} → ∃ μ : Ω, D.HasClassesAtPoints z {0, 1, g} μ
def AuxiliaryStatementFive : Prop := ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (k Ω : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω], p ≠ l → IsAlgebraicOverFunctionField k Ω →
  ∀ (M V : Type) [Field M] [Algebra Ω M] [AddCommGroup V] [Module ℚ_[l] V] (D : Pos l k Ω M V), D.TripodMapsRankDichotomy → ∀ (z : M) (T : Set Ω), Transcendental Ω z → 0 ∈ T → 1 ∈ T → (∃ g ∈ T, ¬ IsBaseFieldConstant k g) →
  (∀ t ∈ T, z - algebraMap Ω M t ∈ D.U) → D.HasNoCuspidalTripod z T → ∃! μ : Ω, D.HasClassesAtPoints z T μ
def CiOf : Prop := AuxiliaryStatementTwo → SingleSingularTerm → CharPPolynomialIdentity → IndependentCase
def ExponentOneHalfReduction : Prop := SingleSingularTerm → ExponentOneHalf
def SectionFourPointsReduction : Prop := AlgebraicSectionUniqueness → IndependentCase → ExponentOneHalf → AuxiliaryStatementFour
def SectionManyPointsReduction : Prop := AuxiliaryStatementFour → AuxiliaryStatementFive


end PuncturedLineSections
end G
end PadicSections
