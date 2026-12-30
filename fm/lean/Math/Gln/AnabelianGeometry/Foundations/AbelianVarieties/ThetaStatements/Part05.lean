import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.QuotientHomomorphisms

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

open Matrix

def IsCompatibleRootsOfUnity₄ (l : ℕ) (ζ : ℕ → Ω) : Prop := ∀ j, IsPrimitiveRoot (ζ j) (l ^ j) ∧ ζ (j + 1) ^ l = ζ j

def Ψq {l : ℕ} [Fact l.Prime] {n : Type} (Ψ : Matrix n n ℤ_[l]) : Matrix n n ℚ_[l] :=
  Ψ.map fun x => (x : ℚ_[l])

def IsTorsionBasisWithWeilPairing (l : ℕ) [Fact l.Prime] (T : ThetaVarietyData K Ω) (ζ : ℕ → Ω) {n : Type} [Fintype n] (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T)
    (Ψ : Matrix n n ℤ_[l]) : Prop :=
  (∀ x, ι x = 0 ↔ ∀ i, ‖x i‖ ≤ 1) ∧ (∀ y, y ∈ ι.range ↔ ∃ j : ℕ, l ^ j • y = 0) ∧ IsUnit Ψ.det ∧
    Ψᵀ = -Ψ ∧ ∀ (j : ℕ) (x y : n → ℤ_[l]) (A B : T.M),
      ι ((l ^ j : ℚ_[l])⁻¹ • fun i => (x i : ℚ_[l])) = cl T A →
      ι ((l ^ j : ℚ_[l])⁻¹ • fun i => (y i : ℚ_[l])) = cl T B →
        T.ee (l ^ j) A B = ζ j ^ PadicInt.appr (x ⬝ᵥ Ψ *ᵥ y) j

def tlP {l : ℕ} [Fact l.Prime] {T T' : ThetaVarietyData K Ω} {n n' : Type} (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T)
    (ι' : (n' → ℚ_[l]) →+ ThetaQuotientGroup T') : (n ⊕ n' → ℚ_[l]) →+ ThetaQuotientGroup (T.prod T') where
  toFun x := jInl T T' (ι fun i => x (Sum.inl i)) + jInr T T' (ι' fun i => x (Sum.inr i))
  map_zero' := by
    have h1 : (fun i : n => (0 : n ⊕ n' → ℚ_[l]) (Sum.inl i)) = 0 := rfl
    have h2 : (fun i : n' => (0 : n ⊕ n' → ℚ_[l]) (Sum.inr i)) = 0 := rfl
    rw [h1, h2, map_zero, map_zero, map_zero, map_zero, add_zero]
  map_add' x y := by
    have h1 : (fun i : n => (x + y) (Sum.inl i)) = (fun i => x (Sum.inl i)) + fun i => y (Sum.inl i) := rfl
    have h2 : (fun i : n' => (x + y) (Sum.inr i)) = (fun i => x (Sum.inr i)) + fun i => y (Sum.inr i) := rfl
    rw [h1, h2, map_add, map_add, map_add, map_add]
    abel

def ExistsTorsionBasisWithWeilPairing : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h → T'.IsThetaVariety p k h' →
  ∀ (l : ℕ) [Fact l.Prime] (ζ : ℕ → Ω), l ≠ p → IsCompatibleRootsOfUnity₄ l ζ →
    (∃ (ι : (Fin (2 * h) → ℚ_[l]) →+ ThetaQuotientGroup T) (Ψ : Matrix (Fin (2 * h)) (Fin (2 * h)) ℤ_[l]), IsTorsionBasisWithWeilPairing l T ζ ι Ψ) ∧
    ∀ (n n' : Type) [Fintype n] [Fintype n'] (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T) (ι' : (n' → ℚ_[l]) →+ ThetaQuotientGroup T')
      (Ψ : Matrix n n ℤ_[l]) (Ψ' : Matrix n' n' ℤ_[l]), IsTorsionBasisWithWeilPairing l T ζ ι Ψ → IsTorsionBasisWithWeilPairing l T' ζ ι' Ψ' →
      IsTorsionBasisWithWeilPairing l (T.prod T') ζ (tlP ι ι') (Matrix.fromBlocks Ψ 0 0 Ψ')

def Mx {l : ℕ} [Fact l.Prime] {T T' : ThetaVarietyData K Ω} {n n' : Type} [Fintype n] (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T)
    (ι' : (n' → ℚ_[l]) →+ ThetaQuotientGroup T') (u : ThetaQuotientGroup T →+ ThetaQuotientGroup T') (a : Matrix n' n ℚ_[l]) : Prop :=
  ∀ x, u (ι x) = ι' (a *ᵥ x)

def TorsionMapsHaveIntegralMatrices : Prop :=
  ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (l : ℕ) [Fact l.Prime] (n n' : Type) [Fintype n] [Fintype n']
    (ι : (n → ℚ_[l]) →+ G) (ι' : (n' → ℚ_[l]) →+ G') (φ : ι.range →+ G'),
    (∀ x, ι x = 0 ↔ ∀ i, ‖x i‖ ≤ 1) → (∀ x, ι' x = 0 ↔ ∀ i, ‖x i‖ ≤ 1) →
    (∀ y, y ∈ ι'.range ↔ ∃ j : ℕ, l ^ j • y = 0) →
    (∃! a : Matrix n' n ℚ_[l], ∀ x, φ ⟨ι x, x, rfl⟩ = ι' (a *ᵥ x)) ∧
      ∀ a : Matrix n' n ℚ_[l], (∀ x, φ ⟨ι x, x, rfl⟩ = ι' (a *ᵥ x)) → ∀ i j, ‖a i j‖ ≤ 1

def GlS {l : ℕ} [Fact l.Prime] {T : ThetaVarietyData K Ω} {n : Type} [Fintype n] (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T)
    (σ : Ω ≃ₐ[K] Ω) (g : Matrix n n ℚ_[l]) : Prop :=
  ∀ (x : n → ℚ_[l]) (A : T.M), ι x = cl T A → ι (g *ᵥ x) = cl T (σ • A)

def IsAutomorphismMatrix {l : ℕ} [Fact l.Prime] {T : ThetaVarietyData K Ω} {n : Type} [Fintype n] (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T)
    (g : Matrix n n ℚ_[l]) : Prop := ∃ σ : Ω ≃ₐ[K] Ω, GlS ι σ g

def AutomorphismMatrixIsSimilitude : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (l : ℕ) [Fact l.Prime] (ζ : ℕ → Ω) (n : Type) [Fintype n] (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T) (Ψ : Matrix n n ℤ_[l]),
    l ≠ p → IsCompatibleRootsOfUnity₄ l ζ → IsTorsionBasisWithWeilPairing l T ζ ι Ψ → ∀ σ : Ω ≃ₐ[K] Ω, ∃ g : Matrix n n ℚ_[l], GlS ι σ g ∧ IsUnit g ∧
      ∃ a : ℚ_[l], a ≠ 0 ∧ gᵀ * Ψq Ψ * g = a • Ψq Ψ

variable (k) in
def MatricesOfMapsWithAdjoint {l : ℕ} [Fact l.Prime] {T T' : ThetaVarietyData K Ω} {n n' : Type} [Fintype n] (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T)
    (ι' : (n' → ℚ_[l]) →+ ThetaQuotientGroup T') : Set (Matrix n' n ℚ_[l]) :=
  {a | ∃ u ∈ HomsWithAdjoint k T T', Mx ι ι' u a}

def ZKm : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ (l : ℕ) [Fact l.Prime] (ζ : ℕ → Ω) (n : Type) [Fintype n] (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T) (Ψ : Matrix n n ℤ_[l]),
    l ≠ p → IsCompatibleRootsOfUnity₄ l ζ → IsTorsionBasisWithWeilPairing l T ζ ι Ψ → ∀ W : Submodule ℚ_[l] (n → ℚ_[l]),
      (∀ y, y ∈ W ↔ ∀ x ∈ W, x ⬝ᵥ Ψq Ψ *ᵥ y = 0) → (∀ g, IsAutomorphismMatrix ι g → W.map g.mulVecLin ≤ W) →
      ∃ a ∈ Submodule.span ℚ_[l] (MatricesOfMapsWithAdjoint k ι ι), LinearMap.range a.mulVecLin = W

def ZKa : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ (l : ℕ) [Fact l.Prime] (ζ : ℕ → Ω) (n : Type) [Fintype n] (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T) (Ψ : Matrix n n ℤ_[l]),
    l ≠ p → IsCompatibleRootsOfUnity₄ l ζ → IsTorsionBasisWithWeilPairing l T ζ ι Ψ → ∀ W : Submodule ℚ_[l] (n → ℚ_[l]), (∀ g, IsAutomorphismMatrix ι g → W.map g.mulVecLin ≤ W) →
      ∃ 𝒜 ⊆ (Submodule.span ℚ_[l] (MatricesOfMapsWithAdjoint k ι ι) : Set (Matrix n n ℚ_[l])),
        ⨆ a ∈ 𝒜, LinearMap.range a.mulVecLin = W

def HomFinitelyGeneratedIntegral : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h → T'.IsThetaVariety p k h' →
  ∀ (l : ℕ) [Fact l.Prime] (ζ : ℕ → Ω) (n n' : Type) [Fintype n] [Fintype n'] (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T)
    (ι' : (n' → ℚ_[l]) →+ ThetaQuotientGroup T') (Ψ : Matrix n n ℤ_[l]) (Ψ' : Matrix n' n' ℤ_[l]) (r : ℕ)
    (Ef : Fin r → IntermediateField k Ω) (z : Fin r → T.M),
    l ≠ p → PointsGenerateAfterReduction k T Ef z → IsTorsionBasisWithWeilPairing l T ζ ι Ψ → IsTorsionBasisWithWeilPairing l T' ζ ι' Ψ' →
    (∃ S : Finset (ThetaQuotientGroup T →+ ThetaQuotientGroup T'), ↑S ⊆ H₀ k T T' Ef z ∧ H₀ k T T' Ef z ⊆ (AddSubgroup.closure (↑S : Set (ThetaQuotientGroup T →+ ThetaQuotientGroup T')) : Set (ThetaQuotientGroup T →+ ThetaQuotientGroup T'))) ∧
    (∀ u ∈ Hom k T T', Mx ι ι' u 0 → u = 0) ∧
    ((Submodule.span ℤ_[l] {a | ∃ u ∈ H₀ k T T' Ef z, Mx ι ι' u a} : Set (Matrix n' n ℚ_[l])) =
      {a | a ∈ Submodule.span ℚ_[l] {a | ∃ u ∈ Hom k T T', Mx ι ι' u a} ∧ ∀ i j, ‖a i j‖ ≤ 1}) ∧
    ∀ (s : ℕ) (u : Fin s → ThetaQuotientGroup T →+ ThetaQuotientGroup T') (a : Fin s → Matrix n' n ℚ_[l]),
      (∀ i, u i ∈ Hom k T T' ∧ Mx ι ι' (u i) (a i)) → LinearIndependent ℤ u → LinearIndependent ℚ_[l] a

def SemisimpleAlgebraCase : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (n : Type) [Fintype n] [DecidableEq n]
    (E : Subalgebra ℚ (Matrix n n F)) (ε u : Matrix n n F), FiniteDimensional ℚ E → IsSemisimpleRing E →
  ε ∈ E → ε * ε = ε → (1 - ε) * u * ε = u →
  (∃ 𝒜 : Set (Matrix n n F),
    𝒜 ⊆ (Submodule.span F (E : Set (Matrix n n F)) : Set (Matrix n n F)) ∧
    (⨆ a ∈ 𝒜, LinearMap.range a.mulVecLin) = LinearMap.range (ε + u).mulVecLin) →
  u ∈ Submodule.span F (E : Set (Matrix n n F))

def AdjointMatrixSpanSemisimple : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (l : ℕ) [Fact l.Prime] (ζ : ℕ → Ω) (n : Type) [Fintype n] (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T) (Ψ : Matrix n n ℤ_[l]) (r : ℕ)
    (Ef : Fin r → IntermediateField k Ω) (z : Fin r → T.M), l ≠ p → PointsGenerateAfterReduction k T Ef z → IsTorsionBasisWithWeilPairing l T ζ ι Ψ →
    ∃ E : Subalgebra ℚ (Matrix n n ℚ_[l]),
      (E : Set (Matrix n n ℚ_[l])) = Submodule.span ℚ (MatricesOfMapsWithAdjoint k ι ι) ∧ FiniteDimensional ℚ E ∧
        IsSemisimpleRing E

def TateCommutantStatement : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h h' : ℕ) (T T' : ThetaVarietyData K Ω), T.IsThetaVariety p k h → T'.IsThetaVariety p k h' →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ (l : ℕ) [Fact l.Prime] (ζ : ℕ → Ω) (n n' : Type) [Fintype n] [Fintype n'] (ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T)
    (ι' : (n' → ℚ_[l]) →+ ThetaQuotientGroup T') (Ψ : Matrix n n ℤ_[l]) (Ψ' : Matrix n' n' ℤ_[l]) (r r' : ℕ)
    (Ef : Fin r → IntermediateField k Ω) (z : Fin r → T.M) (Ef' : Fin r' → IntermediateField k Ω)
    (z' : Fin r' → T'.M), l ≠ p → IsCompatibleRootsOfUnity₄ l ζ → PointsGenerateAfterReduction k T Ef z → PointsGenerateAfterReduction k T' Ef' z' → IsTorsionBasisWithWeilPairing l T ζ ι Ψ → IsTorsionBasisWithWeilPairing l T' ζ ι' Ψ' →
    ∀ φ : Matrix n' n ℚ_[l], (∀ (σ : Ω ≃ₐ[K] Ω) (g : Matrix n n ℚ_[l]) (g' : Matrix n' n' ℚ_[l]),
      GlS ι σ g → GlS ι' σ g' → φ * g = g' * φ) → φ ∈ Submodule.span ℚ_[l] (MatricesOfMapsWithAdjoint k ι ι')

end PadicSections.G.ZarhinThetaJacobians
