import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.Statement

namespace AbsoluteGrothendieck.VirtualCharacterLemmas
noncomputable section
open scoped ComplexConjugate

def IsMatrixRepCharacter {G : Type} [Group G] (θ : G → ℂ) : Prop :=
  ∃ (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ), ∀ g, θ g = (ρ g).trace
def IsVirtualCharacter {G : Type} [Group G] (θ : G → ℂ) : Prop :=
  ∃ θ1 θ2, IsMatrixRepCharacter θ1 ∧ IsMatrixRepCharacter θ2 ∧ θ = θ1 - θ2
def Irred {G : Type} [Group G] {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : Prop :=
  0 < d ∧ ∀ W : Submodule ℂ (Fin d → ℂ), (∀ g, ∀ v ∈ W, (ρ g).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤
def Irr {G : Type} [Group G] (ξ : G → ℂ) : Prop :=
  ∃ (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ), Irred ρ ∧ ∀ g, ξ g = (ρ g).trace
def ip {G : Type} [Fintype G] (θ η : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ g, θ g * conj (η g)
def IsHomToAddGroup {G A : Type} [Group G] [AddCommGroup A] (κ : G → A) : Prop :=
  ∀ g h, κ (g * h) = κ g + κ h

def FiniteOrderDiagonalizable : Prop := ∀ (d e : ℕ) (M : Matrix (Fin d) (Fin d) ℂ), 0 < e → M ^ e = 1 →
    ∃ (S S' : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℂ), S * S' = 1 ∧ S' * S = 1 ∧
      (∀ i, w i ^ e = 1) ∧ M = S * Matrix.diagonal w * S'
def CharacterInvEqConj : Prop := ∀ (G : Type) [Group G] [Fintype G] (θ : G → ℂ), IsMatrixRepCharacter θ →
    ∀ g, θ g⁻¹ = conj (θ g)
def BoundStatement : Prop := ∀ (d e : ℕ) (M : Matrix (Fin d) (Fin d) ℂ), 0 < e → M ^ e = 1 →
    ‖M.trace‖ ≤ d ∧ (‖M.trace‖ = d → ∃ ω : ℂ, ω ^ e = 1 ∧ M = ω • (1 : Matrix (Fin d) (Fin d) ℂ))
def SchurLemmaMatrix : Prop := ∀ (G : Type) [Group G] (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ), Irred ρ → (∀ g, M * ρ g = ρ g * M) →
    ∃ c : ℂ, M = c • (1 : Matrix (Fin d) (Fin d) ℂ)
def CommutativeIrreducibleDegreeOne : Prop := ∀ (G : Type) [Group G] (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ),
    Irred ρ → (∀ g h, ρ g * ρ h = ρ h * ρ g) → d = 1
def IrreducibleLinearTwist : Prop := ∀ (G : Type) [Group G] (ξ : G → ℂ) (μ : G →* ℂ), Irr ξ →
    Irr fun g => μ g * ξ g
def IrreducibleDegreeDvdCard : Prop := ∀ (G : Type) [Group G] [Fintype G] (d : ℕ)
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ), Irred ρ → d ∣ Fintype.card G
def CharacterSumOfIrreducibles : Prop := ∀ (G : Type) [Group G] [Fintype G] (θ : G → ℂ), IsMatrixRepCharacter θ →
    ∃ s : Multiset (G → ℂ), (∀ ξ ∈ s, Irr ξ) ∧ θ = s.sum
open Classical in
def IrreducibleCharactersOrthonormal : Prop := ∀ (G : Type) [Group G] [Fintype G] (ξ η : G → ℂ), Irr ξ → Irr η →
    ip ξ η = if ξ = η then 1 else 0
def VirtualCharacterConstituents : Prop := ∀ (G : Type) [Group G] [Fintype G] (θ : G → ℂ), IsVirtualCharacter θ →
    ∃ (s : Finset (G → ℂ)) (m : (G → ℂ) → ℤ), (∀ ξ ∈ s, Irr ξ ∧ m ξ ≠ 0) ∧
      (∀ g, θ g = ∑ ξ ∈ s, (m ξ : ℂ) * ξ g) ∧ (∀ ξ ∈ s, ip θ ξ = m ξ) ∧
      (∀ η, Irr η → η ∉ s → ip θ η = 0) ∧
      ∑ g, ‖θ g‖ ^ 2 = (Fintype.card G : ℝ) * ∑ ξ ∈ s, (m ξ : ℝ) ^ 2
open Classical in
def ExponentialFunctionsIndependent : Prop := ∀ (ι : Type) (s : Finset ι) (c w : ι → ℂ),
    (∀ j : ℕ, ∑ i ∈ s, c i * w i ^ j = 0) → ∀ ω : ℂ, ∑ i ∈ s.filter (fun i => w i = ω), c i = 0
def LocallyConstantFiniteQuotient : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] (X : Type) (f : P → X), IsLocallyConstant f →
    ∃ N : Subgroup P, N.Normal ∧ IsOpen (N : Set P) ∧ ∀ g, ∀ x ∈ N, f (g * x) = f g
def VirtualCharacterFiniteQuotient : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] (θ : P → ℂ), VCh θ →
    ∃ N : Subgroup P, N.Normal ∧ IsOpen (N : Set P) ∧ ∀ (N' : Subgroup P) [N'.Normal], N' ≤ N →
      ∃ θ' : P ⧸ N' → ℂ, IsVirtualCharacter θ' ∧ ∀ g, θ g = θ' (g : P ⧸ N')
def QuotientMeanIndependent : Prop := ∀ (P : Type) [Group P] (f : P → ℝ) (N N' : Subgroup P) [N.FiniteIndex]
    [N'.FiniteIndex], (∀ g, ∀ x ∈ N, f (g * x) = f g) → (∀ g, ∀ x ∈ N', f (g * x) = f g) →
    (∑ᶠ q : P ⧸ N, f q.out) * N'.index = (∑ᶠ q : P ⧸ N', f q.out) * N.index
def NormOneVirtualIrreducible : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] (θ : P → ℂ) (N : Subgroup P), VCh θ → N.Normal → IsOpen (N : Set P) →
    (∀ g, ∀ x ∈ N, ‖θ (g * x)‖ = ‖θ g‖) → ∑ᶠ q : P ⧸ N, ‖θ q.out‖ ^ 2 = (N.index : ℝ) →
    0 < (θ 1).re → ∃ (d : ℕ) (ρ : P →* Matrix (Fin d) (Fin d) ℂ), IsLocallyConstant ρ ∧ Irred ρ ∧
      ∀ g, θ g = (ρ g).trace
def UnitVirtualCharacterIsHom : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] (θ : P → ℂ), VCh θ → (∀ g, ‖θ g‖ = 1) → θ 1 = 1 →
    IsLocallyConstant θ ∧ ∀ g h, θ (g * h) = θ g * θ h

end
end AbsoluteGrothendieck.VirtualCharacterLemmas
